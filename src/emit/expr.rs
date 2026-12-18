//! The expression emitter: Core expressions → instruction sequences, with
//! the frame model, control flow, calls and tail calls (brief §3.6; the
//! `emit` module docs pin the ABI).
//!
//! Evaluation contract: every expression returns a [`VRef`] saying where its
//! value lives right now; consumers park it where they need it (`to_slot`)
//! and restore the scratch depth afterwards (LIFO discipline). Operands of
//! binary operators stage as lhs→FT / rhs→BC (the destination-class
//! alternation), 8-bit values as T/C, 32-bit as slot pairs / the `FT:FT'`
//! ladder. Constructor chains (flat list literals lower to right-nested cons
//! chains up to the Core depth limit) are emitted through an ITERATIVE spine
//! walk — the Rust stack never follows a chain level.

use std::collections::HashMap;

use crate::core::{
    ctor_chain_spine, CoreArm, CoreBinOp, CoreCallee, CoreExpr, CoreLogicOp, CoreOrdered,
    CoreProject, CoreStep, CoreType, IntTy, LocalId, TailMark,
};

use super::frame::{fmt16, Arg, FnCtx, TailTarget, VRef};
use super::layout::ValueClass;
use super::buf::Jump;
use super::EmitError;
use super::{Emitter, Family};

impl<'p> Emitter<'p> {
    // -- function driver ---------------------------------------------------------

    /// Emit one reachable function instance (two-pass: measure the scratch
    /// high-water, then emit with the final layout).
    pub(crate) fn emit_function(&mut self, fid: crate::core::FnId) -> Result<(), EmitError> {
        let (body, label, span, params, ret, saves_hl_abi, captures, max_out_args) = {
            let f = self.fn_at(fid);
            (
                f.body.clone(),
                f.label.clone(),
                f.span,
                f.params.clone(),
                f.ret.clone(),
                f.abi.saves_hl,
                f.abi.captures.clone(),
                f.abi.max_out_args,
            )
        };
        let body = body.ok_or_else(|| {
            EmitError::new(span, format!("internal: function `{label}` has no body"))
        })?;

        // Frame binders: params (declaration order) then the body's let
        // binders and match-extraction outputs (pre-order). Slot assignment:
        // consecutive cells (32-bit binders take two: MSW at the lower slot).
        let mut local_tys: HashMap<LocalId, CoreType> = HashMap::new();
        let mut slots: HashMap<LocalId, u16> = HashMap::new();
        let mut cursor: u16 = 1;
        let mut param_off: HashMap<LocalId, u16> = HashMap::new();
        let mut off: u16 = 0;
        let mut param_cells: u16 = 0;
        for p in &params {
            local_tys.insert(p.local, p.ty.clone());
            param_off.insert(p.local, off);
            let n = self.cells_of(&p.ty);
            off += n;
            param_cells += n;
        }
        let body_binders = collect_binders(&body);
        let mut binder_cells: u16 = 0;
        for (local, ty) in &body_binders {
            local_tys.insert(*local, ty.clone());
            slots.insert(*local, cursor);
            let n = self.cells_of(ty);
            cursor += n;
            binder_cells += n;
        }

        // Tail padding (K9): the tail-call argument area is the top `A'`
        // cells of the frame; reserve max(0, max_out_args − params) cells
        // above the scratch pool so every tail site's STOW indices stay
        // positive without relying on the measured scratch high-water. The
        // budget check below then covers `local_cells + params`, i.e.
        // B + scratch + max(params, max_out_args) ≤ 127.
        let tail_pad = max_out_args.saturating_sub(param_cells);

        let saves_hl = saves_hl_abi || emits_a_call(&body);

        // Pass 1 (measure): provisional layout (local_cells = binder cells);
        // the output is discarded — only the scratch high-water matters, and
        // scratch numbering (base = binder cells + 1) is pass-independent.
        let mk_ctx = |measure: bool, local_cells: u16| FnCtx {
            label: label.clone(),
            span,
            slots: slots.clone(),
            param_off: param_off.clone(),
            local_tys: local_tys.clone(),
            binders: binder_cells,
            params: param_cells,
            tail_pad,
            saves_hl,
            local_cells,
            scratch: vec![],
            scratch_used: 0,
            scratch_max: 0,
            measure,
            captures: captures.clone(),
        };
        let mut discard = super::buf::AsmBuf::new();
        std::mem::swap(&mut self.code, &mut discard);
        self.ctx = Some(mk_ctx(true, binder_cells));
        let r = self.expr(&body);
        let h = self.ctx.as_ref().map(|c| c.scratch_max).unwrap_or(0);
        std::mem::swap(&mut self.code, &mut discard);
        self.ctx = None;
        r?;

        // Pass 2 (real): the final local-cell count is binders + the scratch
        // high-water + the tail padding; the param area starts above it. The
        // budget check (every PICK/STOW DE,#k index ≤ 127) fired during pass
        // 1 already; this re-checks the final numbers.
        let local_cells = binder_cells + h + tail_pad;
        if local_cells + param_cells > 127 {
            return Err(EmitError::frame_too_large(span, &label, local_cells + param_cells));
        }
        self.label(format!("{label}"));
        self.ctx = Some(mk_ctx(false, local_cells));
        self.emit_prologue();
        let result = self.expr(&body)?;
        let class = self.class_of(&ret);
        self.emit_epilogue(class, &result)?;
        self.ctx = None;
        Ok(())
    }

    // -- scratch discipline ---------------------------------------------------------

    pub(crate) fn scratch_depth(&self) -> usize {
        self.ctx.as_ref().map(|c| c.scratch.len()).unwrap_or(0)
    }

    /// Pop scratch entries until the stack depth is `target` (LIFO release of
    /// everything an expression allocated).
    pub(crate) fn restore_scratch(&mut self, target: usize) {
        while self.scratch_depth() > target {
            self.pop_scratch();
        }
    }

    /// The DE slot holding a local's value (param or binder).
    pub(crate) fn slot_of(&self, local: LocalId) -> Result<u16, EmitError> {
        let ctx = self
            .ctx
            .as_ref()
            .ok_or_else(|| EmitError::internal("slot lookup outside a function"))?;
        if let Some(&s) = ctx.slots.get(&local) {
            return Ok(s);
        }
        if let Some(&o) = ctx.param_off.get(&local) {
            return Ok(ctx.param_slot(o));
        }
        Err(EmitError::internal(format!(
            "internal: local {local} referenced without a frame slot in `{}`",
            ctx.label
        )))
    }

    /// The recorded type of a local (binder collection covers params, lets and
    /// extraction outputs).
    pub(crate) fn local_ty(&self, local: LocalId) -> Result<CoreType, EmitError> {
        let ctx = self
            .ctx
            .as_ref()
            .ok_or_else(|| EmitError::internal("type lookup outside a function"))?;
        ctx.local_tys
            .get(&local)
            .cloned()
            .ok_or_else(|| EmitError::internal(format!("internal: no recorded type for local {local}")))
    }

    // -- expression dispatch ----------------------------------------------------------

    pub(crate) fn expr(&mut self, e: &CoreExpr) -> Result<VRef, EmitError> {
        match e {
            CoreExpr::Unit { .. } => Ok(VRef::None),
            CoreExpr::Int { value, ty, .. } => Ok(match ty.as_int() {
                Some(IntTy::I32 | IntTy::U32) => VRef::Imm32(*value as u32),
                _ => VRef::Imm(*value as u16),
            }),
            CoreExpr::Char { value, .. } => Ok(VRef::Imm(*value as u16)),
            CoreExpr::Bool { value, .. } => Ok(VRef::Imm(*value as u16)),
            CoreExpr::Str { static_id, .. } => {
                let s = self.static_at(*static_id);
                self.note_static(*static_id);
                Ok(VRef::Label(s.label.clone()))
            }
            CoreExpr::Var { local, ty, .. } => {
                if matches!(self.class_of(ty), ValueClass::Unit) {
                    return Ok(VRef::None);
                }
                let s = self.slot_of(*local)?;
                // A 32-bit local's slot IS a parked pair (MSW at `s`, LSW at
                // `s+1` — the frame invariant): report it as `Pair32` so
                // every copy path (to_slot, call staging) moves BOTH cells.
                if matches!(self.class_of(ty), ValueClass::Double) {
                    Ok(VRef::Pair32(s))
                } else {
                    Ok(VRef::Slot(s))
                }
            }
            CoreExpr::GlobalRead { global, ty, .. } => self.emit_global_read(*global, ty),
            CoreExpr::Assign { global, value, .. } => self.emit_assign(*global, value),
            CoreExpr::Let { local, value, body, .. } => {
                let d0 = self.scratch_depth();
                let v = self.expr(value)?;
                let s = self.slot_of(*local)?;
                self.to_slot(&v, s)?;
                self.restore_scratch(d0);
                self.expr(body)
            }
            CoreExpr::Sequence { lhs, rhs, .. } => {
                let d0 = self.scratch_depth();
                self.expr(lhs)?;
                self.restore_scratch(d0);
                self.expr(rhs)
            }
            CoreExpr::If { cond, then_branch, else_branch, ty, .. } => {
                self.emit_if(cond, then_branch, else_branch, ty)
            }
            CoreExpr::Match { scrut, arms, ty, .. } => self.emit_match(*scrut, arms, ty),
            CoreExpr::CtorNullary { adt, tag, .. } => {
                let a = self.adt(*adt);
                if a.immediate {
                    Ok(VRef::Imm(*tag as u16))
                } else {
                    let c = &a.ctors[*tag as usize];
                    let sl = c.static_label.clone().ok_or_else(|| {
                        EmitError::internal("nullary constructor of a payload type without a static block")
                    })?;
                    self.note_ctor_nullary_static(*adt);
                    Ok(VRef::Label(sl))
                }
            }
            CoreExpr::CtorConstruct { .. } => self.emit_ctor_construct(e),
            CoreExpr::TupleConstruct { fields, ty, span, .. } => {
                self.emit_tuple_construct(fields, ty, *span)
            }
            CoreExpr::ClosureConstruct { code, captures, span, .. } => {
                self.emit_closure_construct(*code, captures, *span)
            }
            CoreExpr::Project { target, kind, ty, .. } => self.emit_project(*target, kind, ty),
            CoreExpr::App { callee, args, tail, ty, span, .. } => {
                self.emit_app(callee, args, *tail, ty, *span)
            }
            CoreExpr::Retain { value, .. } => self.emit_retain(value),
            CoreExpr::Release { value, .. } => self.emit_release(value),
            CoreExpr::Move { value, .. } => self.expr(value),
            CoreExpr::Convert { from, to, value, .. } => {
                self.emit_convert(*from, *to, value)
            }
            CoreExpr::Not { value, .. } => {
                let d0 = self.scratch_depth();
                let v = self.expr(value)?;
                self.to_t(&v)?;
                self.restore_scratch(d0);
                self.il(2, "\txor\tt,$01");
                Ok(VRef::T)
            }
            CoreExpr::Neg { ty, value, .. } => self.emit_neg(ty, value),
            CoreExpr::Bin { op, ty, lhs, rhs, span, .. } => {
                self.emit_bin(*op, ty, lhs, rhs, *span)
            }
            CoreExpr::ShortCircuit { op, lhs, rhs, .. } => {
                self.emit_short_circuit(*op, lhs, rhs)
            }
            CoreExpr::Eq { cmp_ty, negated, lhs, rhs, span, .. } => {
                self.emit_eq_node(cmp_ty, *negated, lhs, rhs, *span)
            }
            CoreExpr::Ord { op, domain, lhs, rhs, .. } => {
                self.emit_ord(*op, domain, lhs, rhs)
            }
            CoreExpr::Lambda { .. } => self.internal(
                "internal: a Lambda survived closure conversion — the emitter received an unfinalized program",
            ),
            CoreExpr::FuncRef { .. } | CoreExpr::BuiltinRef { .. } | CoreExpr::ExternRef { .. } => {
                self.internal(
                    "internal: a function reference survived closure conversion — the emitter received an unfinalized program",
                )
            }
        }
    }

    // -- globals ------------------------------------------------------------------------

    fn emit_global_read(&mut self, gid: crate::core::GlobalId, ty: &CoreType) -> Result<VRef, EmitError> {
        self.note_global(gid);
        let g = self.global_at(gid);
        let label = g.label.clone();
        match self.class_of(ty) {
            ValueClass::Unit => Ok(VRef::None),
            ValueClass::Byte => {
                self.il(4, format!("\tld\tbc,{label}"));
                self.il(3, "\tld\tt,(bc)");
                Ok(VRef::T)
            }
            ValueClass::Word => {
                self.il(4, format!("\tld\tbc,{label}"));
                self.il(4, "\tld\tft,(bc)");
                Ok(VRef::FT)
            }
            ValueClass::Double => {
                // LE: low word at [cell], high word at [cell+2]; pairs park
                // MSW-first (slot s = MSW, s+1 = LSW).
                let s = self.alloc_scratch(2)?;
                self.il(4, format!("\tld\tbc,{label}"));
                self.il(4, "\tld\tft,(bc)"); // LSW
                self.store_ft_slot(s + 1);
                self.il(2, "\tadd\tbc,2");
                self.il(4, "\tld\tft,(bc)"); // MSW
                self.store_ft_slot(s);
                Ok(VRef::Pair32(s))
            }
        }
    }

    fn emit_assign(&mut self, gid: crate::core::GlobalId, value: &CoreExpr) -> Result<VRef, EmitError> {
        self.note_global(gid);
        let g = self.global_at(gid);
        let label = g.label.clone();
        let ty = g.ty.clone();
        let d0 = self.scratch_depth();
        let v = self.expr(value)?;
        match self.class_of(&ty) {
            ValueClass::Unit => {}
            ValueClass::Byte => {
                self.to_t(&v)?;
                self.il(4, format!("\tld\tbc,{label}"));
                self.il(3, "\tld\t(bc),t");
            }
            ValueClass::Word => {
                self.to_ft(&v)?;
                self.il(4, format!("\tld\tbc,{label}"));
                self.il(4, "\tld\t(bc),ft");
            }
            ValueClass::Double => {
                let s = self.alloc_scratch(2)?;
                self.to_slot(&v, s)?;
                self.il(4, format!("\tld\tbc,{label}"));
                self.il(2, format!("\tpick\tde,{}", s + 1));
                self.il(1, "\tld\tft,de");
                self.il(4, "\tld\t(bc),ft"); // LSW (LE first)
                self.il(2, "\tadd\tbc,2");
                self.il(2, format!("\tpick\tde,{}", s));
                self.il(1, "\tld\tft,de");
                self.il(4, "\tld\t(bc),ft"); // MSW
            }
        }
        self.restore_scratch(d0);
        Ok(VRef::None)
    }

    // -- control flow ----------------------------------------------------------------------

    fn emit_if(
        &mut self,
        cond: &CoreExpr,
        then_branch: &CoreExpr,
        else_branch: &CoreExpr,
        ty: &CoreType,
    ) -> Result<VRef, EmitError> {
        let class = self.class_of(ty);
        let cells = if matches!(class, ValueClass::Double) { 2 } else { 1 };
        let is_unit = matches!(class, ValueClass::Unit);
        // The result slot is allocated once, before the branches (both park
        // into it); branch-internal scratch is restored to the post-slot depth
        // so exclusive branches share the frame (high-water = max, not sum).
        let rs = if is_unit {
            0
        } else {
            self.alloc_scratch(cells)?
        };
        let d_branch = self.scratch_depth();
        let c = self.expr(cond)?;
        self.to_t(&c)?;
        self.restore_scratch(d_branch);
        let l_else = self.fresh();
        let l_end = self.fresh();
        self.il(2, "\tcmp\tt,$00");
        self.jump(Jump::Jcc("eq".into(), l_else.clone()));
        let tb = self.expr(then_branch)?;
        if !is_unit {
            self.to_slot(&tb, rs)?;
        }
        self.restore_scratch(d_branch);
        self.jump(Jump::J(l_end.clone()));
        self.label(l_else);
        let eb = self.expr(else_branch)?;
        if !is_unit {
            self.to_slot(&eb, rs)?;
        }
        self.restore_scratch(d_branch);
        self.label(l_end);
        if is_unit {
            Ok(VRef::None)
        } else if matches!(class, ValueClass::Double) {
            // The result slot pair (MSW at rs, LSW at rs+1) escapes as the
            // result — Pair32 so copies move both cells.
            Ok(VRef::Pair32(rs))
        } else {
            // The result slot stays ALLOCATED (tracked): it escapes as the
            // result VRef and the caller's restore discipline frees it once
            // the value is consumed.
            Ok(VRef::Slot(rs))
        }
    }

    fn emit_match(
        &mut self,
        _scrut: LocalId,
        arms: &[CoreArm],
        ty: &CoreType,
    ) -> Result<VRef, EmitError> {
        let class = self.class_of(ty);
        let cells = if matches!(class, ValueClass::Double) { 2 } else { 1 };
        let is_unit = matches!(class, ValueClass::Unit);
        let rs = if is_unit {
            0
        } else {
            self.alloc_scratch(cells)?
        };
        let d_arm = self.scratch_depth();
        // Arm labels: arm i's tests fail into arm i+1; the last arm's (impossible —
        // M2 exhaustiveness) fails into the join.
        let arm_labels: Vec<String> = (0..arms.len()).map(|_| self.fresh()).collect();
        let l_end = self.fresh();
        for (i, arm) in arms.iter().enumerate() {
            self.label(arm_labels[i].clone());
            let fail = if i + 1 < arms.len() {
                arm_labels[i + 1].clone()
            } else {
                l_end.clone()
            };
            for step in &arm.steps {
                self.emit_step(step, &fail)?;
            }
            let body = self.expr(&arm.body)?;
            if !is_unit {
                self.to_slot(&body, rs)?;
            }
            self.restore_scratch(d_arm);
            self.jump(Jump::J(l_end.clone()));
        }
        self.label(l_end);
        if is_unit {
            Ok(VRef::None)
        } else if matches!(class, ValueClass::Double) {
            Ok(VRef::Pair32(rs))
        } else {
            Ok(VRef::Slot(rs))
        }
    }

    /// One match step: a test (fail → `fail_label`) or an extraction (→ its
    /// output binder slot).
    fn emit_step(&mut self, step: &CoreStep, fail_label: &str) -> Result<(), EmitError> {
        match step {
            CoreStep::TestTag { value, adt, tag, .. } => {
                let a = self.adt(*adt);
                let s = self.slot_of(*value)?;
                if a.immediate {
                    // The value IS the tag byte (low byte of its slot).
                    self.il(2, format!("\tpick\tde,{}", s));
                    self.il(2, format!("\tcmp\te,{}", tag));
                } else {
                    // Tag byte at payload+0 = block+4.
                    self.il(2, format!("\tpick\tde,{}", s));
                    self.il(1, "\tld\tft,de");
                    self.il(2, "\tadd\tft,4");
                    self.il(1, "\tld\tt,(ft)");
                    self.il(2, format!("\tcmp\tt,{}", tag));
                }
                self.jump(Jump::Jcc("ne".into(), fail_label.to_string()));
                Ok(())
            }
            CoreStep::TestIntEq { value, ty, lit, .. } => {
                let s = self.slot_of(*value)?;
                match ty {
                    IntTy::I8 | IntTy::U8 => {
                        self.il(2, format!("\tpick\tde,{}", s));
                        self.il(1, "\tld\tt,e");
                        self.il(2, format!("\tcmp\tt,{}", (*lit as u8) as u16));
                    }
                    IntTy::I16 | IntTy::U16 => {
                        self.il(2, format!("\tpick\tde,{}", s));
                        self.il(1, "\tld\tft,de");
                        self.il(4, format!("\tld\tbc,{}", fmt16(*lit as u16)));
                        self.il(1, "\tcmp\tft,bc");
                    }
                    IntTy::I32 | IntTy::U32 => {
                        // Equal iff both words are equal (MSW first).
                        self.il(2, format!("\tpick\tde,{}", s));
                        self.il(1, "\tld\tft,de");
                        self.il(4, format!("\tld\tbc,{}", fmt16((*lit >> 16) as u16)));
                        self.il(1, "\tcmp\tft,bc");
                        self.jump(Jump::Jcc("ne".into(), fail_label.to_string()));
                        self.il(2, format!("\tpick\tde,{}", s + 1));
                        self.il(1, "\tld\tft,de");
                        self.il(4, format!("\tld\tbc,{}", fmt16(*lit as u16)));
                        self.il(1, "\tcmp\tft,bc");
                    }
                }
                if !matches!(ty, IntTy::I32 | IntTy::U32) {
                    self.jump(Jump::Jcc("ne".into(), fail_label.to_string()));
                }
                Ok(())
            }
            CoreStep::TestCharEq { value, lit, .. } => {
                let s = self.slot_of(*value)?;
                self.il(2, format!("\tpick\tde,{}", s));
                self.il(1, "\tld\tt,e");
                self.il(2, format!("\tcmp\tt,{}", *lit));
                self.jump(Jump::Jcc("ne".into(), fail_label.to_string()));
                Ok(())
            }
            CoreStep::TestBoolEq { value, lit, .. } => {
                let s = self.slot_of(*value)?;
                self.il(2, format!("\tpick\tde,{}", s));
                self.il(1, "\tld\tt,e");
                self.il(2, format!("\tcmp\tt,{}", *lit as u8));
                self.jump(Jump::Jcc("ne".into(), fail_label.to_string()));
                Ok(())
            }
            CoreStep::TestStrEq { value, static_id, len, .. } => {
                self.note_static(*static_id);
                let st = self.static_at(*static_id);
                let sl = st.label.clone();
                let s = self.slot_of(*value)?;
                // N1: the LENGTH field decides first — a longer value with a
                // matching prefix must not pass a content-only comparison.
                self.il(2, format!("\tpick\tde,{}", s));
                self.il(1, "\tld\tft,de");
                self.il(4, "\tadd\tft,4");
                self.load_word_ft(); // K5 load: FT = the value's length
                self.il(4, format!("\tld\tbc,{}", fmt16(*len as u16)));
                self.il(1, "\tcmp\tft,bc");
                self.jump(Jump::Jcc("ne".into(), fail_label.to_string()));
                let args = [
                    Arg { v: VRef::Slot(s), cells: 1 },
                    Arg { v: VRef::Label(sl), cells: 1 },
                    Arg { v: VRef::Imm(*len as u16), cells: 1 },
                ];
                self.needs.eqseq = true;
                self.call_internal("ml8_eqseq", &args, ValueClass::Byte)?;
                self.il(2, "\tcmp\tt,$00");
                self.jump(Jump::Jcc("eq".into(), fail_label.to_string()));
                Ok(())
            }
            CoreStep::ExtractCtorField { out, value, adt, tag, index, ty, .. } => {
                let a = self.adt(*adt);
                let c = &a.ctors[*tag as usize];
                let f = &c.fields[*index];
                let s = self.slot_of(*value)?;
                let v = self.read_at_block(s, f.offset, ty)?;
                let dst = self.slot_of(*out)?;
                self.to_slot(&v, dst)?;
                Ok(())
            }
            CoreStep::ExtractTupleField { out, value, index, ty, .. } => {
                let off = self.tuple_field_offset(*value, *index)?;
                let s = self.slot_of(*value)?;
                let v = self.read_at_block(s, off, ty)?;
                let dst = self.slot_of(*out)?;
                self.to_slot(&v, dst)?;
                Ok(())
            }
        }
    }

    /// Tuple field payload offsets from the value local's recorded tuple type
    /// (the same pure layout function the mono pass used — deterministic).
    fn tuple_field_offset(&self, value: LocalId, index: usize) -> Result<u16, EmitError> {
        let vty = self.local_ty(value)?;
        let items = match &vty {
            CoreType::Tuple(items) => items.clone(),
            _ => {
                return Err(EmitError::internal(
                    "internal: tuple field projection on a non-tuple value",
                ))
            }
        };
        let idx = &self.idx;
        let layouts = crate::core::field_layouts(&items, &|t: &CoreType| idx.field_shape(t), 0);
        let f = layouts
            .get(index)
            .ok_or_else(|| EmitError::internal("internal: tuple field index out of range"))?;
        Ok(f.offset)
    }

    // -- field read/write protocols --------------------------------------------------------

    fn read_at_block(&mut self, slot: u16, offset: u16, ty: &CoreType) -> Result<VRef, EmitError> {
        // Absolute block offset = header(4) + payload offset.
        let off = offset as u32 + 4;
        if off > u16::MAX as u32 {
            return Err(EmitError::internal("internal: block field offset overflow"));
        }
        let off = off as u16;
        // Address → FT (ADD FT,i16 handles any offset).
        self.il(2, format!("\tpick\tde,{}", slot));
        self.il(1, "\tld\tft,de");
        self.il(4, format!("\tadd\tft,{}", fmt16(off)));
        match self.class_of(ty) {
            ValueClass::Unit => Ok(VRef::None),
            ValueClass::Byte => {
                // Single hub-byte load: T takes the byte and FT (the pointer)
                // dies with it — `ld t,(ft)` is correct for the byte class.
                self.il(1, "\tld\tt,(ft)");
                Ok(VRef::T)
            }
            ValueClass::Word => {
                // K5: the word load goes through the general-pair borrow —
                // `ld t,(ft)` would write the LOW half of the pointer it is
                // reading, corrupting the second byte's address.
                self.load_word_ft();
                Ok(VRef::FT)
            }
            ValueClass::Double => {
                let s = self.alloc_scratch(2)?;
                // LSW at [off], MSW at [off+2] (LE); park MSW-first. The BC
                // borrow steps the pointer past the LSW word, so the MSW
                // pair loads straight through BC (FT's stale value is
                // already parked).
                self.load_word_ft();
                self.store_ft_slot(s + 1);
                self.il(1, "\tld\tt,(bc+)");
                self.il(1, "\tld\tf,(bc+)");
                self.store_ft_slot(s);
                Ok(VRef::Pair32(s))
            }
        }
    }

    /// Write one packed field (payload-relative `offset`, `size` bytes) of the
    /// block whose pointer is in slot `pslot`, from the value parked in slot
    /// `vslot` (byte/word forms read the cell; Double takes two cells).
    fn write_field(&mut self, pslot: u16, offset: u16, size: u16, vslot: u16) {
        // Address → FT.
        let addr = offset as u32 + 4;
        self.il(2, format!("\tpick\tde,{}", pslot));
        self.il(1, "\tld\tft,de");
        self.il(4, format!("\tadd\tft,{}", fmt16(addr as u16)));
        match size {
            0 => {}
            1 => {
                self.il(2, format!("\tpick\tde,{}", vslot));
                self.il(1, "\tld\t(ft+),e");
            }
            2 => {
                self.il(2, format!("\tpick\tde,{}", vslot));
                self.il(1, "\tld\t(ft+),e");
                self.il(1, "\tld\t(ft+),d");
            }
            4 => {
                // LSW cell (vslot+1) then MSW cell (vslot) — LE order.
                self.il(2, format!("\tpick\tde,{}", vslot + 1));
                self.il(1, "\tld\t(ft+),e");
                self.il(1, "\tld\t(ft+),d");
                self.il(2, format!("\tpick\tde,{}", vslot));
                self.il(1, "\tld\t(ft+),e");
                self.il(1, "\tld\t(ft+),d");
            }
            n => {
                // Generic (should not occur for pinned layouts).
                for i in 0..n {
                    let _ = i;
                }
            }
        }
    }

    /// Write a block header (rc = 1, size = payload) at the block pointer in
    /// slot `pslot`, plus the optional tag byte.
    fn write_header(&mut self, pslot: u16, payload: u16, tag: Option<u8>) {
        self.il(2, format!("\tpick\tde,{}", pslot));
        self.il(2, "\tld\tt,$01");
        self.il(1, "\tld\t(de+),t");
        self.il(2, "\tld\tt,$00");
        self.il(1, "\tld\t(de+),t");
        self.il(2, format!("\tld\tt,{}", fmt16(payload & 0xFF)));
        self.il(1, "\tld\t(de+),t");
        self.il(2, format!("\tld\tt,{}", fmt16(payload >> 8)));
        self.il(1, "\tld\t(de+),t");
        if let Some(tag) = tag {
            self.il(2, format!("\tld\tt,{}", tag));
            self.il(1, "\tld\t(de+),t");
        }
    }

    // -- allocations ---------------------------------------------------------------------

    /// Allocate a block of `payload` bytes (u32 arg — the allocator checks the
    /// representable ceiling); returns the pointer parked in a scratch slot.
    fn alloc_block(&mut self, payload: u32) -> Result<u16, EmitError> {
        self.needs.alloc = true;
        self.needs.free = true;
        let s = self.alloc_scratch(1)?;
        let args = [Arg { v: VRef::Imm32(payload), cells: 2 }];
        let v = self.call_internal("ml8_alloc", &args, ValueClass::Word)?;
        self.to_slot(&v, s)?;
        Ok(s)
    }

    fn emit_ctor_construct(&mut self, e: &CoreExpr) -> Result<VRef, EmitError> {
        // Chain fast path: a right-nested constructor chain (the flat-list-
        // literal shape) is emitted ITERATIVELY — the Rust stack never follows
        // a chain level (Core depth can reach 12000).
        if let Some(levels) = ctor_chain_spine(e) {
            return self.emit_ctor_chain(levels);
        }
        let (adt, tag, fields) = match e {
            CoreExpr::CtorConstruct { adt, tag, fields, .. } => (*adt, *tag, fields),
            _ => return Err(EmitError::internal("internal: not a constructor node")),
        };
        let a = self.adt(adt);
        let c = &a.ctors[tag as usize];
        let payload = c.payload_size;
        // Allocate FIRST: the block slot then sits below every field temp, so
        // each field's temp frees LIFO while the result slot stays tracked
        // (an escaped slot must never be handed out again while live). Field
        // evaluation stays strictly left-to-right; the block pointer lives in
        // a slot, so jals during field evaluation never lose it.
        let p = self.alloc_block(payload as u32)?;
        let d_p = self.scratch_depth();
        self.write_header(p, payload, Some(tag));
        for (i, f) in fields.iter().enumerate() {
            let v = self.expr(f)?;
            let cells = if matches!(self.class_of(f.ty()), ValueClass::Double) { 2 } else { 1 };
            let s = self.alloc_scratch(cells)?;
            self.to_slot(&v, s)?;
            if let Some(fl) = c.fields.get(i) {
                self.write_field(p, fl.offset, fl.size, s);
            }
            self.restore_scratch(d_p);
        }
        Ok(VRef::Slot(p))
    }

    /// Iterative spine emission for a right-nested constructor chain: fields
    /// evaluate top-down (strict LTR), blocks build innermost-first. The Rust
    /// stack never follows a chain level.
    fn emit_ctor_chain(&mut self, levels: Vec<(&CoreExpr, usize)>) -> Result<VRef, EmitError> {
        let d0 = self.scratch_depth();
        // Phase 1 (top-down): park every non-chain field into a scratch slot,
        // keyed by (level index, field index).
        let mut field_slots: HashMap<(usize, usize), u16> = HashMap::new();
        for (li, (node, chain_pos)) in levels.iter().enumerate() {
            if let CoreExpr::CtorConstruct { fields, .. } = node {
                for (fi, f) in fields.iter().enumerate() {
                    if fi == *chain_pos {
                        continue; // the chain link — descended, not evaluated here
                    }
                    let v = self.expr(f)?;
                    let cells = if matches!(self.class_of(f.ty()), ValueClass::Double) { 2 } else { 1 };
                    let s = self.alloc_scratch(cells)?;
                    self.to_slot(&v, s)?;
                    field_slots.insert((li, fi), s);
                }
            }
        }
        // The innermost node (below the last chain link) emits recursively —
        // it has no constructor field, so the recursion is O(1) deep.
        let innermost = match levels.last() {
            Some((node, chain_pos)) => match node {
                CoreExpr::CtorConstruct { fields, .. } => &fields[*chain_pos],
                _ => return Err(EmitError::internal("internal: chain level is not a constructor")),
            },
            None => return Err(EmitError::internal("internal: empty ctor chain")),
        };
        let cur = self.expr(innermost)?; // pointer VRef of the innermost block
        let ip = self.alloc_scratch(1)?;
        self.to_slot(&cur, ip)?;
        // Phase 2 (bottom-up): build each level around the cell below.
        for li in (0..levels.len()).rev() {
            let (node, chain_pos) = levels[li];
            let (adt, tag, fields) = match node {
                CoreExpr::CtorConstruct { adt, tag, fields, .. } => (*adt, *tag, fields),
                _ => return Err(EmitError::internal("internal: chain level is not a constructor")),
            };
            let _ = fields;
            let a = self.adt(adt);
            let c = &a.ctors[tag as usize];
            let payload = c.payload_size;
            let p = self.alloc_block(payload as u32)?;
            self.write_header(p, payload, Some(tag));
            for (fi, fl) in c.fields.iter().enumerate() {
                let src = if fi == chain_pos {
                    ip // the cell built below (innermost first)
                } else {
                    match field_slots.get(&(li, fi)) {
                        Some(&s) => s,
                        None => {
                            return Err(EmitError::internal(
                                "internal: chain field temp missing",
                            ))
                        }
                    }
                };
                self.write_field(p, fl.offset, fl.size, src);
            }
            // This level's block pointer becomes the chain value one level up.
            self.to_slot(&VRef::Slot(p), ip)?;
        }
        // Copy the result out into a fresh top-of-stack slot so the whole
        // temp area can be freed LIFO while the result stays tracked.
        let result = self.alloc_scratch(1)?;
        self.to_slot(&VRef::Slot(ip), result)?;
        self.restore_scratch(d0);
        Ok(VRef::Slot(result))
    }

    fn emit_tuple_construct(
        &mut self,
        fields: &[CoreExpr],
        ty: &CoreType,
        _span: crate::span::Span,
    ) -> Result<VRef, EmitError> {
        let items = match ty {
            CoreType::Tuple(items) => items.clone(),
            _ => return Err(EmitError::internal("internal: tuple construct on a non-tuple type")),
        };
        let idx = &self.idx;
        let layouts = crate::core::field_layouts(&items, &|t: &CoreType| idx.field_shape(t), 0);
        let payload: u16 = layouts.iter().map(|f| f.size).sum();
        // Allocate FIRST (block slot below every field temp — the result slot
        // stays tracked; see emit_ctor_construct).
        let p = self.alloc_block(payload as u32)?;
        let d_p = self.scratch_depth();
        self.write_header(p, payload, None); // tuples carry no tag
        for (i, f) in fields.iter().enumerate() {
            let v = self.expr(f)?;
            let cells = if matches!(self.class_of(f.ty()), ValueClass::Double) { 2 } else { 1 };
            let s = self.alloc_scratch(cells)?;
            self.to_slot(&v, s)?;
            if let Some(fl) = layouts.get(i) {
                self.write_field(p, fl.offset, fl.size, s);
            }
            self.restore_scratch(d_p);
        }
        Ok(VRef::Slot(p))
    }

    fn emit_closure_construct(
        &mut self,
        code: crate::core::FnId,
        captures: &[CoreExpr],
        span: crate::span::Span,
    ) -> Result<VRef, EmitError> {
        let f = self.fn_at(code);
        let caps = f.abi.captures.clone();
        if caps.len() != captures.len() {
            return Err(EmitError::new(
                span,
                format!(
                    "internal: closure record capture count {} != code function capture layout {}",
                    captures.len(),
                    caps.len()
                ),
            ));
        }
        let payload: u16 = caps
            .iter()
            .map(|c| c.offset as u32 + c.size as u32)
            .max()
            .unwrap_or(2)
            .max(2) as u16;
        // The record's code function is a closure stage wrapper: note it for
        // the universal-release drain dispatch (module docs).
        self.note_cl_code(code);
        // Allocate FIRST (block slot below every capture temp — the result
        // slot stays tracked; see emit_ctor_construct).
        let p = self.alloc_block(payload as u32)?;
        let d_p = self.scratch_depth();
        // Header (rc = 1, size = payload); the record's `code : u16` sits at
        // payload+0 = block+4 — an address constant (the code label).
        self.write_header(p, payload, None);
        let code_label = f.label.clone();
        self.il(2, format!("\tpick\tde,{}", p));
        self.il(2, "\tadd\tde,4");
        self.il(4, format!("\tld\tft,{code_label}"));
        self.il(4, "\tld\t(de),ft");
        // Captures, left-to-right, at their pinned payload offsets (capture
        // offsets are payload-relative with code at payload+0..1; write_field
        // adds the 4-byte header, so the payload-relative offset passes
        // straight through).
        for (i, cap) in captures.iter().enumerate() {
            let v = self.expr(cap)?;
            let cells = if matches!(self.class_of(cap.ty()), ValueClass::Double) { 2 } else { 1 };
            let s = self.alloc_scratch(cells)?;
            self.to_slot(&v, s)?;
            let cl = &caps[i];
            self.write_field(p, cl.offset, cl.size, s);
            self.restore_scratch(d_p);
        }
        Ok(VRef::Slot(p))
    }

    // -- projection ------------------------------------------------------------------------

    fn emit_project(
        &mut self,
        target: LocalId,
        kind: &CoreProject,
        ty: &CoreType,
    ) -> Result<VRef, EmitError> {
        let s = self.slot_of(target)?;
        match kind {
            CoreProject::CtorField { adt, tag, index, .. } => {
                let a = self.adt(*adt);
                let c = &a.ctors[*tag as usize];
                let f = &c.fields[*index];
                self.read_at_block(s, f.offset, ty)
            }
            CoreProject::TupleField { index, .. } => {
                let off = self.tuple_field_offset(target, *index)?;
                self.read_at_block(s, off, ty)
            }
            CoreProject::ClosureField { index, .. } => {
                // Captures belong to the enclosing stage wrapper's record
                // (the hidden env cell) — M3b emits these projections only
                // inside wrapper bodies.
                let caps = self
                    .ctx
                    .as_ref()
                    .map(|c| c.captures.clone())
                    .unwrap_or_default();
                let cap = caps
                    .get(*index)
                    .ok_or_else(|| EmitError::internal("internal: closure capture index out of range"))?
                    .clone();
                self.read_at_block(s, cap.offset, ty)
            }
        }
    }

    // -- calls --------------------------------------------------------------------------------

    fn emit_app(
        &mut self,
        callee: &CoreCallee,
        args: &[CoreExpr],
        tail: TailMark,
        ty: &CoreType,
        span: crate::span::Span,
    ) -> Result<VRef, EmitError> {
        let d0 = self.scratch_depth();
        // Evaluate the arguments strictly left-to-right into scratch slots
        // (the Let-chain contract; allocation nodes may appear at use sites —
        // jal's clobber registers, never the parked slots).
        let mut temps: Vec<(u16, u16)> = vec![];
        for a in args {
            let v = self.expr(a)?;
            let cells = self.cells_of(a.ty());
            let s = self.alloc_scratch(cells)?;
            self.to_slot(&v, s)?;
            temps.push((s, cells));
        }
        let class = self.class_of(ty);

        // Resolve the target label (direct callees only).
        let direct_label: Option<String> = match callee {
            CoreCallee::Func { func } => Some(self.fn_at(*func).label.clone()),
            CoreCallee::Builtin { builtin } => {
                let b = self.builtin_at(*builtin);
                self.collect_builtin_runtime(*builtin);
                Some(b.label.clone())
            }
            CoreCallee::Extern { extern_id } => {
                let x = self.extern_at(*extern_id);
                self.collect_extern_needs(*extern_id);
                Some(format!("ml8_extern_{}", x.name))
            }
            CoreCallee::Value { .. } => None,
        };

        match (&tail, &direct_label) {
            (TailMark::NonTail, Some(label)) => {
                self.push_temp_cells(&temps);
                self.il(5, format!("\tjal\t{label}"));
                self.restore_scratch(d0);
                Ok(match class {
                    ValueClass::Unit => VRef::None,
                    ValueClass::Byte => VRef::T,
                    ValueClass::Word => VRef::FT,
                    ValueClass::Double => VRef::Ladder,
                })
            }
            (TailMark::DirectTail, Some(label)) => {
                self.emit_tail(&temps, TailTarget::Label(label.clone()))?;
                self.restore_scratch(d0);
                Ok(VRef::None)
            }
            (_, None) => {
                // Indirect: the record pointer is arg 0 (the hidden env cell).
                let local = match callee {
                    CoreCallee::Value { local } => *local,
                    _ => {
                        return Err(EmitError::new(
                            span,
                            "internal: tail mark on an unreachable target shape",
                        ))
                    }
                };
                let rs = self.alloc_scratch(1)?;
                let rec = VRef::Slot(self.slot_of(local)?);
                self.to_slot(&rec, rs)?;
                let mut temps2 = vec![(rs, 1u16)];
                temps2.extend(temps.iter().copied());
                match tail {
                    TailMark::NonTail => {
                        self.push_temp_cells(&temps2);
                        let shift = temps2.iter().map(|t| t.1).sum::<u16>();
                        self.il(2, format!("\tpick\tde,{}", rs + shift));
                        self.il(1, "\tld\tft,de");
                        self.il(2, "\tadd\tft,4");
                        // K5: code word through the general-pair borrow.
                        self.load_word_ft();
                        self.il(1, "\tjal\t(ft)");
                        self.restore_scratch(d0);
                        Ok(match class {
                            ValueClass::Unit => VRef::None,
                            ValueClass::Byte => VRef::T,
                            ValueClass::Word => VRef::FT,
                            ValueClass::Double => VRef::Ladder,
                        })
                    }
                    TailMark::IndirectTail => {
                        self.emit_tail(&temps2, TailTarget::Record(rs))?;
                        self.restore_scratch(d0);
                        Ok(VRef::None)
                    }
                    TailMark::DirectTail => Err(EmitError::internal(
                        "internal: direct tail mark on a value callee",
                    )),
                }
            }
            (TailMark::IndirectTail, Some(_)) => Err(EmitError::new(
                span,
                "internal: indirect tail mark on a direct target",
            )),
        }
    }

    // -- short circuit / RC -------------------------------------------------------------------

    fn emit_short_circuit(
        &mut self,
        op: CoreLogicOp,
        lhs: &CoreExpr,
        rhs: &CoreExpr,
    ) -> Result<VRef, EmitError> {
        let d0 = self.scratch_depth();
        let l = self.expr(lhs)?;
        self.to_t(&l)?;
        self.restore_scratch(d0);
        let l_end = self.fresh();
        self.il(2, "\tcmp\tt,$00");
        // && : skip the RHS when the lhs is false (the result IS the lhs 0);
        // || : skip when the lhs is true (the result IS the lhs 1). The
        // skipped RHS performs no effects and takes no traps (M4 task 10).
        let cc = match op {
            CoreLogicOp::And => "eq",
            CoreLogicOp::Or => "ne",
        };
        self.jump(Jump::Jcc(cc.into(), l_end.clone()));
        let r = self.expr(rhs)?;
        self.to_t(&r)?;
        self.label(l_end);
        Ok(VRef::T)
    }

    fn emit_retain(&mut self, value: &CoreExpr) -> Result<VRef, EmitError> {
        self.needs.retain = true;
        let v = self.expr(value)?;
        let s = self.alloc_scratch(1)?;
        self.to_slot(&v, s)?;
        let args = [Arg { v: VRef::Slot(s), cells: 1 }];
        self.call_internal("ml8_retain", &args, ValueClass::Unit)?;
        // The value itself is still in the slot (the caller's discipline frees
        // it once the value is consumed).
        Ok(VRef::Slot(s))
    }

    fn emit_release(&mut self, value: &CoreExpr) -> Result<VRef, EmitError> {
        let d0 = self.scratch_depth();
        let v = self.expr(value)?;
        let ty = value.ty().clone();
        let fam = self.ensure_family(&ty)?;
        match fam {
            Some(fam) => {
                let label = self.family_release_label(&fam);
                let args = [Arg { v, cells: 1 }];
                self.call_internal(&label, &args, ValueClass::Unit)?;
            }
            None => {
                // No block (immediate/scalar): nothing to release.
            }
        }
        self.restore_scratch(d0);
        Ok(VRef::None)
    }

    // -- family labels (shared with plans.rs / runtime.rs) ------------------------------------

    pub(crate) fn family_release_label(&self, fam: &Family) -> String {
        match fam {
            Family::Adt(inst) => format!("ml8_release_adt{}", inst),
            Family::Seq => "ml8_release_seq".into(),
            Family::File => "ml8_release_file".into(),
            Family::Cl => "ml8_release_cl".into(),
            Family::Tuple(items) => format!("ml8_release_tuple_{}", self.type_mangle(items)),
        }
    }

    pub(crate) fn family_dtor_label(&self, fam: &Family) -> String {
        match fam {
            Family::Adt(inst) => {
                let a = self.adt(*inst);
                let mangle = a.label.strip_prefix("ml8_adt_").unwrap_or(&a.label).to_string();
                format!("ml8_dtor_{mangle}")
            }
            Family::Seq => "ml8_dtor_seq".into(),
            Family::File => "ml8_dtor_file".into(),
            Family::Cl => "ml8_dtor_cl".into(),
            Family::Tuple(items) => format!("ml8_dtor_tuple_{}", self.type_mangle(items)),
        }
    }

    pub(crate) fn family_wl_label(&self, fam: &Family) -> String {
        match fam {
            Family::Adt(inst) => format!("ml8_wl_adt{}", inst),
            Family::Seq => "ml8_wl_seq".into(),
            Family::File => "ml8_wl_file".into(),
            Family::Cl => "ml8_wl_cl".into(),
            Family::Tuple(items) => format!("ml8_wl_tuple_{}", self.type_mangle(items)),
        }
    }

    /// A deterministic mangle fragment for a type list (tuple family names).
    pub(crate) fn type_mangle(&self, items: &[CoreType]) -> String {
        let mut out = String::new();
        for (i, it) in items.iter().enumerate() {
            if i > 0 {
                out.push('_');
            }
            if let Some(id) = self.idx.id_of(it) {
                out.push_str(&self.prog.type_at(id).mangle);
            } else {
                out.push_str(&it.simple_name());
            }
        }
        out
    }

    /// Runtime-need collection for a builtin call site — delegates to the
    /// driver's collector (raw members, conversions, M5 namespace imports).
    pub(crate) fn collect_builtin_runtime(&mut self, bid: crate::core::BuiltinId) {
        self.collect_builtin_needs(bid);
    }
}

// ---------------------------------------------------------------------------
// Binder collection (iterative — chain-depth discipline)
// ---------------------------------------------------------------------------

/// Collect the body's frame binders in deterministic pre-order: let binders
/// and match-extraction outputs (params are handled by the caller).
///
/// K6: a let binder's frame type is the VALUE's type (`value.ty()`), not the
/// Let node's own `ty` — the node's type is the type of the whole let
/// expression (its BODY). Using it mis-sized every 32-bit binder slot (one
/// cell instead of two: the next binder's MSW store clobbered this binder's
/// LSW) and mis-typed let-bound tuples (field projections then resolved
/// through the body type). The extraction outputs carry their own type and
/// are taken as recorded.
pub(crate) fn collect_binders(body: &CoreExpr) -> Vec<(LocalId, CoreType)> {
    let mut out: Vec<(LocalId, CoreType)> = vec![];
    let mut seen: std::collections::HashSet<LocalId> = std::collections::HashSet::new();
    let mut work: Vec<&CoreExpr> = vec![body];
    while let Some(node) = work.pop() {
        match node {
            CoreExpr::Let { local, value, .. } => {
                if seen.insert(*local) {
                    out.push((*local, value.ty().clone()));
                }
                crate::core::push_children_rev(node, &mut work);
            }
            CoreExpr::Match { arms, .. } => {
                // Steps precede the arm bodies: collect extraction outputs
                // arm-by-arm in written order (reverse-push pops forward).
                for arm in arms.iter().rev() {
                    for s in arm.steps.iter().rev() {
                        match s {
                            CoreStep::ExtractCtorField { out: l, ty, .. }
                            | CoreStep::ExtractTupleField { out: l, ty, .. } => {
                                if seen.insert(*l) {
                                    out.push((*l, ty.clone()));
                                }
                            }
                            _ => {}
                        }
                    }
                }
                for arm in arms.iter().rev() {
                    work.push(&arm.body);
                }
            }
            _ => {
                crate::core::push_children_rev(node, &mut work);
            }
        }
    }
    out
}

/// Does this body emit any `JAL`? The emitter's HL-save requirement: the
/// brief's `saves_hl` counts non-tail `App` calls only, but RC ops
/// (retain/release), allocations, arithmetic helpers and eq routines all jal
/// too, and every JAL clobbers HL.
///
/// N8 audit (2026-12-18, M4 review) — the inventory below is COMPLETE
/// against the current emitter; every construct that jal's is listed:
///
/// | construct | jal target |
/// |---|---|
/// | `App` (NonTail; direct, builtin, extern or value callee) | the callee / wrapper |
/// | `Release` / `Retain` | the family release entry / `ml8_retain` |
/// | `Eq` | the per-node eq routine (`ml8_eqcmp_k`) |
/// | `Ord` on the string domain | `ml8_ordstr` |
/// | `Bin` Mul / Div / Mod | `ml8_mul16[w]` / `ml8_mul32` / the div family |
/// | `Bin` Lsl/Lsr/Asr on 32-bit | `ml8_shl32` / `ml8_shr32` / `ml8_sar32` |
/// | `CtorConstruct` / `TupleConstruct` / `ClosureConstruct` | `ml8_alloc` |
/// | `Match` step `TestStrEq` | `ml8_eqseq` |
///
/// Deliberately NOT jal'ing (inline sequences, no inventory entry needed):
/// add/sub/bitwise/neg at every width (the 32-bit composed forms are inline
/// two-word sequences), conversions (`convert_seq`), projections, globals
/// read/assign, string literals and nullary statics (data references), tail
/// calls (`J`, never `JAL`). Adding a jal-emitting construct REQUIRES
/// extending this inventory (or deriving the requirement from a measure
/// pass — rejected for M4: `saves_hl` feeds the frame context before the
/// measure pass runs); a missed entry shows up as a clobbered-link fault on
/// the first emitted program of that shape.
fn emits_a_call(body: &CoreExpr) -> bool {
    let mut found = false;
    let mut work: Vec<&CoreExpr> = vec![body];
    while let Some(node) = work.pop() {
        let hit = match node {
            CoreExpr::App { tail, .. } => matches!(tail, TailMark::NonTail),
            CoreExpr::Release { .. } | CoreExpr::Retain { .. } => true,
            CoreExpr::Eq { .. } => true,
            CoreExpr::Ord { domain, .. } => matches!(domain, CoreOrdered::String),
            CoreExpr::Bin { op, ty, .. } => {
                matches!(op, CoreBinOp::Mul)
                    || op.is_dividing()
                    || (matches!(op, CoreBinOp::Lsl | CoreBinOp::Lsr | CoreBinOp::Asr)
                        && matches!(ty.as_int(), Some(IntTy::I32 | IntTy::U32)))
            }
            CoreExpr::CtorConstruct { .. } | CoreExpr::TupleConstruct { .. } => true,
            CoreExpr::ClosureConstruct { .. } => true,
            CoreExpr::Match { arms, .. } => {
                found |= arms
                    .iter()
                    .any(|a| a.steps.iter().any(|s| matches!(s, CoreStep::TestStrEq { .. })));
                false
            }
            _ => false,
        };
        if hit {
            found = true;
        }
        crate::core::push_children_rev(node, &mut work);
    }
    found
}

//! Destructor families and equality routines (M4 tasks 4 + 10; brief §3.3).
//!
//! # Destructor families
//!
//! One release entry + destructor + worklist head per family (the module
//! docs pin the worklist interpretation: per-type heads, each threaded via
//! the dead block's `rc` field, drained by one iterative sweep — nothing
//! recurses over data depth). Families:
//!
//! - ADT instance — from [`DtorPlan::TagDispatch`] (tag-dispatched pointer
//!   field release) or [`DtorPlan::SpineLoop`] (the single-spine list loop:
//!   head fields released per cell, tail followed with a sound ownership
//!   transfer — an exclusive tail transfers (free this cell, continue with
//!   the tail); a shared tail is RELEASED (not freed) and the spine stops;
//!   a static nil tail just frees this cell);
//! - closure records — ONE universal family whose drain dispatches on the
//!   record's `code` field to the per-code [`DtorPlan::Closure`] destructor
//!   (pointer captures released, then the record freed);
//! - `string`/`bytes` and `file` — leaf destructors (free only, call-free);
//! - tuples — derived from the packed field layouts (M3 ships no tuple dtor
//!   plans; the pointer fields release through their own families).
//!
//! A destructor CONTRACT: it consumes its block (frees it inline — so a
//! leaf destructor stays call-free and needs no HL save); child releases go
//! through the per-family release entries (jal → the routine saves HL
//! whenever it jal's).
//!
//! # Equality routines
//!
//! One routine per Eq node (`ml8_eqcmp_{k}`, k = preorder walk index over
//! the reachable code — functions by id, initialisers in `inits` order; the
//! emitter's counter increments at node entry, matching the pre-walk) and
//! one per ADT instance referenced by any plan (`ml8_eq_{type_mangle}` —
//! the label the [`EqPlan::Recursive`] docs pin). Comparison carries the
//! compared TYPE alongside the plan (scalar widths and tuple field layouts
//! come from the type; the plans carry the shape). List shapes iterate both
//! spines simultaneously ([`EqPlan::ListSpine`]); recursive shapes terminate
//! through the instance routine (runtime recursion depth = DATA depth for
//! non-list shapes — the documented limitation of [`EqPlan::Recursive`]).

use std::collections::HashMap;

use crate::core::{CoreExpr, CoreType, DtorPlan, EqPlan};

use super::frame::{fmt16, VRef};
use super::layout::{Family, ValueClass};
use super::buf::Jump;
use super::EmitError;
use super::Emitter;

impl<'p> Emitter<'p> {
    // =========================================================================
    // Routine frame helper (hand-emitted runtime functions reuse the frame
    // model: a reserved local area + params above it; scratch via
    // alloc_scratch stays inside the reserved area — the frame.rs guard)
    // =========================================================================

    /// Begin a hand-emitted routine: label + prologue. `n_locals` reserves
    /// the local slot area (scratch allocates from slot 1 upward inside it);
    /// params live at `n_locals + 1 ..`.
    pub(crate) fn begin_routine(
        &mut self,
        label: &str,
        n_locals: u16,
        n_params: u16,
        saves_hl: bool,
    ) {
        use super::frame::FnCtx;
        let ctx = FnCtx {
            label: label.to_string(),
            span: crate::span::Span::default(),
            slots: HashMap::new(),
            param_off: HashMap::new(),
            local_tys: HashMap::new(),
            binders: 0,
            params: n_params,
            // Hand-emitted routines never tail-call: no padding reserved.
            tail_pad: 0,
            saves_hl,
            local_cells: n_locals,
            scratch: vec![],
            scratch_used: 0,
            scratch_max: 0,
            measure: false,
            captures: vec![],
        };
        self.code.label(label);
        self.ctx = Some(ctx);
        self.emit_prologue();
    }

    /// End a hand-emitted routine: epilogue (frame pop + HL restore + return).
    pub(crate) fn end_routine(&mut self) {
        // Unit result with `VRef::None`: the epilogue does no result placement
        // and allocates no slots — it is the fixed frame-pop/return sequence,
        // so the Result is structurally infallible here.
        let _ = self.emit_epilogue(ValueClass::Unit, &VRef::None);
        self.ctx = None;
        self.blank();
    }

    /// The slot of param `j` (0-based) of the current routine.
    pub(crate) fn rparam(&self, j: u16) -> u16 {
        let ctx = self.ctx.as_ref().expect("routine param outside a routine");
        ctx.local_cells + 1 + j
    }

    /// A stable slot holding a value's word (parking register-resident
    /// refs; slot refs pass through).
    pub(crate) fn stable_slot(&mut self, v: &VRef) -> Result<u16, EmitError> {
        match v {
            VRef::Slot(s) => Ok(*s),
            other => {
                let s = self.alloc_scratch(1)?;
                self.to_slot(other, s)?;
                Ok(s)
            }
        }
    }

    // =========================================================================
    // Destructor families
    // =========================================================================

    /// The inline free sequence for the block pointer in slot `s` (no call —
    /// leaf destructors stay call-free): overlay the rc field with the
    /// current free-head, then push the block onto the free list.
    pub(crate) fn emit_free_inline(&mut self, s: u16) {
        self.il(2, format!("\tpick\tde,{}", s));
        self.il(4, "\tld\tbc,ml8_free_head");
        self.il(4, "\tld\tft,(bc)");
        self.il(4, "\tld\t(de),ft"); // [block] = old head (rc overlay)
        self.il(1, "\texg\tft,de"); // FT = block
        self.il(4, "\tld\t(bc),ft"); // free_head = block
    }

    /// Emit one release/dtor family (runtime phase; encounter order).
    pub(crate) fn emit_family(&mut self, fam: &Family) -> Result<(), EmitError> {
        match fam {
            Family::Adt(inst) => self.emit_adt_family(*inst),
            Family::Seq | Family::File => self.emit_leaf_family(fam),
            Family::Cl => self.emit_cl_release(),
            Family::Tuple(items) => self.emit_tuple_family(fam, items),
        }
    }

    /// Leaf family (string/bytes, file): the standard release entry + a
    /// free-only destructor.
    fn emit_leaf_family(&mut self, fam: &Family) -> Result<(), EmitError> {
        let rel = self.family_release_label(fam);
        let wl = self.family_wl_label(fam);
        let dtor = self.family_dtor_label(fam);
        self.emit_release_entry(&rel, &wl);
        self.comment(&format!(
            "{dtor}: leaf destructor — return the block to the allocator (inline free, call-free)"
        ));
        self.begin_routine(&dtor, 2, 1, false);
        self.emit_free_inline(self.rparam(0));
        self.end_routine();
        Ok(())
    }

    /// The standard release entry (per family): rc check/decrement, thread
    /// onto the family worklist at zero, guarded drain. The drain jal
    /// clobbers HL, so the entry saves it.
    fn emit_release_entry(&mut self, rel: &str, wl: &str) {
        self.comment(&format!(
            "release(ptr) family `{wl}` — rc==0 immortals are no-ops; a dead block threads onto the worklist via its rc field"
        ));
        self.begin_routine(rel, 2, 1, true);
        let p = self.rparam(0);
        self.il(2, format!("\tpick\tde,{}", p));
        self.il(4, "\tld\tft,(de)"); // FT = rc (DE preserved)
        self.il(1, "\ttst\tft");
        // The static case (rc == 0) is the immortal no-op: straight to the
        // epilogue.
        let l_epi = self.fresh();
        self.jump(Jump::Jcc("eq".into(), l_epi.clone()));
        // TST wrote its flags into F — the high half of FT — so FT is no
        // longer rc. Reload before the decrement (M5 review M-1: an rc of
        // 256+ decremented on (flags<<8)|rc_lo and stored the low byte back,
        // silently collapsing the count). DE still holds ptr.
        self.il(4, "\tld\tft,(de)"); // reload rc
        self.il(2, "\tsub\tft,1");
        self.il(1, "\ttst\tft");
        let l_store = self.fresh();
        self.jump(Jump::Jcc("ne".into(), l_store.clone()));
        // Dead: thread onto the worklist (rc field = next pointer).
        self.il(4, format!("\tld\tbc,{wl}"));
        self.il(4, "\tld\tft,(bc)"); // FT = current head
        self.il(4, "\tld\t(de),ft"); // [ptr] = head
        self.il(1, "\texg\tft,de"); // FT = ptr
        self.il(4, "\tld\t(bc),ft"); // head = ptr
        // Guarded drain: never re-entered from inside a destructor.
        self.il(4, "\tld\tbc,ml8_draining");
        self.il(3, "\tld\tt,(bc)");
        self.il(2, "\tcmp\tt,$00");
        let l_nodrain = self.fresh();
        self.jump(Jump::Jcc("ne".into(), l_nodrain.clone()));
        self.il(2, "\tld\tt,$01");
        self.il(3, "\tld\t(bc),t");
        self.il(5, "\tjal\tml8_drain");
        // The drain call CLOBBERS BC (the sweep threads every worklist head
        // through it), so the clearing store must re-derive the address.
        // The old `ld (bc),t` after the jal wrote to whatever BC held at
        // return — &ml8_drain_any — leaving ml8_draining stuck at 1: every
        // later release then skipped its guarded drain and dead blocks piled
        // up on the worklists uncollected (M4 runtime escalation).
        self.il(4, "\tld\tbc,ml8_draining");
        self.il(2, "\tld\tt,$00");
        self.il(3, "\tld\t(bc),t");
        self.label(l_nodrain);
        self.jump(Jump::J(l_epi.clone()));
        self.label(l_store);
        // The second TST wrote F again: reload rc and recompute the
        // decremented value — never store a flags-clobbered FT (M5 review
        // M-1). DE still holds ptr (only the taken branch reaches here).
        self.il(4, "\tld\tft,(de)");
        self.il(2, "\tsub\tft,1");
        self.il(4, "\tld\t(de),ft"); // [ptr] = decremented rc
        self.label(l_epi);
        self.end_routine();
    }

    /// ADT instance family: the release entry + the plan's destructor.
    fn emit_adt_family(&mut self, inst: u32) -> Result<(), EmitError> {
        let rel = self.family_release_label(&Family::Adt(inst));
        let wl = self.family_wl_label(&Family::Adt(inst));
        let dtor = self.family_dtor_label(&Family::Adt(inst));
        self.emit_release_entry(&rel, &wl);
        let plan = self
            .prog
            .rc
            .adt_dtors
            .get(inst as usize)
            .and_then(|p| p.clone())
            .ok_or_else(|| {
                EmitError::internal(format!("internal: ADT instance {inst} has no destructor plan"))
            })?;
        match plan {
            DtorPlan::TagDispatch { tag_fields, .. } => {
                self.emit_tagdispatch_dtor(&dtor, inst, &tag_fields)?;
            }
            DtorPlan::SpineLoop { cons_tag, head_fields, tail_field, .. } => {
                self.emit_spine_dtor(&dtor, inst, cons_tag, &head_fields, tail_field)?;
            }
            other => {
                return Err(EmitError::internal(format!(
                    "internal: unexpected destructor plan for ADT instance {inst}: {other:?}"
                )));
            }
        }
        Ok(())
    }

    /// Release the pointer field at payload-relative `offset` of the block in
    /// slot `pslot`: load the child pointer into FT and call the child
    /// family's release (the call parks it into its own arg temp).
    fn emit_release_field(&mut self, pslot: u16, offset: u16, ty: &CoreType) -> Result<(), EmitError> {
        let addr = offset as u32 + 4;
        if addr > u16::MAX as u32 {
            return Err(EmitError::internal("internal: field offset overflow"));
        }
        self.il(2, format!("\tpick\tde,{}", pslot));
        self.il(1, "\tld\tft,de");
        self.il(4, format!("\tadd\tft,{}", fmt16(addr as u16)));
        self.load_word_ft(); // K5: FT = child pointer (general-pair borrow)
        let fam = self
            .rc_family(ty)
            .ok_or_else(|| EmitError::internal("internal: pointer field without an RC family"))?;
        self.ensure_family_collected(&fam);
        let label = self.family_release_label(&fam);
        let args = [super::frame::Arg { v: VRef::FT, cells: 1 }];
        self.call_internal(&label, &args, ValueClass::Unit)?;
        Ok(())
    }

    /// Ensure a family is in the emission queue (idempotent; used by the
    /// hand-emitted destructors that release typed children).
    fn ensure_family_collected(&mut self, fam: &Family) {
        if self.needs.family_seen.insert(fam.clone()) {
            self.needs.families.push(fam.clone());
        }
    }

    /// Tag-dispatched destructor: read the tag, release exactly the matching
    /// constructor's pointer fields, then free the block inline.
    ///
    /// Chain discipline (F-1 / M5.1): the chain EXITS after a matched arm.
    /// A matched arm's child releases (`emit_release_field` → `jal`) clobber
    /// T, so a fallthrough into the next `cmp t,<tag>` would compare the
    /// polluted T against the next tag — when the pollution happens to equal
    /// that tag the arm phantom-matches and releases another constructor's
    /// fields against this block (wrong-field/wild release — the F-3
    /// corruption family). Arms are exclusive, so every arm body jumps past
    /// the remaining chain to the free. The mismatch paths preserve T (only
    /// `cmp`/`jcc` sit between the single tag load and the next compare), so
    /// that one load feeds every comparison of the chain.
    fn emit_tagdispatch_dtor(&mut self, label: &str, inst: u32, tag_fields: &[Vec<usize>]) -> Result<(), EmitError> {
        let a = self.adt(inst).clone();
        self.comment(&format!(
            "{label}: tag dispatch — release the live constructor's pointer fields, then free"
        ));
        // Releases children (jal) → saves HL. Reserved locals: 2.
        self.begin_routine(label, 2, 1, true);
        let p = self.rparam(0);
        // The tag byte at payload+0 = block+4.
        self.il(2, format!("\tpick\tde,{}", p));
        self.il(1, "\tld\tft,de");
        self.il(2, "\tadd\tft,4");
        self.il(1, "\tld\tt,(ft)");
        let l_free = self.fresh();
        for (tag, fields) in tag_fields.iter().enumerate() {
            let l_next = self.fresh();
            self.il(2, format!("\tcmp\tt,{}", tag));
            self.jump(Jump::Jcc("ne".into(), l_next.clone()));
            for &fi in fields {
                if let Some(f) = a.ctors[tag].fields.get(fi) {
                    self.emit_release_field(p, f.offset, &f.ty)?;
                }
            }
            // Matched arm: leave the chain — no later compare may run on the
            // T this arm's releases clobbered (F-1).
            self.jump(Jump::J(l_free.clone()));
            self.label(l_next);
        }
        // Defensive fallthrough (the tags are exhaustive): free anyway.
        self.label(l_free);
        self.emit_free_inline(p);
        self.end_routine();
        Ok(())
    }

    /// Single-spine list destructor (the loop optimisation, brief §3.3).
    ///
    /// Frame: param record@L+1; scratch: cell slot + tail slot (allocated
    /// once at emission; the loop is assembly-level, emitted once).
    fn emit_spine_dtor(
        &mut self,
        label: &str,
        inst: u32,
        cons_tag: u8,
        head_fields: &[usize],
        tail_field: usize,
    ) -> Result<(), EmitError> {
        let a = self.adt(inst).clone();
        let cons = &a.ctors[cons_tag as usize];
        let tail_off = cons.fields.get(tail_field).map(|f| f.offset).unwrap_or(0);
        let elem_ty = cons.fields.first().map(|f| f.ty.clone());
        let _ = &elem_ty;
        let rel_self = self.family_release_label(&Family::Adt(inst));
        self.comment(&format!(
            "{label}: single-spine list destructor — O(n) loop; exclusive tails transfer, shared tails release"
        ));
        // Releases children + self-releases (jal) → saves HL. Reserved: 4.
        self.begin_routine(label, 4, 1, true);
        let p = self.rparam(0);
        // cell slot (scratch 1), tail slot (scratch 2) — allocated once.
        let cell = self.alloc_scratch(1).expect("spine cell slot");
        let tail = self.alloc_scratch(1).expect("spine tail slot");
        // cell = ptr.
        self.il(2, format!("\tpick\tde,{}", p));
        self.il(1, "\tld\tft,de");
        self.store_ft_slot(cell);
        let l_loop = self.fresh();
        let l_done = self.fresh();
        self.label(l_loop.clone());
        // tag(cell): payload+0 = block+4.
        self.il(2, format!("\tpick\tde,{}", cell));
        self.il(1, "\tld\tft,de");
        self.il(2, "\tadd\tft,4");
        self.il(1, "\tld\tt,(ft)");
        self.il(2, format!("\tcmp\tt,{}", cons_tag));
        self.jump(Jump::Jcc("ne".into(), l_done.clone()));
        // Release the pointer head fields.
        for &hf in head_fields {
            if let Some(f) = cons.fields.get(hf) {
                self.emit_release_field(cell, f.offset, &f.ty)?;
            }
        }
        // tail = [cell + 4 + tail_off] → tail slot (survives the free call).
        self.il(2, format!("\tpick\tde,{}", cell));
        self.il(1, "\tld\tft,de");
        self.il(4, format!("\tadd\tft,{}", fmt16((tail_off as u32 + 4) as u16)));
        self.load_word_ft(); // K5 load: FT = tail pointer
        self.store_ft_slot(tail);
        // rc_t = [tail].
        self.il(2, format!("\tpick\tde,{}", tail));
        self.il(4, "\tld\tft,(de)");
        // rc_t == 0: static nil — free this cell, stop.
        self.il(1, "\ttst\tft");
        let l_case0 = self.fresh();
        self.jump(Jump::Jcc("eq".into(), l_case0.clone()));
        // rc_t == 1: exclusive — free this cell, continue with the tail.
        self.il(4, "\tld\tbc,$0001");
        // TST wrote its flags into F — FT is no longer rc_t. Reload before
        // the comparison (M5 review M-1: a tail with rc >= 256 could compare
        // as 1 — a shared tail freed as if exclusive). DE still holds the
        // tail pointer (tst/j/ld-bc never write it).
        self.il(4, "\tld\tft,(de)");
        self.il(1, "\tcmp\tft,bc");
        let l_case2 = self.fresh();
        self.jump(Jump::Jcc("ne".into(), l_case2.clone()));
        self.emit_free_inline(cell);
        self.il(2, format!("\tpick\tde,{}", tail));
        self.il(1, "\tld\tft,de");
        self.store_ft_slot(cell);
        self.jump(Jump::J(l_loop.clone()));
        // rc_t >= 2: shared — release our reference (may thread the tail),
        // free this cell, stop.
        self.label(l_case2);
        {
            let args = [super::frame::Arg { v: VRef::Slot(tail), cells: 1 }];
            self.call_internal(&rel_self, &args, ValueClass::Unit)?;
        }
        self.emit_free_inline(cell);
        self.jump(Jump::J(l_done.clone()));
        self.label(l_case0);
        self.emit_free_inline(cell);
        self.label(l_done);
        self.end_routine();
        Ok(())
    }

    /// Closure family: the universal release entry (one worklist for every
    /// record shape — the drain dispatches on the record's `code` field).
    fn emit_cl_release(&mut self) -> Result<(), EmitError> {
        let rel = self.family_release_label(&Family::Cl);
        let wl = self.family_wl_label(&Family::Cl);
        self.emit_release_entry(&rel, &wl);
        Ok(())
    }

    /// Emit one closure-code-function destructor (`ml8_dtor_cl{fid}`):
    /// release the pointer captures, then free the record.
    pub(crate) fn emit_closure_dtor(&mut self, fid: crate::core::FnId) -> Result<(), EmitError> {
        let f = self.fn_at(fid);
        let caps = f.abi.captures.clone();
        let pointer_caps: Vec<usize> = caps
            .iter()
            .enumerate()
            .filter(|(_, c)| c.is_pointer)
            .map(|(i, _)| i)
            .collect();
        let label = format!("ml8_dtor_cl{}", fid);
        let saves_hl = !pointer_caps.is_empty();
        self.comment(&format!(
            "{label}: closure-record destructor — release the pointer captures, then free"
        ));
        self.begin_routine(&label, 2, 1, saves_hl);
        let p = self.rparam(0);
        for &ci in &pointer_caps {
            if let Some(cap) = caps.get(ci) {
                let ty = cap.ty.clone();
                self.emit_release_field(p, cap.offset, &ty)?;
            }
        }
        self.emit_free_inline(p);
        self.end_routine();
        Ok(())
    }

    /// Tuple family: derived destructor (release the pointer fields through
    /// their families, then free) + the standard release entry.
    fn emit_tuple_family(&mut self, fam: &Family, items: &[CoreType]) -> Result<(), EmitError> {
        let rel = self.family_release_label(fam);
        let wl = self.family_wl_label(fam);
        let dtor = self.family_dtor_label(fam);
        self.emit_release_entry(&rel, &wl);
        let idx = &self.idx;
        let layouts = crate::core::field_layouts(items, &|t: &CoreType| idx.field_shape(t), 0);
        let pointer_fields: Vec<(u16, CoreType)> = layouts
            .iter()
            .filter(|f| f.is_pointer)
            .map(|f| (f.offset, f.ty.clone()))
            .collect();
        let saves_hl = !pointer_fields.is_empty();
        self.comment(&format!(
            "{dtor}: tuple destructor — release the pointer fields, then free"
        ));
        self.begin_routine(&dtor, 2, 1, saves_hl);
        let p = self.rparam(0);
        for (off, ty) in &pointer_fields {
            self.emit_release_field(p, *off, ty)?;
        }
        self.emit_free_inline(p);
        self.end_routine();
        Ok(())
    }

    // =========================================================================
    // Equality: pre-walk collection
    // =========================================================================

    /// Pre-walk the reachable code (functions by id, initialisers in `inits`
    /// order — matching the emission order) and record every Eq node's plan
    /// plus the instance routines the plans reference. Iterative.
    pub(crate) fn collect_eq_nodes(&mut self) -> Result<(), EmitError> {
        let mut bodies: Vec<&CoreExpr> = vec![];
        for fid in 0..self.prog.functions.len() {
            if self.reach[fid] {
                if let Some(b) = &self.prog.functions[fid].body {
                    bodies.push(b);
                }
            }
        }
        for &gid in &self.prog.inits {
            if let Some(init) = &self.prog.globals[gid as usize].init {
                bodies.push(init);
            }
        }
        let mut k: usize = 0;
        for body in bodies {
            let mut work: Vec<&CoreExpr> = vec![body];
            while let Some(node) = work.pop() {
                if let CoreExpr::Eq { cmp_ty, .. } = node {
                    let plan = crate::rc::eq_plan_of(cmp_ty, self.prog)?;
                    let label = format!("ml8_eqcmp_{k}");
                    k += 1;
                    self.scan_plan(&plan)?;
                    self.needs.eq_nodes.push(super::EqNodeRec {
                        label,
                        plan: plan.clone(),
                        cmp_ty: cmp_ty.clone(),
                    });
                }
                crate::core::push_children_rev(node, &mut work);
            }
        }
        Ok(())
    }

    /// Scan a plan: record the instance routines it references (with their
    /// structural plans) and the helper needs.
    fn scan_plan(&mut self, plan: &EqPlan) -> Result<(), EmitError> {
        match plan {
            EqPlan::Seq => {
                self.needs.eqseq = true;
            }
            EqPlan::Tuple(plans) => {
                for p in plans {
                    self.scan_plan(p)?;
                }
            }
            EqPlan::Adt { inst, tag_fields } => {
                self.note_instance_plan(*inst, plan.clone());
                for fields in tag_fields {
                    for f in fields {
                        self.scan_plan(f)?;
                    }
                }
            }
            EqPlan::ListSpine { inst, elem, .. } => {
                self.note_instance_plan(*inst, plan.clone());
                self.scan_plan(elem)?;
            }
            EqPlan::Recursive { inst } => {
                // The structural plan for `inst` appears elsewhere in the tree
                // (the re-entry happened inside its own construction); record
                // the reference so the emission order is deterministic.
                if self.needs.eq_instance_seen.insert(*inst) {
                    self.needs.eq_instances.push(*inst);
                    self.needs.eq_instance_plan.insert(*inst, EqPlan::Impossible);
                }
            }
            EqPlan::Scalar | EqPlan::Impossible => {}
        }
        Ok(())
    }

    fn note_instance_plan(&mut self, inst: u32, plan: EqPlan) {
        if self.needs.eq_instance_seen.insert(inst) {
            self.needs.eq_instances.push(inst);
        }
        if matches!(plan, EqPlan::Recursive { .. }) {
            // A bare reference: record it only when nothing else did — the
            // structural plan (from another node's tree) supplies the body.
            self.needs
                .eq_instance_plan
                .entry(inst)
                .or_insert(EqPlan::Impossible);
        } else if self.needs.eq_instance_structural.insert(inst) {
            // The first STRUCTURAL plan wins (a later identical-shape plan
            // changes nothing — the plan shape is a function of the type).
            self.needs.eq_instance_plan.insert(inst, plan);
        }
    }

    // =========================================================================
    // Equality: the per-node call site
    // =========================================================================

    /// The per-Eq-node call site: stage both sides, push the cells, call the
    /// node's routine, negate when `<>`. The counter indexes at node entry
    /// (before the children) so it matches the pre-walk order; the measure
    /// pass uses a dummy label (its output is discarded).
    pub(crate) fn emit_eq_node(
        &mut self,
        _cmp_ty: &CoreType,
        negated: bool,
        lhs: &CoreExpr,
        rhs: &CoreExpr,
        _span: crate::span::Span,
    ) -> Result<VRef, EmitError> {
        let measuring = self.ctx.as_ref().map(|c| c.measure).unwrap_or(false);
        let label = if measuring {
            "ml8_eqcmp_dummy".to_string()
        } else {
            let k = self.needs.eq_node_ctr_used;
            if k >= self.needs.eq_nodes.len() {
                return Err(EmitError::internal(
                    "internal: Eq node emission order diverged from the pre-walk",
                ));
            }
            self.needs.eq_node_ctr_used = k + 1;
            self.needs.eq_nodes[k].label.clone()
        };
        let d0 = self.scratch_depth();
        // K10b: the cell counts come from the compared TYPE (32-bit = two
        // cells per side) — the old `Operand::cells()` reported 1 for a
        // parked 32-bit pair and under-pushed the callee's argument cells.
        // A 32-bit Slot operand re-wraps as `Pair32` so `to_slot` copies
        // BOTH cells into the call temp (a plain Slot copies one).
        let (l, l_cells) = self.stage_operand(lhs)?;
        let (r, r_cells) = self.stage_operand(rhs)?;
        let l_vref = match (l_cells, &l) {
            (2, super::ops::Operand::Slot(s)) => VRef::Pair32(*s),
            _ => l.to_vref(),
        };
        let r_vref = match (r_cells, &r) {
            (2, super::ops::Operand::Slot(s)) => VRef::Pair32(*s),
            _ => r.to_vref(),
        };
        let args = [
            super::frame::Arg { v: l_vref, cells: l_cells },
            super::frame::Arg { v: r_vref, cells: r_cells },
        ];
        self.call_internal(&label, &args, ValueClass::Byte)?;
        if negated {
            self.il(2, "\txor\tt,$01");
        }
        self.restore_scratch(d0);
        Ok(VRef::T)
    }

    // =========================================================================
    // Equality: routine bodies (runtime phase)
    // =========================================================================

    /// Emit one Eq-node routine body from its recorded plan + type.
    pub(crate) fn emit_eq_routine(&mut self, rec: &super::EqNodeRec) -> Result<(), EmitError> {
        let saves_hl = self.plan_calls(&rec.plan);
        self.comment(&format!("{}: structural equality (a, b) -> bool", rec.label));
        // K10b: a 32-bit comparison carries TWO cells per side (MSW at the
        // lower slot index) — the param area is sized from the compared type
        // and `b` starts at the second side's base.
        let c = self.cells_of(&rec.cmp_ty);
        // Reserved locals: generous for nested tuple/seq compares.
        self.begin_routine(&rec.label, 16, 2 * c, saves_hl);
        let a = self.rparam(0);
        let b = self.rparam(c);
        self.emit_plan_compare(
            &rec.plan,
            &rec.cmp_ty,
            &VRef::Slot(a),
            &VRef::Slot(b),
        )?;
        self.end_routine();
        Ok(())
    }

    /// Does this plan (or any nested field plan) require a jal?
    fn plan_calls(&self, plan: &EqPlan) -> bool {
        match plan {
            EqPlan::Scalar => false,
            EqPlan::Seq => true, // eqseq helper
            EqPlan::Tuple(plans) => plans.iter().any(|p| self.plan_calls(p)),
            EqPlan::Adt { .. } | EqPlan::ListSpine { .. } | EqPlan::Recursive { .. } => true,
            EqPlan::Impossible => true,
        }
    }

    /// Emit a comparison of `a` vs `b` (block pointers or scalar slots, per
    /// the plan's domain) leaving T = 0/1. `ty` is the compared type (scalar
    /// widths and tuple field layouts come from it).
    pub(crate) fn emit_plan_compare(
        &mut self,
        plan: &EqPlan,
        ty: &CoreType,
        a: &VRef,
        b: &VRef,
    ) -> Result<(), EmitError> {
        match plan {
            EqPlan::Scalar => self.emit_scalar_eq(ty, a, b),
            EqPlan::Seq => self.emit_seq_eq(a, b),
            EqPlan::Tuple(_) => match ty {
                CoreType::Tuple(items) => self.emit_tuple_eq(plan, items, a, b),
                _ => Err(EmitError::internal("internal: tuple plan without a tuple type")),
            },
            EqPlan::Adt { inst, .. } | EqPlan::ListSpine { inst, .. } | EqPlan::Recursive { inst } => {
                let mangle = self.instance_mangle(*inst);
                let label = format!("ml8_eq_{mangle}");
                let sa = self.stable_slot(a)?;
                let sb = self.stable_slot(b)?;
                let args = [
                    super::frame::Arg { v: VRef::Slot(sa), cells: 1 },
                    super::frame::Arg { v: VRef::Slot(sb), cells: 1 },
                ];
                self.call_internal(&label, &args, ValueClass::Byte)?;
                Ok(())
            }
            EqPlan::Impossible => Err(EmitError::internal(
                "internal: equality reached an impossible plan",
            )),
        }
    }

    /// Scalar equality by width: 1 byte → byte compare; 2 → word; 4 → both
    /// words; unit → always true.
    fn emit_scalar_eq(&mut self, ty: &CoreType, a: &VRef, b: &VRef) -> Result<(), EmitError> {
        let width = match ty {
            CoreType::Unit => 0,
            CoreType::Int(t) => t.size(),
            CoreType::Char | CoreType::Bool => 1,
            _ => {
                return Err(EmitError::internal(
                    "internal: scalar equality on a non-scalar type",
                ))
            }
        };
        if width == 0 {
            self.il(2, "\tld\tt,$01");
            return Ok(());
        }
        let sa = self.stable_slot(a)?;
        let sb = self.stable_slot(b)?;
        if width == 1 {
            // b → C, then a → T, compare.
            self.il(2, format!("\tpick\tde,{}", sb));
            self.il(1, "\tld\tt,e");
            self.il(1, "\tld\tc,t");
            self.il(2, format!("\tpick\tde,{}", sa));
            self.il(1, "\tld\tt,e");
            self.il(1, "\tcmp\tt,c");
        } else if width == 2 {
            self.il(2, format!("\tpick\tde,{}", sb));
            self.il(1, "\tld\tft,de");
            self.il(1, "\tld\tbc,ft");
            self.il(2, format!("\tpick\tde,{}", sa));
            self.il(1, "\tld\tft,de");
            self.il(1, "\tcmp\tft,bc");
        } else {
            // 4 bytes: MSW equal AND LSW equal. K10a: BOTH mismatch paths
            // route to the single false exit — the old LSW-mismatch target
            // sat past the `ld t,$00` and left T unset (garbage-truthy).
            self.il(2, format!("\tpick\tde,{}", sb));
            self.il(1, "\tld\tft,de");
            self.il(1, "\tld\tbc,ft");
            self.il(2, format!("\tpick\tde,{}", sa));
            self.il(1, "\tld\tft,de");
            self.il(1, "\tcmp\tft,bc");
            let l_false = self.fresh();
            self.jump(Jump::Jcc("ne".into(), l_false.clone()));
            self.il(2, format!("\tpick\tde,{}", sb + 1));
            self.il(1, "\tld\tft,de");
            self.il(1, "\tld\tbc,ft");
            self.il(2, format!("\tpick\tde,{}", sa + 1));
            self.il(1, "\tld\tft,de");
            self.il(1, "\tcmp\tft,bc");
            self.jump(Jump::Jcc("ne".into(), l_false.clone()));
            self.il(2, "\tld\tt,$01");
            let l_end = self.fresh();
            self.jump(Jump::J(l_end.clone()));
            self.label(l_false);
            self.il(2, "\tld\tt,$00");
            self.label(l_end);
            return Ok(());
        }
        // Bool result from the flags (eq → 1, ne → 0). NOTE: the jump tests
        // NE and skips the one — jumping ON eq with T=0 would invert every
        // scalar comparison (M4 runtime escalation: `(ln = 3)` came out
        // false while the value was provably 3; widths 1 and 2 shared this
        // tail, width 4 has its own correct form above).
        let l_ne = self.fresh();
        self.il(2, "\tld\tt,$00");
        self.jump(Jump::Jcc("ne".into(), l_ne.clone()));
        self.il(2, "\tld\tt,$01");
        self.label(l_ne);
        Ok(())
    }

    /// string/bytes equality: lengths equal, then the content loop through
    /// `ml8_eqseq` (iterative — no per-element recursion).
    fn emit_seq_eq(&mut self, a: &VRef, b: &VRef) -> Result<(), EmitError> {
        self.needs.eqseq = true;
        let sa = self.stable_slot(a)?;
        let sb = self.stable_slot(b)?;
        // len_a = [a+4..5] → scratch slot; compare with len_b (K5 load).
        let la = self.alloc_scratch(1)?;
        self.load_word_at(sa, 4)?;
        self.store_ft_slot(la);
        self.load_word_at(sb, 4)?;
        self.il(1, "\tld\tbc,ft");
        self.il(2, format!("\tpick\tde,{}", la));
        self.il(1, "\tld\tft,de");
        self.il(1, "\tcmp\tft,bc");
        let l_false = self.fresh();
        self.jump(Jump::Jcc("ne".into(), l_false.clone()));
        // K14: pass the BLOCK pointers — `ml8_eqseq` owns the header offset
        // (+6: rc + length) and adds it to each pointer itself. The old code
        // passed a+6/b+6 and eqseq added +6 AGAIN, comparing the wrong bytes.
        let args = [
            super::frame::Arg { v: VRef::Slot(sa), cells: 1 },
            super::frame::Arg { v: VRef::Slot(sb), cells: 1 },
            super::frame::Arg { v: VRef::Slot(la), cells: 1 },
        ];
        self.call_internal("ml8_eqseq", &args, ValueClass::Byte)?;
        let l_end = self.fresh();
        self.jump(Jump::J(l_end.clone()));
        self.label(l_false);
        self.il(2, "\tld\tt,$00");
        self.label(l_end);
        Ok(())
    }

    /// Tuple equality: per-field compares (extract both fields, recurse on
    /// the field plan + type) chained through a false exit.
    fn emit_tuple_eq(
        &mut self,
        plan: &EqPlan,
        items: &[CoreType],
        a: &VRef,
        b: &VRef,
    ) -> Result<(), EmitError> {
        let field_plans = match plan {
            EqPlan::Tuple(plans) => plans.clone(),
            _ => return Err(EmitError::internal("internal: tuple plan mismatch")),
        };
        let idx = &self.idx;
        let layouts = crate::core::field_layouts(items, &|t: &CoreType| idx.field_shape(t), 0);
        let sa = self.stable_slot(a)?;
        let sb = self.stable_slot(b)?;
        let l_false = self.fresh();
        for (i, fp) in field_plans.iter().enumerate() {
            let Some(fl) = layouts.get(i) else {
                return Err(EmitError::internal("internal: tuple field layout missing"));
            };
            // Per-field scratch restore: the parked field reads (K5 audit)
            // allocate slots — free them before the next field so the
            // routine's reserved local area cannot overrun.
            let d_field = self.scratch_depth();
            let av = self.read_field_vref(sa, fl.offset, &fl.ty)?;
            let bv = self.read_field_vref(sb, fl.offset, &fl.ty)?;
            self.emit_plan_compare(fp, &fl.ty, &av, &bv)?;
            self.il(2, "\tcmp\tt,$00");
            self.jump(Jump::Jcc("eq".into(), l_false.clone()));
            self.restore_scratch(d_field);
        }
        self.il(2, "\tld\tt,$01");
        let l_end = self.fresh();
        self.jump(Jump::J(l_end.clone()));
        self.label(l_false);
        self.il(2, "\tld\tt,$00");
        self.label(l_end);
        Ok(())
    }

    /// Read a block field (payload-relative `offset`, type `ty`) of the block
    /// in slot `s` into a VRef.
    ///
    /// Byte AND word results are PARKED into fresh scratch slots: every
    /// caller reads both sides before comparing (`av` then `bv`), and two
    /// consecutive register-class reads would clobber the first value (K5
    /// audit: live-register clobber at the sibling-read site). The byte
    /// park must zero F first — after `ld t,(ft)`, FT still holds the field
    /// ADDRESS, and `store_ft_slot` parks the whole FT word; parking it
    /// unfixed staged the address instead of the value (M5 escalation:
    /// list/ADT equality compared `(addr)&0xff` against itself and called
    /// every same-shape pair equal — `[1;2;3] = [1;2;4]` came out TRUE).
    /// The parked word is `00:value`; the byte readers (`ld t,e` off the
    /// slot) read the value back. `ld f,$00` writes the F byte as data and
    /// so touches the flag bits — no flag dependency is live between here
    /// and the comparison's own CMP.
    fn read_field_vref(&mut self, s: u16, offset: u16, ty: &CoreType) -> Result<VRef, EmitError> {
        let addr = offset as u32 + 4;
        if addr > u16::MAX as u32 {
            return Err(EmitError::internal("internal: field offset overflow"));
        }
        let addr = addr as u16;
        self.il(2, format!("\tpick\tde,{}", s));
        self.il(1, "\tld\tft,de");
        self.il(4, format!("\tadd\tft,{}", fmt16(addr)));
        match self.class_of(ty) {
            ValueClass::Unit => Ok(VRef::None),
            ValueClass::Byte => {
                self.il(1, "\tld\tt,(ft)");
                self.il(1, "\tld\tf,$00");
                let d = self.alloc_scratch(1)?;
                self.store_ft_slot(d);
                Ok(VRef::Slot(d))
            }
            ValueClass::Word => {
                self.load_word_ft(); // K5
                let d = self.alloc_scratch(1)?;
                self.store_ft_slot(d);
                Ok(VRef::Slot(d))
            }
            ValueClass::Double => {
                let d = self.alloc_scratch(2)?;
                // LSW at [off], MSW at [off+2] (LE); park MSW-first — the BC
                // borrow steps past the LSW, so the MSW pair loads through
                // BC directly (FT's stale value is already parked).
                self.load_word_ft();
                self.store_ft_slot(d + 1); // LSW
                self.il(1, "\tld\tt,(bc+)");
                self.il(1, "\tld\tf,(bc+)");
                self.store_ft_slot(d); // MSW
                Ok(VRef::Pair32(d))
            }
        }
    }

    /// Load the word at [slot + off] into FT (slot holds a block pointer).
    fn load_word_at(&mut self, s: u16, off: u16) -> Result<(), EmitError> {
        self.il(2, format!("\tpick\tde,{}", s));
        self.il(1, "\tld\tft,de");
        self.il(4, format!("\tadd\tft,{}", fmt16(off)));
        self.load_word_ft(); // K5
        Ok(())
    }

    fn instance_mangle(&self, inst: u32) -> String {
        let a = self.adt(inst);
        a.label
            .strip_prefix("ml8_adt_")
            .unwrap_or(&a.label)
            .to_string()
    }

    // =========================================================================
    // Equality: instance routines (runtime phase)
    // =========================================================================

    /// Emit the per-instance equality routine (`ml8_eq_{type_mangle}`) from
    /// its structural plan: ListSpine → simultaneous spine iteration;
    /// Adt → tag dispatch with per-field plans.
    pub(crate) fn emit_eq_instance(&mut self, inst: u32) -> Result<(), EmitError> {
        let mangle = self.instance_mangle(inst);
        let label = format!("ml8_eq_{mangle}");
        let plan = self
            .needs
            .eq_instance_plan
            .get(&inst)
            .cloned()
            .ok_or_else(|| {
                EmitError::internal(format!(
                    "internal: instance {inst} referenced without a structural plan"
                ))
            })?;
        self.comment(&format!("{label}: instance equality routine (a, b) -> bool"));
        match &plan {
            EqPlan::ListSpine { nil_tag, cons_tag, elem, .. } => {
                self.emit_eq_spine(&label, inst, *nil_tag, *cons_tag, elem)?;
            }
            EqPlan::Adt { tag_fields, .. } => {
                self.emit_eq_tagdispatch(&label, inst, tag_fields)?;
            }
            _ => {
                return Err(EmitError::internal(
                    "internal: instance routine needs an Adt/ListSpine plan",
                ))
            }
        }
        Ok(())
    }

    /// List instance: simultaneous spine iteration — equal cons tags compare
    /// the head fields with the elem plan and follow both tails in the same
    /// loop; equal nil tags end true; mixed tags end false. Never recurses
    /// per element.
    fn emit_eq_spine(
        &mut self,
        label: &str,
        inst: u32,
        _nil_tag: u8,
        cons_tag: u8,
        elem: &EqPlan,
    ) -> Result<(), EmitError> {
        let a = self.adt(inst).clone();
        let cons = &a.ctors[cons_tag as usize];
        let head_off = cons.fields.first().map(|f| f.offset).unwrap_or(1);
        let tail_off = cons.fields.get(1).map(|f| f.offset).unwrap_or(3);
        let elem_ty = cons.fields.first().map(|f| f.ty.clone()).unwrap_or(CoreType::Unit);
        // saves_hl is unconditional: the element plan may call eq-instance
        // routines (jal clobbers HL); the conservative save is always safe.
        self.begin_routine(label, 16, 2, true);
        let pa = self.rparam(0);
        let pb = self.rparam(1);
        // ca / cb: the current cells (allocated once; the loop is
        // assembly-level, emitted once).
        let ca = self.alloc_scratch(1).expect("spine ca");
        let cb = self.alloc_scratch(1).expect("spine cb");
        // ca = a; cb = b.
        self.il(2, format!("\tpick\tde,{}", pa));
        self.il(1, "\tld\tft,de");
        self.store_ft_slot(ca);
        self.il(2, format!("\tpick\tde,{}", pb));
        self.il(1, "\tld\tft,de");
        self.store_ft_slot(cb);
        let l_loop = self.fresh();
        let l_true = self.fresh();
        let l_false = self.fresh();
        self.label(l_loop.clone());
        // tag_a → C, tag_b → T, compare.
        self.load_tag(ca)?;
        self.il(1, "\tld\tc,t");
        self.load_tag(cb)?;
        self.il(1, "\tcmp\tt,c");
        self.jump(Jump::Jcc("ne".into(), l_false.clone()));
        // Equal tags: cons → compare heads and follow; otherwise both nil → true.
        self.il(2, format!("\tcmp\tt,{}", cons_tag));
        self.jump(Jump::Jcc("ne".into(), l_true.clone()));
        // Head fields with the elem plan.
        let av = self.read_field_vref(ca, head_off, &elem_ty)?;
        let bv = self.read_field_vref(cb, head_off, &elem_ty)?;
        self.emit_plan_compare(elem, &elem_ty, &av, &bv)?;
        self.il(2, "\tcmp\tt,$00");
        self.jump(Jump::Jcc("eq".into(), l_false.clone()));
        // Follow both tails.
        self.follow_tail(ca, tail_off)?;
        self.follow_tail(cb, tail_off)?;
        self.jump(Jump::J(l_loop.clone()));
        self.label(l_true);
        self.il(2, "\tld\tt,$01");
        let l_end = self.fresh();
        self.jump(Jump::J(l_end.clone()));
        self.label(l_false);
        self.il(2, "\tld\tt,$00");
        self.label(l_end);
        self.end_routine();
        Ok(())
    }

    /// cell = [cell + 4 + tail_off] (follow the spine link).
    fn follow_tail(&mut self, cell: u16, tail_off: u16) -> Result<(), EmitError> {
        let off = tail_off as u32 + 4;
        self.il(2, format!("\tpick\tde,{}", cell));
        self.il(1, "\tld\tft,de");
        self.il(4, format!("\tadd\tft,{}", fmt16(off as u16)));
        self.load_word_ft(); // K5 load: FT = tail cell pointer
        self.store_ft_slot(cell);
        Ok(())
    }

    /// Non-list ADT instance: tag dispatch; on equal tags, the matched
    /// constructor's per-field plans in packed order.
    fn emit_eq_tagdispatch(&mut self, label: &str, inst: u32, tag_fields: &[Vec<EqPlan>]) -> Result<(), EmitError> {
        let a = self.adt(inst).clone();
        self.begin_routine(label, 16, 2, true);
        let pa = self.rparam(0);
        let pb = self.rparam(1);
        // tag_a → C, tag_b → T.
        self.load_tag(pa)?;
        self.il(1, "\tld\tc,t");
        self.load_tag(pb)?;
        self.il(1, "\tcmp\tt,c");
        let l_false = self.fresh();
        self.jump(Jump::Jcc("ne".into(), l_false.clone()));
        let l_end = self.fresh();
        for (tag, fields) in tag_fields.iter().enumerate() {
            let l_next = self.fresh();
            self.il(2, format!("\tcmp\tt,{}", tag));
            self.jump(Jump::Jcc("ne".into(), l_next.clone()));
            let ctor = &a.ctors[tag];
            for (i, fp) in fields.iter().enumerate() {
                let Some(fl) = ctor.fields.get(i) else {
                    // Defensive: plan/layout mismatch — treat as unequal.
                    self.jump(Jump::J(l_false.clone()));
                    continue;
                };
                // Per-field scratch restore (see emit_tuple_eq).
                let d_field = self.scratch_depth();
                let av = self.read_field_vref(pa, fl.offset, &fl.ty)?;
                let bv = self.read_field_vref(pb, fl.offset, &fl.ty)?;
                self.emit_plan_compare(fp, &fl.ty, &av, &bv)?;
                self.il(2, "\tcmp\tt,$00");
                self.jump(Jump::Jcc("eq".into(), l_false.clone()));
                self.restore_scratch(d_field);
            }
            self.il(2, "\tld\tt,$01");
            self.jump(Jump::J(l_end.clone()));
            self.label(l_next);
        }
        // Defensive fallthrough (tags are exhaustive): unequal.
        self.il(2, "\tld\tt,$00");
        self.jump(Jump::J(l_end.clone()));
        self.label(l_false);
        self.il(2, "\tld\tt,$00");
        self.label(l_end);
        self.end_routine();
        Ok(())
    }

    fn load_tag(&mut self, cell: u16) -> Result<(), EmitError> {
        self.il(2, format!("\tpick\tde,{}", cell));
        self.il(1, "\tld\tft,de");
        self.il(2, "\tadd\tft,4");
        self.il(1, "\tld\tt,(ft)");
        Ok(())
    }
}

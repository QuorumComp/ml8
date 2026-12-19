//! Frame model, value references, register-class converters, and the
//! call/tail machinery of the emitter (brief §3.6 — see the `emit` module
//! docs for the pinned ABI).

use std::collections::HashMap;

use crate::core::{CoreCapture, CoreType, LocalId};
use crate::span::Span;

use super::buf::Jump;
use super::layout::ValueClass;
use super::EmitError;
use super::Emitter;

/// Where a just-evaluated expression's value lives right now. The class of
/// the value's type decides which variants are legal; consumers convert with
/// the `to_*` helpers (which park into scratch slots when a value must
/// survive across calls).
#[derive(Clone, Debug)]
pub enum VRef {
    /// unit — no bits.
    None,
    /// 16-bit word / pointer in the FT cache.
    FT,
    /// One byte in T (low byte of FT; F irrelevant).
    T,
    /// 8-bit or 16-bit immediate constant (byte values carry it zero-extended).
    Imm(u16),
    /// 32-bit immediate constant.
    Imm32(u32),
    /// A static/code address constant (string literal, nullary block).
    Label(String),
    /// Parked in a DE slot (word; low byte for byte-class values).
    Slot(u16),
    /// 32-bit parked pair: MSW at slot `s`, LSW at `s+1`.
    Pair32(u16),
    /// 32-bit transient ladder: FT = MSW, FT-stack[1] = LSW (right after a
    /// 32-bit call returns; the caller parks both words and pops the cell).
    Ladder,
}

impl VRef {
    pub fn name(&self) -> &'static str {
        match self {
            VRef::None => "unit",
            VRef::FT => "FT",
            VRef::T => "T",
            VRef::Imm(_) => "immediate",
            VRef::Imm32(_) => "immediate32",
            VRef::Label(_) => "label",
            VRef::Slot(_) => "slot",
            VRef::Pair32(_) => "pair",
            VRef::Ladder => "ladder",
        }
    }
}

/// One argument of an internal call: a value plus its slot-cell count
/// (32-bit = two cells, MSW at the lower slot index).
#[derive(Clone, Debug)]
pub struct Arg {
    pub v: VRef,
    pub cells: u16,
}

/// Per-function emission context.
pub struct FnCtx {
    /// Emitted label.
    pub label: String,
    /// Diagnostic span.
    pub span: Span,
    /// Binder local → first slot (1-based). Params are NOT here (their slots
    /// are `local_cells + 1 + off`).
    pub slots: HashMap<LocalId, u16>,
    /// Param local → cell offset within the param area (in cells).
    pub param_off: HashMap<LocalId, u16>,
    /// Every recorded local's type (params + binders) — tuple projections
    /// resolve the value's layout through it.
    pub local_tys: HashMap<LocalId, CoreType>,
    /// Binder cells (B).
    pub binders: u16,
    /// Param cells (A).
    pub params: u16,
    /// Tail-call padding cells (K9): `max(0, abi.max_out_args − params)` —
    /// part of `local_cells`, reserved above the scratch pool so every tail
    /// site's STOW area (the top `A'` cells of the frame) fits with positive
    /// `PICK/STOW` indices even when the tail list is wider than the param
    /// area. Hand-emitted routines and the initialiser frame reserve none.
    pub tail_pad: u16,
    /// HL save requirement (the emitter-computed `saves_hl'`).
    pub saves_hl: bool,
    /// Total local cells (B + scratch high-water + tail padding) — final in
    /// pass 2.
    pub local_cells: u16,
    /// Scratch stack: allocated (base slot, cell count) pairs, LIFO.
    pub scratch: Vec<(u16, u16)>,
    /// Scratch cells currently allocated.
    pub scratch_used: u16,
    /// High-water of scratch cells (measured in pass 1).
    pub scratch_max: u16,
    /// Measure pass (provisional param-area indices).
    pub measure: bool,
    /// Wrapper capture layout (ClosureField resolution inside stage wrappers).
    pub captures: Vec<CoreCapture>,
}

impl FnCtx {
    /// Slot of param cell `off` (0-based offset within the param area).
    pub fn param_slot(&self, off: u16) -> u16 {
        self.local_cells + 1 + off
    }
}

/// Where a tail call goes.
pub enum TailTarget {
    /// Direct: a known label.
    Label(String),
    /// Indirect: the record pointer is the tail area's arg 0; after the SP
    /// adjust the code word is re-derived from slot 1 (the LCR SP write
    /// clobbers DE, so the code word can no longer ride it — K13). The
    /// payload is the record's scratch slot (documentation only — the code
    /// word is re-derived from slot 1 after the adjust, so the payload is
    /// never read).
    #[allow(dead_code)]
    Record(u16),
}

/// Choose the overlap-safe copy order for a tail STOW sequence (K9).
///
/// Every step is `pick de,#src` / `stow de,#dst` with `dst = d0 + off + c`
/// and `src = s + c` (the temp slot plus the cell within the argument). A
/// step is safe only when its destination does not hold a source cell whose
/// value has not been picked yet. The temp slots ascend with the argument
/// index, but tracked escape slots can gap them, so neither a fixed ascending
/// nor descending direction is provably safe in general: simulate both
/// argument orders × both cell orders and return the first collision-free
/// one (`None` = unresolvable — the caller turns that into an internal
/// diagnostic; a wrapped or corrupting sequence is never emitted).
fn tail_copy_order(temps: &[(u16, u16)], d0: u16) -> Option<(bool, bool)> {
    let n = temps.len();
    if n == 0 {
        return Some((false, false));
    }
    let mut offs: Vec<u16> = Vec::with_capacity(n);
    let mut acc = 0u16;
    for &(_, cells) in temps {
        offs.push(acc);
        acc += cells;
    }
    for &args_desc in &[false, true] {
        for &cells_desc in &[false, true] {
            let mut pending: Vec<u16> = temps
                .iter()
                .flat_map(|&(s, cells)| s..s + cells)
                .collect();
            let mut ok = true;
            let arg_order: Vec<usize> = if args_desc {
                (0..n).rev().collect()
            } else {
                (0..n).collect()
            };
            'outer: for &i in &arg_order {
                let (s, cells) = temps[i];
                let cell_order: Vec<u16> = if cells_desc {
                    (0..cells).rev().collect()
                } else {
                    (0..cells).collect()
                };
                for c in cell_order {
                    let src = s + c;
                    let dst = d0 + offs[i] + c;
                    // The step reads `src` then writes `dst`: unsafe when
                    // `dst` still holds another step's unread source (a
                    // self-copy, dst == src, just rewrites the same value).
                    if dst != src && pending.contains(&dst) {
                        ok = false;
                        break 'outer;
                    }
                    pending.retain(|&v| v != src);
                }
            }
            if ok {
                return Some((args_desc, cells_desc));
            }
        }
    }
    None
}

impl<'p> Emitter<'p> {
    // -- scratch allocation ---------------------------------------------------

    /// Allocate `n` scratch cells; returns the first slot (1-based). Enforces
    /// the 0..127 `PICK/STOW DE,#k` budget statically (the *frame too large*
    /// diagnostic — never a wrapped index), accounting for the reserved tail
    /// padding and the param area above the scratch pool. In hand-emitted
    /// routines the local area is reserved up front (`local_cells`); the
    /// guard below keeps scratch inside it (params live above).
    pub(crate) fn alloc_scratch(&mut self, n: u16) -> Result<u16, EmitError> {
        let ctx = self
            .ctx
            .as_mut()
            .ok_or_else(|| EmitError::internal("scratch allocation outside a function"))?;
        let base = ctx.binders + ctx.scratch_used + 1;
        let need = base + n - 1;
        if need + ctx.tail_pad + ctx.params > 127 {
            let (name, span) = (ctx.label.clone(), ctx.span);
            return Err(EmitError::frame_too_large(span, &name, need + ctx.tail_pad + ctx.params));
        }
        if !ctx.measure && need > ctx.local_cells {
            return Err(EmitError::internal(format!(
                "internal: routine `{}` scratch overran its reserved local area",
                ctx.label
            )));
        }
        ctx.scratch.push((base, n));
        ctx.scratch_used += n;
        if ctx.scratch_used > ctx.scratch_max {
            ctx.scratch_max = n.max(ctx.scratch_used);
        }
        Ok(base)
    }

    /// Free the top scratch allocation (LIFO bookkeeping).
    pub(crate) fn pop_scratch(&mut self) {
        if let Some(ctx) = self.ctx.as_mut() {
            if let Some((_, n)) = ctx.scratch.pop() {
                ctx.scratch_used -= n;
            }
        }
    }

    // -- converters ------------------------------------------------------------

    /// Store the FT cache into DE-ring frame slot `k`. The frame ring is DE
    /// (the prologue's `push de` cells; every `pick de,k` reader), and the
    /// exg sandwich makes this a pure store: both register caches and the
    /// flags survive untouched (neither EXG nor STOW touches flags).
    pub(crate) fn store_ft_slot(&mut self, k: u16) {
        self.il(1, "\texg\tft,de");
        self.il(2, format!("\tstow\tde,{}", k));
        self.il(1, "\texg\tft,de");
    }

    /// Load the 16-bit word at `Data[FT]` into FT through the documented
    /// general-pair borrow (REFERENCE.md, "16-bit Memory Loads/Stores through
    /// FT"): `EXG FT,BC` lends the pointer to BC, the two native stepped byte
    /// accesses carry the word through the hub bytes (T = low, F = high), and
    /// FT ends holding the word with BC left at pointer+2.
    ///
    /// This replaces the broken `ld t,(ft)` / `ld f,(ft)` idiom (M4 review
    /// K5): the first byte load writes T — the LOW half of the very pointer
    /// being read — so the second load reads through a corrupted address.
    ///
    /// Clobber contract at every call site: the FT pointer is CONSUMED; BC
    /// must be dead (the emitter invariant: live values live in DE frame
    /// slots, BC/DE/FT hold nothing across an emission sequence); condition
    /// codes are REPLACED (the stepped high-byte load writes F) — re-test
    /// after the load. When the pointer must survive, re-derive it (the
    /// slot still holds the block address) instead of borrowing through it.
    pub(crate) fn load_word_ft(&mut self) {
        self.il(1, "\texg\tft,bc");
        self.il(1, "\tld\tt,(bc+)");
        self.il(1, "\tld\tf,(bc+)");
    }

    /// Park a value into slot `dst` (Double values take `dst`/`dst+1`).
    // Deliberate `to_*` name: the emitter's destination vocabulary (a value
    // is parked INTO a slot); emission mutates state, so `&mut self` is
    // required and the conversion-style `self` convention does not apply.
    #[allow(clippy::wrong_self_convention)]
    pub(crate) fn to_slot(&mut self, v: &VRef, dst: u16) -> Result<(), EmitError> {
        match v {
            VRef::None => Ok(()),
            VRef::FT | VRef::T => {
                // The frame ring is DE: the FT cache goes through the exg
                // sandwich (a pure store — neither cache nor flags move).
                self.store_ft_slot(dst);
                Ok(())
            }
            VRef::Imm(x) => {
                self.il(4, format!("\tld\tde,{}", fmt16(*x)));
                self.il(2, format!("\tstow\tde,{}", dst));
                Ok(())
            }
            VRef::Imm32(x) => {
                let lo = (*x & 0xFFFF) as u16;
                let hi = (*x >> 16) as u16;
                self.il(4, format!("\tld\tde,{}", fmt16(lo)));
                self.il(2, format!("\tstow\tde,{}", dst + 1));
                self.il(4, format!("\tld\tde,{}", fmt16(hi)));
                self.il(2, format!("\tstow\tde,{}", dst));
                Ok(())
            }
            VRef::Label(l) => {
                self.il(4, format!("\tld\tft,{l}"));
                self.store_ft_slot(dst);
                Ok(())
            }
            VRef::Slot(s) => {
                if *s == dst {
                    return Ok(());
                }
                self.il(2, format!("\tpick\tde,{}", s));
                self.il(2, format!("\tstow\tde,{}", dst));
                Ok(())
            }
            VRef::Pair32(s) => {
                if *s == dst {
                    return Ok(());
                }
                self.il(2, format!("\tpick\tde,{}", s));
                self.il(2, format!("\tstow\tde,{}", dst));
                self.il(2, format!("\tpick\tde,{}", s + 1));
                self.il(2, format!("\tstow\tde,{}", dst + 1));
                Ok(())
            }
            VRef::Ladder => {
                // Return-ladder ABI: FT = MSW, the LSW sits at Stack_FT[SP+1].
                // Park both words into DE-ring slots (MSW at `dst`, LSW at
                // `dst+1`) and restore SP_ft with the pop.
                self.il(1, "\texg\tft,de");
                self.il(2, format!("\tstow\tde,{}", dst));
                self.il(1, "\tpop\tft"); // LSW → FT, SP_ft restored
                self.il(1, "\texg\tft,de");
                self.il(2, format!("\tstow\tde,{}", dst + 1));
                Ok(())
            }
        }
    }

    /// Ensure a word-class value is in the FT cache.
    // Deliberate `to_*` name (emitter destination vocabulary); `&mut self`
    // required — see `to_slot`.
    #[allow(clippy::wrong_self_convention)]
    pub(crate) fn to_ft(&mut self, v: &VRef) -> Result<(), EmitError> {
        match v {
            VRef::FT | VRef::Ladder => Ok(()),
            VRef::Slot(s) => {
                self.il(2, format!("\tpick\tde,{}", s));
                self.il(1, "\tld\tft,de");
                Ok(())
            }
            VRef::Imm(x) => {
                self.il(4, format!("\tld\tft,{}", fmt16(*x)));
                Ok(())
            }
            VRef::Label(l) => {
                self.il(4, format!("\tld\tft,{l}"));
                Ok(())
            }
            other => Err(EmitError::internal(format!(
                "internal: to_ft on a {} value",
                other.name()
            ))),
        }
    }

    /// Ensure a byte-class value is in T.
    // Deliberate `to_*` name (emitter destination vocabulary); `&mut self`
    // required — see `to_slot`.
    #[allow(clippy::wrong_self_convention)]
    pub(crate) fn to_t(&mut self, v: &VRef) -> Result<(), EmitError> {
        match v {
            VRef::FT | VRef::T => Ok(()),
            VRef::Slot(s) => {
                self.il(2, format!("\tpick\tde,{}", s));
                self.il(1, "\tld\tt,e");
                Ok(())
            }
            VRef::Imm(x) => {
                self.il(2, format!("\tld\tt,{}", fmt16(*x & 0xFF)));
                Ok(())
            }
            other => Err(EmitError::internal(format!(
                "internal: to_t on a {} value",
                other.name()
            ))),
        }
    }

    // -- call machinery ----------------------------------------------------------

    /// A non-tail internal call: park args into scratch slots, push their
    /// cells in reverse slot order (each push picks the source at
    /// `slot + pushed_so_far` — the active outgoing area shifts frame reads),
    /// `JAL label`, then hand back the result per its class. The callee pops
    /// its frame and the argument cells (brief §3.6), restoring this SP.
    pub(crate) fn call_internal(
        &mut self,
        label: &str,
        args: &[Arg],
        ret: ValueClass,
    ) -> Result<VRef, EmitError> {
        let mut temps: Vec<(u16, u16)> = vec![];
        for a in args {
            let s = self.alloc_scratch(a.cells)?;
            self.to_slot(&a.v, s)?;
            temps.push((s, a.cells));
        }
        self.push_temp_cells(&temps);
        self.il(5, format!("\tjal\t{label}"));
        let v = match ret {
            ValueClass::Unit => VRef::None,
            ValueClass::Byte => VRef::T,
            ValueClass::Word => VRef::FT,
            ValueClass::Double => VRef::Ladder,
        };
        for _ in 0..temps.len() {
            self.pop_scratch();
        }
        Ok(v)
    }

    /// Push parked temp cells in reverse slot order with shift accounting.
    pub(crate) fn push_temp_cells(&mut self, temps: &[(u16, u16)]) {
        let mut shift = 0u16;
        for &(s, cells) in temps.iter().rev() {
            for c in (0..cells).rev() {
                let src = s + c;
                self.il(2, format!("\tpick\tde,{}", src + shift));
                self.il(1, "\tpush\tde");
                shift += 1;
            }
        }
    }

    /// Tail-call sequence (brief §3.6; M4 review K9/K13): arguments are
    /// already evaluated into scratch slots (`temps`, in callee slot order —
    /// for an indirect tail `temps[0]` is the env/record cell) and the IR's
    /// release chain is already emitted.
    ///
    /// Geometry (pinned): the tail argument area is the TOP `A'` cells of
    /// this function's frame — anchored at the param-area top, because the
    /// tail callee's epilogue pops its frame + argument cells and must leave
    /// SP where this function's caller left it (`adjSP = E + A − A'`). The
    /// cells are STOWed in place (indices `d0..d0+A'−1` with
    /// `d0 = local_cells + params − A' + 1`), `pop hl` restores the link
    /// when saved, an LCR advance of `local_cells + params − A'` moves SP to
    /// `adjSP` (zero ring drift per iteration), then `J target` / `J (reg)`
    /// — HL untouched, no dynamic copying.
    ///
    /// The LCR SP write CLOBBERS DE (the write reloads the pair from the new
    /// top), so the indirect code word is re-derived AFTER the adjust — from
    /// slot 1, where arg 0 (the closure record) landed. The copy order is
    /// chosen by [`tail_copy_order`]: the destination area can overlap the
    /// temp slots when `A' > params`, and a source must always be read
    /// before a destination write can reach it.
    pub(crate) fn emit_tail(
        &mut self,
        temps: &[(u16, u16)],
        target: TailTarget,
    ) -> Result<(), EmitError> {
        let (local_cells, params, saves_hl, label, span, measure) = {
            let ctx = self
                .ctx
                .as_ref()
                .ok_or_else(|| EmitError::internal("tail emission outside a function"))?;
            (
                ctx.local_cells,
                ctx.params,
                ctx.saves_hl,
                ctx.label.clone(),
                ctx.span,
                ctx.measure,
            )
        };
        // The measure pass discards its output and only tracks the scratch
        // high-water — its provisional frame numbers carry no tail geometry,
        // so the sequence (and its checks) belong to the real pass alone.
        if measure {
            return Ok(());
        }
        let a_prime: u16 = temps.iter().map(|&(_, c)| c).sum();
        if !temps.is_empty() && local_cells + params < a_prime {
            // Never a wrapped index: a tail list wider than the whole frame
            // (locals + params + the reserved tail padding) is a diagnostic.
            return Err(EmitError::new(
                span,
                format!(
                    "function `{label}` tail call passes {a_prime} argument cells but the \
                     frame reserves only {} (locals + params + tail padding); the PICK/STOW \
                     DE,#k budget is 0..127 — reduce the argument list or split the function",
                    local_cells + params
                ),
            ));
        }
        let d0 = local_cells + params - a_prime + 1;
        // Overlap-safe copy order (simulated — sources ascend with the
        // argument index but tracked escape slots can gap them, so neither
        // direction is provably safe by itself).
        let (args_desc, cells_desc) = tail_copy_order(temps, d0).ok_or_else(|| {
            EmitError::internal(format!(
                "internal: function `{label}` tail argument copy has an unresolvable \
                 source/destination overlap (frame {local_cells}+{params}, tail area \
                 starts at slot {d0}, sources {temps:?})"
            ))
        })?;
        let mut off = 0u16;
        let arg_order: Vec<usize> = if args_desc {
            (0..temps.len()).rev().collect()
        } else {
            (0..temps.len()).collect()
        };
        for &i in &arg_order {
            let (s, cells) = temps[i];
            let cell_order: Vec<u16> = if cells_desc {
                (0..cells).rev().collect()
            } else {
                (0..cells).collect()
            };
            for c in cell_order {
                self.il(2, format!("\tpick\tde,{}", s + c));
                self.il(2, format!("\tstow\tde,{}", d0 + off + c));
            }
            off += cells;
        }
        if saves_hl {
            self.il(1, "\tpop\thl");
        }
        // LCR advance to adjSP = E + A − A' (>= 0 by the capacity check; 0
        // needs no adjustment at all). The write clobbers DE/FT/T.
        let adj = local_cells + params - a_prime;
        if adj > 0 {
            self.il(2, "\tld\tc,2");
            self.il(1, "\tlcr\tt,(c)");
            self.il(2, format!("\tadd\tt,{}", adj));
            self.il(1, "\tlcr\t(c),t");
        }
        match target {
            TailTarget::Label(l) => {
                self.jump(Jump::J(l));
            }
            TailTarget::Record(_) => {
                // Re-derive the code word AFTER the SP adjust (K13): arg 0
                // (the closure record — the hidden env cell) landed at
                // adjSP+1 = slot 1; the record's `code : u16` sits at
                // payload+0 = record+4. K5 load through the BC borrow.
                self.il(2, "\tpick\tde,1");
                self.il(1, "\tld\tft,de");
                self.il(2, "\tadd\tft,4");
                self.load_word_ft();
                self.il(1, "\tj\t(ft)");
            }
        }
        Ok(())
    }

    // -- prologue / epilogue ------------------------------------------------------

    /// Prologue: `push hl` when the function saves HL, then the local cells
    /// (`push de` × L — garbage content is fine: every cell is STOWed before
    /// any read; register-stack RAM is not initialised). Push order fills
    /// slot L first down to slot 1, so binder cell slot 1 is the last push.
    pub(crate) fn emit_prologue(&mut self) {
        let (saves_hl, local_cells, binders) = {
            let ctx = self.ctx.as_ref().expect("prologue outside a function");
            (ctx.saves_hl, ctx.local_cells, ctx.binders)
        };
        if saves_hl {
            self.il(1, "\tpush\thl");
        }
        for _ in binders..local_cells {
            self.il(1, "\tpush\tde");
        }
        for _ in 0..binders {
            self.il(1, "\tpush\tde");
        }
    }

    /// Epilogue: place the result per its class (Byte → T, Word → FT,
    /// Double → the `FT:FT'` ladder), pop the frame + argument cells (POP-de
    /// for small frames; an LCR bulk advance with the FT parked across it for
    /// large ones — the LCR read/write clobbers T), restore HL when saved,
    /// and return through `J (HL)`. A `VRef::None` result with a non-unit
    /// class means the body ended in a jump (tail call): the epilogue is dead
    /// code and skips result placement defensively.
    pub(crate) fn emit_epilogue(&mut self, ret_class: ValueClass, result: &VRef) -> Result<(), EmitError> {
        let (local_cells, params, saves_hl) = {
            let ctx = self.ctx.as_ref().expect("epilogue outside a function");
            (ctx.local_cells, ctx.params, ctx.saves_hl)
        };
        let k = local_cells + params;
        let dead = matches!(result, VRef::None) && !matches!(ret_class, ValueClass::Unit);
        if !dead {
            match ret_class {
                ValueClass::Unit => {}
                ValueClass::Byte => self.to_t(result)?,
                ValueClass::Word => self.to_ft(result)?,
                ValueClass::Double => match result {
                    VRef::Ladder => {} // pass-through: already FT:FT'
                    // A Double-class Slot IS the parked pair (MSW at `s`,
                    // LSW at `s+1` — the frame invariant for 32-bit values),
                    // so it takes the same ladder-building path as Pair32.
                    // (M2 witness: a function returning i32 through an
                    // if/let result slot — emit_epilogue used to reject it.)
                    VRef::Pair32(s) | VRef::Slot(s) => {
                        // LSW into FT, commit it, then MSW into FT.
                        self.il(2, format!("\tpick\tde,{}", s + 1));
                        self.il(1, "\tld\tft,de");
                        self.il(1, "\tpush\tft");
                        self.il(2, format!("\tpick\tde,{}", s));
                        self.il(1, "\tld\tft,de");
                    }
                    VRef::Imm32(x) => {
                        let lo = (*x & 0xFFFF) as u16;
                        let hi = (*x >> 16) as u16;
                        self.il(4, format!("\tld\tft,{}", fmt16(lo)));
                        self.il(1, "\tpush\tft");
                        self.il(4, format!("\tld\tft,{}", fmt16(hi)));
                    }
                    other => {
                        return Err(EmitError::internal(format!(
                            "internal: 32-bit result from a {} value",
                            other.name()
                        )))
                    }
                },
            }
        }
        if k <= 4 {
            for _ in 0..k {
                self.il(1, "\tpop\tde");
            }
        } else {
            self.il(1, "\tpush\tft"); // park FT across the LCR (T clobber)
            self.il(2, "\tld\tc,2");
            self.il(1, "\tlcr\tt,(c)");
            self.il(2, format!("\tadd\tt,{}", k));
            self.il(1, "\tlcr\t(c),t");
            self.il(1, "\tpop\tft");
        }
        if saves_hl {
            self.il(1, "\tpop\thl");
        }
        self.il(1, "\tj\t(hl)");
        Ok(())
    }
}

pub(crate) fn fmt16(x: u16) -> String {
    format!("${:04X}", x)
}

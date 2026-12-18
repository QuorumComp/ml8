//! Primitive operator lowering (M4 task 10): every arithmetic/bitwise/shift
//! operator at every width and signedness, comparisons, conversions and
//! negation (brief §3.1 semantics).
//!
//! Semantics pinned by the brief and tested per width/sign/boundary:
//! - add/sub/mul wrap mod 2^width (32-bit composed from both words);
//! - `/` and `mod` check the divisor == 0 BEFORE any divide work → the
//!   division-by-zero trap (IO_MATH division by zero never completes);
//!   truncation toward zero; signed `mod` takes the dividend's sign;
//!   `min / -1` wraps to `min` and `mod` yields 0;
//! - shifts: sub-word values extend per signedness (LSR always zero-extends
//!   the bit pattern), 32-bit shifts assemble from both words through the
//!   runtime helpers; counts assumed in range (UB — no check emitted);
//! - `land lor lxor` at every width; `not` negates the bool 0/1 byte
//!   (XOR $01 — NOT $FF would break the 0/1 invariant);
//! - comparisons produce bool 0/1; string ordering is unsigned-byte
//!   lexicographic through the `ml8_ordstr` helper (−1/0/1).
//!
//! Operand staging: both operands are staged into stable forms first (slot
//! references are scratch-tracked; register-resident values park into a
//! fresh slot) so the lhs survives the rhs evaluation — strict
//! left-to-right. Combos go through the FT/BC hub (lhs→FT, rhs→BC or
//! immediate). 32-bit results park as slot pairs (MSW at the lower index);
//! call-result ladders are consumed the same way. A Double result slot is
//! allocated BEFORE the operand temps (top-of-stack discipline: the temps
//! free LIFO around it, so the escaped result slot stays tracked).

use crate::core::{CoreBinOp, CoreExpr, CoreOrdOp, CoreOrdered, CoreScalar, CoreType, IntTy};
use crate::span::Span;

use super::frame::{fmt16, VRef};
use super::buf::Jump;
use super::EmitError;
use super::Emitter;

/// A staged operand: a slot (word; pair base for 32-bit), a constant or a
/// static label. The DE-cell count of a staged value is type-driven —
/// [`Emitter::stage_operand`] returns it alongside the form (K10b: this enum
/// cannot tell a parked 32-bit pair from a single word).
#[derive(Clone, Debug)]
pub(crate) enum Operand {
    Slot(u16),
    Imm(u16),
    Imm32(u32),
    Label(String),
}

impl Operand {
    pub(crate) fn to_vref(&self) -> VRef {
        match self {
            Operand::Slot(s) => VRef::Slot(*s),
            Operand::Imm(x) => VRef::Imm(*x),
            Operand::Imm32(x) => VRef::Imm32(*x),
            Operand::Label(l) => VRef::Label(l.clone()),
        }
    }
}

impl<'p> Emitter<'p> {
    // -- staging ------------------------------------------------------------------

    /// Evaluate an operand expression and return a form that SURVIVES the
    /// sibling operand's evaluation, plus its DE-cell count (32-bit values —
    /// class `Double` — take two cells: MSW at the lower slot). K10b: the
    /// count comes from the operand's TYPE, never from the staged form —
    /// `Operand::cells()` cannot know a parked slot pair from a single word.
    pub(crate) fn stage_operand(&mut self, e: &CoreExpr) -> Result<(Operand, u16), EmitError> {
        let cells = if matches!(self.class_of(e.ty()), super::layout::ValueClass::Double) {
            2
        } else {
            1
        };
        let v = self.expr(e)?;
        let op = match v {
            VRef::Slot(s) => Operand::Slot(s),
            VRef::Imm(x) => Operand::Imm(x),
            VRef::Imm32(x) => Operand::Imm32(x),
            VRef::Label(l) => Operand::Label(l),
            VRef::FT | VRef::T => {
                let s = self.alloc_scratch(1)?;
                self.to_slot(&v, s)?;
                Operand::Slot(s)
            }
            VRef::Pair32(s) => Operand::Slot(s),
            VRef::Ladder => {
                let s = self.alloc_scratch(2)?;
                self.to_slot(&v, s)?;
                Operand::Slot(s)
            }
            VRef::None => {
                return Err(EmitError::internal(
                    "internal: unit-typed operand in a value operation",
                ))
            }
        };
        Ok((op, cells))
    }

    /// A 32-bit operand as a pair-base slot (constants park into a pair).
    fn pair_operand(&mut self, op: &Operand) -> Result<u16, EmitError> {
        match op {
            Operand::Slot(s) => Ok(*s),
            other => {
                let s = self.alloc_scratch(2)?;
                let v = other.to_vref();
                self.to_slot(&v, s)?;
                Ok(s)
            }
        }
    }

    fn load_slot_ft(&mut self, s: u16) {
        self.il(2, format!("\tpick\tde,{}", s));
        self.il(1, "\tld\tft,de");
    }

    fn load_slot_bc(&mut self, s: u16) {
        self.il(2, format!("\tpick\tde,{}", s));
        self.il(1, "\tld\tft,de");
        self.il(1, "\tld\tbc,ft");
    }

    fn load_slot_t(&mut self, s: u16) {
        self.il(2, format!("\tpick\tde,{}", s));
        self.il(1, "\tld\tt,e");
    }

    /// Load an operand's word into the FT cache.
    fn load_op_ft(&mut self, op: &Operand) -> Result<(), EmitError> {
        match op {
            Operand::Slot(s) => self.load_slot_ft(*s),
            Operand::Imm(x) => {
                self.il(4, format!("\tld\tft,{}", fmt16(*x)));
            }
            Operand::Imm32(x) => {
                self.il(4, format!("\tld\tft,{}", fmt16(*x as u16)));
            }
            Operand::Label(l) => {
                self.il(4, format!("\tld\tft,{l}"));
            }
        }
        Ok(())
    }

    /// Load an operand's word into BC.
    fn load_op_bc(&mut self, op: &Operand) -> Result<(), EmitError> {
        match op {
            Operand::Slot(s) => self.load_slot_bc(*s),
            Operand::Imm(x) => {
                self.il(4, format!("\tld\tbc,{}", fmt16(*x)));
            }
            Operand::Imm32(x) => {
                self.il(4, format!("\tld\tbc,{}", fmt16(*x as u16)));
            }
            Operand::Label(l) => {
                self.il(4, format!("\tld\tbc,{l}"));
            }
        }
        Ok(())
    }

    /// Load an operand's low byte into T.
    fn load_op_t(&mut self, op: &Operand) -> Result<(), EmitError> {
        match op {
            Operand::Slot(s) => self.load_slot_t(*s),
            Operand::Imm(x) => {
                self.il(2, format!("\tld\tt,{}", fmt16(*x & 0xFF)));
            }
            Operand::Imm32(x) => {
                self.il(2, format!("\tld\tt,{}", fmt16((*x & 0xFF) as u16)));
            }
            Operand::Label(_) => {
                return Err(EmitError::internal("internal: label operand in a byte operation"));
            }
        }
        Ok(())
    }

    /// Word two-operand staging: rhs → BC first (it rides the FT hub), then
    /// lhs → FT. Result: FT = lhs, BC = rhs.
    fn stage_word_pair(&mut self, l: &Operand, r: &Operand) -> Result<(), EmitError> {
        self.load_op_bc(r)?;
        self.load_op_ft(l)?;
        Ok(())
    }

    // -- binary operators ---------------------------------------------------------------

    pub(crate) fn emit_bin(
        &mut self,
        op: CoreBinOp,
        ty: &CoreType,
        lhs: &CoreExpr,
        rhs: &CoreExpr,
        span: Span,
    ) -> Result<VRef, EmitError> {
        let int_ty = ty
            .as_int()
            .ok_or_else(|| EmitError::new(span, "internal: arithmetic on a non-integer type"))?;
        // A Double result slot is allocated FIRST (below every operand temp):
        // the temps then free LIFO around it and the escaped result slot
        // stays tracked.
        let dst = if matches!(self.class_of(ty), super::layout::ValueClass::Double) {
            Some(self.alloc_scratch(2)?)
        } else {
            None
        };
        let d_after_dst = self.scratch_depth();
        // Strict left-to-right: stage lhs, then rhs (the lhs survives — its
        // slot is scratch-tracked). The cell counts are type-driven; the
        // operator paths below re-derive pairing from `ty` (pair_operand).
        let (l, _lc) = self.stage_operand(lhs)?;
        let (r, _rc) = self.stage_operand(rhs)?;
        let res = match op {
            CoreBinOp::Add | CoreBinOp::Sub => self.emit_addsub(op, int_ty, &l, &r, dst)?,
            CoreBinOp::Mul => self.emit_mul(int_ty, &l, &r, dst)?,
            CoreBinOp::Div | CoreBinOp::Mod => {
                self.emit_divmod(op, int_ty, &l, &r, dst, span)?
            }
            CoreBinOp::Land | CoreBinOp::Lor | CoreBinOp::Lxor => {
                self.emit_bitwise(op, int_ty, &l, &r, dst)?
            }
            CoreBinOp::Lsl | CoreBinOp::Lsr | CoreBinOp::Asr => {
                self.emit_shift(op, int_ty, &l, &r, dst)?
            }
        };
        self.restore_scratch(d_after_dst);
        Ok(res)
    }

    /// add/sub at every width — wrap semantics fall out of the native add/sub.
    fn emit_addsub(
        &mut self,
        op: CoreBinOp,
        ty: IntTy,
        l: &Operand,
        r: &Operand,
        dst: Option<u16>,
    ) -> Result<VRef, EmitError> {
        let mnem = if matches!(op, CoreBinOp::Add) { "add" } else { "sub" };
        match ty {
            IntTy::I8 | IntTy::U8 => {
                if let Operand::Imm(x) = r {
                    self.load_op_t(l)?;
                    self.il(2, format!("\t{mnem}\tt,{}", x & 0xFF));
                } else {
                    // rhs → C first (T is the byte hub), then lhs → T.
                    self.load_op_t(r)?;
                    self.il(1, "\tld\tc,t");
                    self.load_op_t(l)?;
                    self.il(2, format!("\t{mnem}\tt,c"));
                }
                Ok(VRef::T)
            }
            IntTy::I16 | IntTy::U16 => {
                if let Operand::Imm(x) = r {
                    self.load_op_ft(l)?;
                    let x = *x;
                    let signed = (x as i16) as i32;
                    if signed >= -128 && signed <= 127 {
                        self.il(2, format!("\t{mnem}\tft,{}", signed as i8));
                    } else {
                        self.il(4, format!("\t{mnem}\tft,{}", fmt16(x)));
                    }
                } else {
                    self.stage_word_pair(l, r)?;
                    self.il(2, format!("\t{mnem}\tft,bc"));
                }
                Ok(VRef::FT)
            }
            IntTy::I32 | IntTy::U32 => {
                let dst = dst.expect("double dst");
                let lp = self.pair_operand(l)?;
                let rp = self.pair_operand(r)?;
                let is_add = matches!(op, CoreBinOp::Add);
                // LSW word result.
                self.load_slot_bc(rp + 1);
                self.load_slot_ft(lp + 1);
                self.il(2, format!("\t{mnem}\tft,bc"));
                self.store_ft_slot(dst + 1);
                if is_add {
                    // carry = (rl <u ll) — one unsigned comparison, no flag
                    // plumbing through the hub. ORDER MATTERS: load_slot_bc
                    // routes through the FT hub (`ld ft,de` / `ld bc,ft`),
                    // so it CLOBBERS FT — the FT operand must be loaded
                    // last. (M5 escalation: the old FT-first order compared
                    // ll against itself via the trampoline, so `geu` was
                    // always taken and the +1 carry step never emitted —
                    // every width-4 add lost its carry: 4294967295+1 did
                    // not wrap.)
                    self.load_slot_bc(lp + 1);
                    self.load_slot_ft(dst + 1);
                    self.il(1, "\tcmp\tft,bc");
                    let l_nc = self.fresh();
                    self.jump(Jump::Jcc("geu".into(), l_nc.clone()));
                    // carry path: rm = lm + rm_op + 1
                    self.load_slot_bc(rp);
                    self.load_slot_ft(lp);
                    self.il(2, "\tadd\tft,bc");
                    self.il(2, "\tadd\tft,1");
                    self.store_ft_slot(dst);
                    let l_end = self.fresh();
                    self.jump(Jump::J(l_end.clone()));
                    self.label(l_nc);
                    self.load_slot_bc(rp);
                    self.load_slot_ft(lp);
                    self.il(2, "\tadd\tft,bc");
                    self.store_ft_slot(dst);
                    self.label(l_end);
                } else {
                    // borrow = (ll <u rl_lsw_original): compare the ORIGINAL
                    // low words (the stored result is the wrapped difference).
                    // ORDER MATTERS: load_slot_bc clobbers FT (hub trampoline)
                    // — the FT operand loads last. (M5 escalation: the old
                    // FT-first order compared rl against itself, `geu` was
                    // always taken and the -1 borrow step never ran — every
                    // width-4 sub that borrowed lost it: `0 - 1` came out
                    // 65535 instead of -1, and Print.i8/-i16 of negative
                    // minima printed garbage magnitudes.)
                    self.load_slot_bc(rp + 1);
                    self.load_slot_ft(lp + 1);
                    self.il(1, "\tcmp\tft,bc");
                    let l_nb = self.fresh();
                    self.jump(Jump::Jcc("geu".into(), l_nb.clone()));
                    // borrow path: rm = lm − rm_op − 1
                    self.load_slot_bc(rp);
                    self.load_slot_ft(lp);
                    self.il(2, "\tsub\tft,bc");
                    self.il(2, "\tsub\tft,1");
                    self.store_ft_slot(dst);
                    let l_end = self.fresh();
                    self.jump(Jump::J(l_end.clone()));
                    self.label(l_nb);
                    self.load_slot_bc(rp);
                    self.load_slot_ft(lp);
                    self.il(2, "\tsub\tft,bc");
                    self.store_ft_slot(dst);
                    self.label(l_end);
                }
                Ok(VRef::Pair32(dst))
            }
        }
    }

    /// mul at every width: the 16-bit shift-add helper, composed for 32-bit
    /// through `ml8_mul32` (schoolbook over 16-bit partial products).
    fn emit_mul(
        &mut self,
        ty: IntTy,
        l: &Operand,
        r: &Operand,
        dst: Option<u16>,
    ) -> Result<VRef, EmitError> {
        match ty {
            IntTy::I8 | IntTy::U8 => {
                // Extend both bytes per signedness, multiply as 16-bit, the
                // low byte IS the wrapped product.
                let signed = matches!(ty, IntTy::I8);
                let ls = self.alloc_scratch(1)?;
                self.load_op_t(l)?;
                if signed {
                    self.il(1, "\text");
                } else {
                    self.il(2, "\tld\tf,$00");
                }
                self.store_ft_slot(ls);
                let rs = self.alloc_scratch(1)?;
                self.load_op_t(r)?;
                if signed {
                    self.il(1, "\text");
                } else {
                    self.il(2, "\tld\tf,$00");
                }
                self.store_ft_slot(rs);
                self.needs.mul16 = true;
                let args = [
                    super::frame::Arg { v: VRef::Slot(ls), cells: 1 },
                    super::frame::Arg { v: VRef::Slot(rs), cells: 1 },
                ];
                self.call_internal("ml8_mul16", &args, super::layout::ValueClass::Word)?;
                Ok(VRef::T) // the low byte of the product
            }
            IntTy::I16 | IntTy::U16 => {
                let lp = self.pair_operand_word(l)?;
                let rp = self.pair_operand_word(r)?;
                self.needs.mul16 = true;
                let args = [
                    super::frame::Arg { v: VRef::Slot(lp), cells: 1 },
                    super::frame::Arg { v: VRef::Slot(rp), cells: 1 },
                ];
                self.call_internal("ml8_mul16", &args, super::layout::ValueClass::Word)?;
                Ok(VRef::FT)
            }
            IntTy::I32 | IntTy::U32 => {
                let dst = dst.expect("double dst");
                let lp = self.pair_operand(l)?;
                let rp = self.pair_operand(r)?;
                self.needs.mul32 = true;
                let args = [
                    super::frame::Arg { v: VRef::Pair32(lp), cells: 2 },
                    super::frame::Arg { v: VRef::Pair32(rp), cells: 2 },
                ];
                self.call_internal("ml8_mul32", &args, super::layout::ValueClass::Double)?;
                self.to_slot(&VRef::Ladder, dst)?;
                Ok(VRef::Pair32(dst))
            }
        }
    }

    /// A word-class operand as a single slot (constants park).
    fn pair_operand_word(&mut self, op: &Operand) -> Result<u16, EmitError> {
        match op {
            Operand::Slot(s) => Ok(*s),
            other => {
                let s = self.alloc_scratch(1)?;
                let v = other.to_vref();
                self.to_slot(&v, s)?;
                Ok(s)
            }
        }
    }

    /// div/mod at every width: the divisor-zero check fires BEFORE any divide
    /// work (trap), then the runtime helper carries the semantics (truncate
    /// toward zero; signed mod takes the dividend's sign; min/-1 wraps).
    fn emit_divmod(
        &mut self,
        op: CoreBinOp,
        ty: IntTy,
        l: &Operand,
        r: &Operand,
        dst: Option<u16>,
        _span: Span,
    ) -> Result<VRef, EmitError> {
        self.needs.trap_div = true;
        let is_div = matches!(op, CoreBinOp::Div);
        match ty {
            IntTy::I8 | IntTy::U8 => {
                let signed = matches!(ty, IntTy::I8);
                // Divisor-zero check on the byte itself. K3: CONDITIONAL —
                // `j/eq` traps only the zero divisor (the old unconditional
                // jump trapped every 8-bit division).
                self.load_op_t(r)?;
                self.il(2, "\tcmp\tt,$00");
                self.jump(Jump::Jcc("eq".into(), "ml8_trap_div".into()));
                // Extend both operands, divide as 16-bit, low byte = result.
                let ls = self.alloc_scratch(1)?;
                self.load_op_t(l)?;
                if signed {
                    self.il(1, "\text");
                } else {
                    self.il(2, "\tld\tf,$00");
                }
                self.store_ft_slot(ls);
                let rs = self.alloc_scratch(1)?;
                self.load_op_t(r)?;
                if signed {
                    self.il(1, "\text");
                } else {
                    self.il(2, "\tld\tf,$00");
                }
                self.store_ft_slot(rs);
                let helper = if signed {
                    if is_div { "ml8_sdiv16" } else { "ml8_smod16" }
                } else if is_div {
                    "ml8_udiv16"
                } else {
                    "ml8_umod16"
                };
                self.needs.div16 = true;
                let args = [
                    super::frame::Arg { v: VRef::Slot(ls), cells: 1 },
                    super::frame::Arg { v: VRef::Slot(rs), cells: 1 },
                ];
                self.call_internal(helper, &args, super::layout::ValueClass::Word)?;
                Ok(VRef::T)
            }
            IntTy::I16 | IntTy::U16 => {
                let signed = matches!(ty, IntTy::I16);
                // Divisor-zero check. K3: CONDITIONAL — `j/eq` traps only
                // the zero divisor (TST sets Z on a zero word).
                self.load_op_ft(r)?;
                self.il(1, "\ttst\tft");
                self.jump(Jump::Jcc("eq".into(), "ml8_trap_div".into()));
                let ls = self.pair_operand_word(l)?;
                let rs = self.pair_operand_word(r)?;
                let helper = if signed {
                    if is_div { "ml8_sdiv16" } else { "ml8_smod16" }
                } else if is_div {
                    "ml8_udiv16"
                } else {
                    "ml8_umod16"
                };
                self.needs.div16 = true;
                let args = [
                    super::frame::Arg { v: VRef::Slot(ls), cells: 1 },
                    super::frame::Arg { v: VRef::Slot(rs), cells: 1 },
                ];
                self.call_internal(helper, &args, super::layout::ValueClass::Word)?;
                Ok(VRef::FT)
            }
            IntTy::I32 | IntTy::U32 => {
                let dst = dst.expect("double dst");
                let signed = matches!(ty, IntTy::I32);
                let lp = self.pair_operand(l)?;
                let rp = self.pair_operand(r)?;
                // Divisor-zero check: both words zero.
                self.load_slot_ft(rp);
                self.il(1, "\ttst\tft");
                let l_nz = self.fresh();
                self.jump(Jump::Jcc("ne".into(), l_nz.clone()));
                self.load_slot_ft(rp + 1);
                self.il(1, "\ttst\tft");
                self.jump(Jump::Jcc("ne".into(), l_nz.clone()));
                self.jump(Jump::J("ml8_trap_div".into()));
                self.label(l_nz);
                let helper = if signed {
                    if is_div { "ml8_sdiv32" } else { "ml8_smod32" }
                } else if is_div {
                    "ml8_udiv32"
                } else {
                    "ml8_umod32"
                };
                self.needs.div32 = true;
                let args = [
                    super::frame::Arg { v: VRef::Pair32(lp), cells: 2 },
                    super::frame::Arg { v: VRef::Pair32(rp), cells: 2 },
                ];
                self.call_internal(helper, &args, super::layout::ValueClass::Double)?;
                self.to_slot(&VRef::Ladder, dst)?;
                Ok(VRef::Pair32(dst))
            }
        }
    }

    /// land/lor/lxor at every width (word form: the byte-wise EXG idiom).
    fn emit_bitwise(
        &mut self,
        op: CoreBinOp,
        ty: IntTy,
        l: &Operand,
        r: &Operand,
        dst: Option<u16>,
    ) -> Result<VRef, EmitError> {
        let mnem = match op {
            CoreBinOp::Land => "and",
            CoreBinOp::Lor => "or",
            CoreBinOp::Lxor => "xor",
            _ => return Err(EmitError::internal("internal: bitwise op mismatch")),
        };
        match ty {
            IntTy::I8 | IntTy::U8 => {
                if let Operand::Imm(x) = r {
                    self.load_op_t(l)?;
                    self.il(2, format!("\t{mnem}\tt,{}", x & 0xFF));
                } else {
                    self.load_op_t(r)?;
                    self.il(1, "\tld\tc,t");
                    self.load_op_t(l)?;
                    self.il(2, format!("\t{mnem}\tt,c"));
                }
                Ok(VRef::T)
            }
            IntTy::I16 | IntTy::U16 => {
                self.stage_word_pair(l, r)?;
                // FT &= BC byte-wise: low via T&C, then the high byte via the
                // EXG idiom (REFERENCE.md).
                self.il(2, format!("\t{mnem}\tt,c"));
                self.il(1, "\texg\tf,t");
                self.il(2, format!("\t{mnem}\tt,b"));
                self.il(1, "\texg\tf,t");
                Ok(VRef::FT)
            }
            IntTy::I32 | IntTy::U32 => {
                let dst = dst.expect("double dst");
                let lp = self.pair_operand(l)?;
                let rp = self.pair_operand(r)?;
                for half in [0u16, 1] {
                    self.load_slot_bc(rp + half);
                    self.load_slot_ft(lp + half);
                    self.il(2, format!("\t{mnem}\tt,c"));
                    self.il(1, "\texg\tf,t");
                    self.il(2, format!("\t{mnem}\tt,b"));
                    self.il(1, "\texg\tf,t");
                    self.store_ft_slot(dst + half);
                }
                Ok(VRef::Pair32(dst))
            }
        }
    }

    /// lsl/lsr/asr at every width. Sub-word values extend per signedness
    /// (LSR always zero-extends the bit pattern); 32-bit shifts go through
    /// the word-assembly helpers. Counts are assumed in range (UB).
    fn emit_shift(
        &mut self,
        op: CoreBinOp,
        ty: IntTy,
        l: &Operand,
        r: &Operand,
        dst: Option<u16>,
    ) -> Result<VRef, EmitError> {
        let mnem = match op {
            CoreBinOp::Lsl => "ls",
            CoreBinOp::Lsr => "rs",
            CoreBinOp::Asr => "rsa",
            _ => return Err(EmitError::internal("internal: shift op mismatch")),
        };
        match ty {
            IntTy::I8 | IntTy::U8 => {
                // Count → C first (T is the staging hub), then the value.
                self.load_op_t(r)?;
                self.il(1, "\tld\tc,t");
                self.load_op_t(l)?;
                // Extension rule: LSR zero-extends the bit pattern; ASR/LSL
                // follow the signedness.
                let zero_ext = matches!(op, CoreBinOp::Lsr) || !matches!(ty, IntTy::I8);
                if zero_ext {
                    self.il(2, "\tld\tf,$00");
                } else {
                    self.il(1, "\text");
                }
                self.il(1, format!("\t{mnem}\tft,c"));
                Ok(VRef::T)
            }
            IntTy::I16 | IntTy::U16 => {
                self.load_op_t(r)?;
                self.il(1, "\tld\tc,t");
                self.load_op_ft(l)?;
                self.il(1, format!("\t{mnem}\tft,c"));
                Ok(VRef::FT)
            }
            IntTy::I32 | IntTy::U32 => {
                let dst = dst.expect("double dst");
                let lp = self.pair_operand(l)?;
                // The count is the same 32-bit type: its low byte (the only
                // meaningful part — counts are assumed in 0..31) lives in the
                // LSW cell. K11: a constant count parks as a PAIR (two
                // cells) — the old one-cell allocation let the Imm32 store
                // stomp the neighbour slot and passed the MSW slot (= 0) as
                // the count, so every constant-count 32-bit shift took the
                // helper's c == 0 fast path and returned the unshifted value.
                let rc = match r {
                    Operand::Slot(s) => s + 1,
                    Operand::Imm32(x) => {
                        let s = self.alloc_scratch(2)?;
                        let v = VRef::Imm32(*x);
                        self.to_slot(&v, s)?;
                        s + 1
                    }
                    Operand::Imm(x) => {
                        // Zero-extend a word immediate into the pair.
                        let s = self.alloc_scratch(2)?;
                        let v = VRef::Imm(*x);
                        self.to_slot(&v, s + 1)?;
                        self.il(4, "\tld\tde,$0000");
                        self.il(2, format!("\tstow\tde,{}", s));
                        s + 1
                    }
                    other => {
                        return Err(EmitError::internal(format!(
                            "internal: 32-bit shift count in a {} operand",
                            other.to_vref().name()
                        )))
                    }
                };
                let helper = match op {
                    CoreBinOp::Lsl => "ml8_shl32",
                    CoreBinOp::Lsr => "ml8_shr32",
                    CoreBinOp::Asr => "ml8_sar32",
                    _ => unreachable!(),
                };
                self.needs.shifts32 = true;
                let args = [
                    super::frame::Arg { v: VRef::Pair32(lp), cells: 2 },
                    super::frame::Arg { v: VRef::Slot(rc), cells: 1 },
                ];
                self.call_internal(helper, &args, super::layout::ValueClass::Double)?;
                self.to_slot(&VRef::Ladder, dst)?;
                Ok(VRef::Pair32(dst))
            }
        }
    }

    // -- negation ---------------------------------------------------------------------

    pub(crate) fn emit_neg(&mut self, ty: &CoreType, value: &CoreExpr) -> Result<VRef, EmitError> {
        // Same discipline as emit_bin: the result slot goes in FIRST so the
        // operand temp staged below it frees LIFO around it.
        let dst = if matches!(self.class_of(ty), super::layout::ValueClass::Double) {
            Some(self.alloc_scratch(2)?)
        } else {
            None
        };
        let d_after = self.scratch_depth();
        let (o, _oc) = self.stage_operand(value)?;
        let res = match ty.as_int() {
            Some(IntTy::I8 | IntTy::U8) => {
                self.load_op_t(&o)?;
                self.il(1, "\tneg\tt");
                VRef::T
            }
            Some(IntTy::I16 | IntTy::U16) => {
                self.load_op_ft(&o)?;
                self.il(1, "\tneg\tft");
                VRef::FT
            }
            Some(IntTy::I32 | IntTy::U32) => {
                // −A = ~A + 1: lsw' = −lsw; msw' = ~msw + (lsw == 0).
                let s = self.pair_operand(&o)?;
                let dst = dst.expect("double dst");
                // carry = (lsw == 0) → BC = (0:carry)
                self.load_slot_ft(s + 1);
                self.il(1, "\ttst\tft");
                self.il(2, "\tld\tt,$00");
                let l_nc = self.fresh();
                self.jump(Jump::Jcc("ne".into(), l_nc.clone()));
                self.il(2, "\tld\tt,$01");
                self.label(l_nc);
                self.il(2, "\tld\tb,$00");
                self.il(1, "\tld\tc,t");
                // msw' = ~msw + carry
                self.load_slot_ft(s);
                self.il(2, "\txor\tt,$ff");
                self.il(1, "\tnot\tf");
                self.il(2, "\tadd\tft,bc");
                self.store_ft_slot(dst);
                // lsw' = −lsw
                self.load_slot_ft(s + 1);
                self.il(1, "\tneg\tft");
                self.store_ft_slot(dst + 1);
                VRef::Pair32(dst)
            }
            None => return Err(EmitError::internal("internal: negation on a non-integer type")),
        };
        self.restore_scratch(d_after);
        Ok(res)
    }

    // -- conversions ----------------------------------------------------------------------

    pub(crate) fn emit_convert(
        &mut self,
        from: CoreScalar,
        to: CoreScalar,
        value: &CoreExpr,
    ) -> Result<VRef, EmitError> {
        let d0 = self.scratch_depth();
        let (o, oc) = self.stage_operand(value)?;
        let mut v = o.to_vref();
        // K10c: Operand cannot tell a parked 32-bit pair from a single word
        // (K10b), so for a Double-class source re-wrap the slot form into
        // its pair (MSW at s, LSW at s+1 — the frame invariant), exactly
        // like the eq site does. Without this, convert_seq treated the pair
        // base as one cell, parked a single word and read the stale
        // neighbour as the LSW — every conversion of a slot-resident 32-bit
        // source emitted garbage (M4 runtime escalation: `mark 81` printed
        // NUL; the conversion of an expression result was unaffected
        // because that form parks both cells itself).
        if oc == 2 {
            if let VRef::Slot(s) = v {
                v = VRef::Pair32(s);
            }
        }
        let res = self.convert_seq(&v, from, to)?;
        self.restore_scratch(d0);
        Ok(res)
    }

    /// The conversion sequence itself (shared by inline lowering and the
    /// emitted `ml8_builtin_{name}` functions — those stage the source from
    /// a param slot and reuse this exact logic).
    pub(crate) fn convert_seq(
        &mut self,
        o: &VRef,
        from: CoreScalar,
        to: CoreScalar,
    ) -> Result<VRef, EmitError> {
        let from_d = matches!(from, CoreScalar::Int(IntTy::I32 | IntTy::U32));
        let to_d = matches!(to, CoreScalar::Int(IntTy::I32 | IntTy::U32));
        let to_b = matches!(to, CoreScalar::Int(IntTy::I8 | IntTy::U8) | CoreScalar::Char);
        // Source slot(s): a Double source keeps its pair slot (or parks a
        // constant into one), anything else a single cell.
        let s = if from_d {
            match o {
                VRef::Pair32(s) => *s,
                VRef::Slot(_) | VRef::FT | VRef::T | VRef::Ladder => {
                    let s = self.alloc_scratch(2)?;
                    self.to_slot(o, s)?;
                    s
                }
                VRef::Imm32(x) => {
                    let s = self.alloc_scratch(2)?;
                    let v = VRef::Imm32(*x);
                    self.to_slot(&v, s)?;
                    s
                }
                other => {
                    return Err(EmitError::internal(format!(
                        "internal: 32-bit conversion source in a {} value",
                        other.name()
                    )))
                }
            }
        } else {
            self.stable_slot(o)?
        };
        if to_d {
            let dst = self.alloc_scratch(2)?;
            let from_signed = matches!(from, CoreScalar::Int(IntTy::I8 | IntTy::I16 | IntTy::I32));
            if from_d {
                // Double → Double: copy the pair.
                self.to_slot(&VRef::Pair32(s), dst)?;
            } else if matches!(from, CoreScalar::Char) || !from_signed {
                // Unsigned byte/word → wider: zero-fill the MSW.
                if from_b_src(from) {
                    self.load_slot_t(s);
                    self.il(2, "\tld\tf,$00");
                } else {
                    self.load_slot_ft(s);
                }
                self.store_ft_slot(dst + 1); // LSW
                self.il(4, "\tld\tft,$0000");
                self.store_ft_slot(dst); // MSW = 0
            } else {
                // Signed byte/word → wider: sign-extend the LSW, then
                // replicate the VALUE's sign bit into the MSW with
                // RSA FT,15 (arithmetic shift — the fill is $FFFF for a
                // negative value, $0000 otherwise). The old `ld t,f /
                // ext` replicated the sign of the source's HIGH BYTE:
                // for an i8 source that coincides with the value's sign,
                // but for ANY i16 whose high byte is neither $00 nor
                // $FF it was wrong — -1000 ($FC18) converted to
                // $FFFCFC18 (-12616) and -32768 ($8000) to $FF808000.
                // (M5 escalation: Print.i16/-32768 printed -8355840.)
                if from_b_src(from) {
                    self.load_slot_t(s);
                    self.il(1, "\text");
                } else {
                    self.load_slot_ft(s);
                }
                self.store_ft_slot(dst + 1); // LSW (extended)
                self.il(2, format!("\t{}\tft,15", "rsa")); // FT := sign fill
                self.store_ft_slot(dst); // MSW = sign fill
            }
            return Ok(VRef::Pair32(dst));
        }
        if to_b {
            // Target byte: the source's low byte.
            if from_d {
                self.load_slot_t(s + 1); // LSW low byte
            } else {
                self.load_slot_t(s);
            }
            return Ok(VRef::T);
        }
        // Target word.
        if from_d {
            self.load_slot_ft(s + 1); // truncate: the LSW
        } else if from_b_src(from) {
            self.load_slot_t(s);
            if matches!(from, CoreScalar::Int(IntTy::I8)) {
                self.il(1, "\text"); // sign-extend
            } else {
                self.il(2, "\tld\tf,$00"); // zero-extend
            }
        } else {
            self.load_slot_ft(s);
        }
        Ok(VRef::FT)
    }

    // -- comparisons -------------------------------------------------------------------------

    pub(crate) fn emit_ord(
        &mut self,
        op: CoreOrdOp,
        domain: &CoreOrdered,
        lhs: &CoreExpr,
        rhs: &CoreExpr,
    ) -> Result<VRef, EmitError> {
        let d0 = self.scratch_depth();
        let (l, _lc) = self.stage_operand(lhs)?;
        let (r, _rc) = self.stage_operand(rhs)?;
        let res = match domain {
            CoreOrdered::String => {
                self.needs.ord_str = true;
                let lp = self.pair_operand_word(&l)?;
                let rp = self.pair_operand_word(&r)?;
                let args = [
                    super::frame::Arg { v: VRef::Slot(lp), cells: 1 },
                    super::frame::Arg { v: VRef::Slot(rp), cells: 1 },
                ];
                self.call_internal("ml8_ordstr", &args, super::layout::ValueClass::Byte)?;
                // T = −1/0/1: signed compare against zero.
                let cc = match op {
                    CoreOrdOp::Lt => "lt",
                    CoreOrdOp::Le => "le",
                    CoreOrdOp::Gt => "gt",
                    CoreOrdOp::Ge => "ge",
                };
                self.il(2, "\tcmp\tt,$00");
                let l_yes = self.fresh();
                self.jump(Jump::Jcc(cc.into(), l_yes.clone()));
                self.il(2, "\tld\tt,$00");
                let l_end = self.fresh();
                self.jump(Jump::J(l_end.clone()));
                self.label(l_yes);
                self.il(2, "\tld\tt,$01");
                self.label(l_end);
                VRef::T
            }
            CoreOrdered::Char | CoreOrdered::Int(_) => {
                let signed = match domain {
                    CoreOrdered::Int(t) => t.signed(),
                    _ => false, // char orders as unsigned bytes
                };
                let width = match domain {
                    CoreOrdered::Int(t) => t.size(),
                    CoreOrdered::Char => 1,
                    CoreOrdered::String => unreachable!(),
                };
                let cc = match (op, signed) {
                    (CoreOrdOp::Lt, true) => "lt",
                    (CoreOrdOp::Le, true) => "le",
                    (CoreOrdOp::Gt, true) => "gt",
                    (CoreOrdOp::Ge, true) => "ge",
                    (CoreOrdOp::Lt, false) => "ltu",
                    (CoreOrdOp::Le, false) => "leu",
                    (CoreOrdOp::Gt, false) => "gtu",
                    (CoreOrdOp::Ge, false) => "geu",
                };
                match width {
                    1 => {
                        if let Operand::Imm(x) = &r {
                            self.load_op_t(&l)?;
                            self.il(2, format!("\tcmp\tt,{}", x & 0xFF));
                        } else {
                            self.load_op_t(&r)?;
                            self.il(1, "\tld\tc,t");
                            self.load_op_t(&l)?;
                            self.il(1, "\tcmp\tt,c");
                        }
                        self.result_bool(cc)?;
                        VRef::T
                    }
                    2 => {
                        if let Operand::Imm(x) = &r {
                            self.load_op_ft(&l)?;
                            self.il(4, format!("\tld\tbc,{}", fmt16(*x)));
                            self.il(1, "\tcmp\tft,bc");
                        } else {
                            self.stage_word_pair(&l, &r)?;
                            self.il(1, "\tcmp\tft,bc");
                        }
                        self.result_bool(cc)?;
                        VRef::T
                    }
                    _ => {
                        // 32-bit: MSW decides unless equal, then the LSW
                        // compares unsigned (signed case) / unsigned throughout.
                        let lp = self.pair_operand(&l)?;
                        let rp = self.pair_operand(&r)?;
                        self.load_slot_bc(rp);
                        self.load_slot_ft(lp);
                        self.il(1, "\tcmp\tft,bc");
                        let l_msw = self.fresh();
                        self.jump(Jump::Jcc("ne".into(), l_msw.clone()));
                        // MSW equal → LSW unsigned compare.
                        self.load_slot_bc(rp + 1);
                        self.load_slot_ft(lp + 1);
                        self.il(1, "\tcmp\tft,bc");
                        let cc = match op {
                            CoreOrdOp::Lt => "ltu",
                            CoreOrdOp::Le => "leu",
                            CoreOrdOp::Gt => "gtu",
                            CoreOrdOp::Ge => "geu",
                        };
                        let yes = self.fresh();
                        self.jump(Jump::Jcc(cc.to_string(), yes.clone()));
                        self.il(2, "\tld\tt,$00");
                        let l_end1 = self.fresh();
                        self.jump(Jump::J(l_end1.clone()));
                        self.label(yes);
                        self.il(2, "\tld\tt,$01");
                        self.label(l_end1);
                        let l_done = self.fresh();
                        self.jump(Jump::J(l_done.clone()));
                        // MSW decides (signed semantics when the type is signed).
                        self.label(l_msw);
                        let cc_m = match (op, signed) {
                            (CoreOrdOp::Lt, true) => "lt",
                            (CoreOrdOp::Le, true) => "le",
                            (CoreOrdOp::Gt, true) => "gt",
                            (CoreOrdOp::Ge, true) => "ge",
                            (CoreOrdOp::Lt, false) => "ltu",
                            (CoreOrdOp::Le, false) => "leu",
                            (CoreOrdOp::Gt, false) => "gtu",
                            (CoreOrdOp::Ge, false) => "geu",
                        };
                        let yes2 = self.fresh();
                        self.jump(Jump::Jcc(cc_m.into(), yes2.clone()));
                        self.il(2, "\tld\tt,$00");
                        let l_end2 = self.fresh();
                        self.jump(Jump::J(l_end2.clone()));
                        self.label(yes2);
                        self.il(2, "\tld\tt,$01");
                        self.label(l_end2);
                        self.label(l_done);
                        VRef::T
                    }
                }
            }
        };
        self.restore_scratch(d0);
        Ok(res)
    }

    /// Emit `T = (flags satisfy cc) ? 1 : 0`.
    fn result_bool(&mut self, cc: &str) -> Result<(), EmitError> {
        // Bool materialisation: T = 1 when `cc`, else T = 0 — the same
        // branch shape as the 32-bit ordering path (which was always
        // right). The original shape parked T=0 first and jumped to a
        // label placed AFTER the T=1 store, so every 8/16-bit
        // integer/char comparison came out INVERTED — found by the M5
        // stdlib smoke (String.get/Bytes.get/Print.string/Char
        // classification all took the wrong branch silently; no M4
        // runtime witness exercised non-32-bit ordering — compute.ml8
        // uses equality only).
        let yes = self.fresh();
        let l_end = self.fresh();
        self.jump(Jump::Jcc(cc.into(), yes.clone()));
        self.il(2, "\tld\tt,$00");
        self.jump(Jump::J(l_end.clone()));
        self.label(yes);
        self.il(2, "\tld\tt,$01");
        self.label(l_end);
        Ok(())
    }
}

fn from_b_src(from: CoreScalar) -> bool {
    matches!(
        from,
        CoreScalar::Int(IntTy::I8 | IntTy::U8) | CoreScalar::Char
    )
}

use crate::emit::buf::Jump;
use crate::emit::EmitError;
use crate::emit::Emitter;

impl<'p> Emitter<'p> {
    // -- arithmetic helpers ----------------------------------------------------------------

    /// ml8_mul16(a, b) -> FT — the low 16 bits of the product (shift-add).
    pub(super) fn emit_mul16(&mut self) -> Result<(), EmitError> {
        self.comment("ml8_mul16(a, b) -> FT — low 16 bits of a*b (wrap semantics)");
        // Locals: acc@1; params a@2, b@3. Leaf.
        self.begin_routine("ml8_mul16", 1, 2, false);
        self.il(4, "\tld\tft,$0000");
        self.store_ft_slot(1); // acc = 0
        let l_loop = self.fresh();
        let l_done = self.fresh();
        let l_shift = self.fresh();
        self.label(l_loop.clone());
        self.il(2, "\tpick\tde,3");
        self.il(1, "\tld\tft,de");
        self.il(1, "\ttst\tft");
        self.jump(Jump::Jcc("eq".into(), l_done.clone())); // b == 0 → done
        self.il(2, "\tpick\tde,3");
        self.il(1, "\tld\tft,de");
        self.il(2, "\tand\tt,$01");
        self.il(2, "\tcmp\tt,$00");
        self.jump(Jump::Jcc("eq".into(), l_shift.clone()));
        // acc += a.
        self.il(2, "\tpick\tde,2");
        self.il(1, "\tld\tft,de");
        self.il(1, "\tld\tbc,ft"); // BC = a
        self.il(2, "\tpick\tde,1");
        self.il(1, "\tld\tft,de"); // FT = acc
        self.il(2, "\tadd\tft,bc");
        self.store_ft_slot(1);
        self.label(l_shift);
        // b >>= 1; a <<= 1.
        self.il(2, "\tpick\tde,3");
        self.il(1, "\tld\tft,de");
        self.il(2, "\trs\tft,1");
        self.store_ft_slot(3);
        self.il(2, "\tpick\tde,2");
        self.il(1, "\tld\tft,de");
        self.il(2, "\tls\tft,1");
        self.store_ft_slot(2);
        self.jump(Jump::J(l_loop.clone()));
        self.label(l_done);
        self.il(2, "\tpick\tde,1");
        self.il(1, "\tld\tft,de");
        self.end_routine();
        Ok(())
    }

    /// ml8_mul16w(x, y) -> the full 32-bit product as the return ladder
    /// (MSW in FT, LSW in the next FT-stack cell).
    pub(super) fn emit_mul16w(&mut self) -> Result<(), EmitError> {
        self.comment("ml8_mul16w(x, y) -> ladder — the full 32-bit product of two 16-bit words");
        // Locals: lo@1, hi@2; params x@3, y@4. Leaf.
        self.begin_routine("ml8_mul16w", 2, 2, false);
        self.il(4, "\tld\tft,$0000");
        self.store_ft_slot(1);
        self.store_ft_slot(2); // lo = hi = 0
        let l_loop = self.fresh();
        let l_done = self.fresh();
        let l_shift = self.fresh();
        let l_nc = self.fresh();
        self.label(l_loop.clone());
        self.il(2, "\tpick\tde,4");
        self.il(1, "\tld\tft,de");
        self.il(1, "\ttst\tft");
        self.jump(Jump::Jcc("eq".into(), l_done.clone())); // y == 0 → done
        self.il(2, "\tpick\tde,4");
        self.il(1, "\tld\tft,de");
        self.il(2, "\tand\tt,$01");
        self.il(2, "\tcmp\tt,$00");
        self.jump(Jump::Jcc("eq".into(), l_shift.clone()));
        // lo += x with the carry into hi.
        self.il(2, "\tpick\tde,3");
        self.il(1, "\tld\tft,de");
        self.il(1, "\tld\tbc,ft"); // BC = x
        self.il(2, "\tpick\tde,1");
        self.il(1, "\tld\tft,de"); // FT = lo
        self.il(2, "\tadd\tft,bc");
        self.store_ft_slot(1); // new lo
        self.il(1, "\tcmp\tft,bc"); // carry = (new_lo <u x)
        self.il(2, "\tld\tt,$00");
        self.jump(Jump::Jcc("geu".into(), l_nc.clone()));
        self.il(2, "\tld\tt,$01");
        self.label(l_nc);
        self.il(2, "\tld\tb,$00");
        self.il(1, "\tld\tc,t"); // BC = carry
        self.il(2, "\tpick\tde,2");
        self.il(1, "\tld\tft,de"); // FT = hi
        self.il(2, "\tadd\tft,bc");
        self.store_ft_slot(2);
        self.label(l_shift);
        self.il(2, "\tpick\tde,4");
        self.il(1, "\tld\tft,de");
        self.il(2, "\trs\tft,1");
        self.store_ft_slot(4); // y >>= 1
        self.il(2, "\tpick\tde,3");
        self.il(1, "\tld\tft,de");
        self.il(2, "\tls\tft,1");
        self.store_ft_slot(3); // x <<= 1
        self.jump(Jump::J(l_loop.clone()));
        self.label(l_done);
        // Ladder: LSW committed, MSW in FT.
        self.il(2, "\tpick\tde,1");
        self.il(1, "\tld\tft,de");
        self.il(1, "\tpush\tft");
        self.il(2, "\tpick\tde,2");
        self.il(1, "\tld\tft,de");
        self.end_routine();
        Ok(())
    }

    /// ml8_mul32(a, b) -> ladder — the wrapping 32-bit product, composed from
    /// 16-bit partial products: mod 2^32, a*b = (a_l*b_l) + ((a_l*b_h +
    /// a_h*b_l) << 16). The cross-term sum q therefore lands ENTIRELY in the
    /// high word: res_lo = p_lo (no add, no carry) and res_hi = p_hi + q,
    /// both wrapping 16-bit.
    pub(super) fn emit_mul32(&mut self) -> Result<(), EmitError> {
        self.comment("ml8_mul32(a32, b32) -> ladder — wrapping 32-bit product (partial-product composition)");
        // Locals: p_hi@1, p_lo@2, q1@3, q2@4, q@5, res_hi@7 (@6 unused);
        // params a_m@8, a_l@9, b_m@10, b_l@11. Calls helpers → saves HL.
        self.begin_routine("ml8_mul32", 7, 4, true);
        let a_m = self.rparam(0);
        let a_l = self.rparam(1);
        let b_m = self.rparam(2);
        let b_l = self.rparam(3);
        // p = a_l * b_l (wide): MSW → p_hi@1, LSW → p_lo@2.
        self.rcall("ml8_mul16w", &[(a_l, 1), (b_l, 1)]);
        self.consume_ladder(1); // consume_ladder(d): MSW→d, LSW→d+1
        // q1 = a_l * b_h (low 16).
        self.rcall("ml8_mul16", &[(a_l, 1), (b_m, 1)]);
        self.store_ft_slot(3);
        // q2 = a_h * b_l (low 16).
        self.rcall("ml8_mul16", &[(a_m, 1), (b_l, 1)]);
        self.store_ft_slot(4);
        // q = q1 + q2 (wraps) — the cross term, at weight 2^16.
        self.il(2, "\tpick\tde,4");
        self.il(1, "\tld\tft,de");
        self.il(1, "\tld\tbc,ft");
        self.il(2, "\tpick\tde,3");
        self.il(1, "\tld\tft,de");
        self.il(2, "\tadd\tft,bc");
        self.store_ft_slot(5);
        // res_hi = p_hi + q (wrapping 16-bit). The low word is p_lo ALONE:
        // the cross terms enter only at weight 2^16, so there is no low-word
        // add and no carry to propagate (the old shape added q into p_lo and
        // carried — every product with a nonzero cross term lost its high
        // half: 1 * 65536 yielded 1, a 70,000-byte file's Length decoded as
        // 4,465 through File._read32).
        self.il(2, "\tpick\tde,5");
        self.il(1, "\tld\tft,de");
        self.il(1, "\tld\tbc,ft"); // BC = q
        self.il(2, "\tpick\tde,1");
        self.il(1, "\tld\tft,de"); // FT = p_hi
        self.il(2, "\tadd\tft,bc");
        self.store_ft_slot(7); // res_hi
        // Ladder: MSW = res_hi@7, LSW = p_lo@2.
        self.build_ladder(7, 2);
        self.end_routine();
        Ok(())
    }

    // -- 16-bit division --------------------------------------------------------------------

    /// The shared 16-bit unsigned long-division loop body generator:
    /// quotient into `q`, remainder into `r`, operands at `a`/`b`, counter at
    /// `cnt`; 16 fixed iterations (the divisor is known non-zero — the call
    /// site checked).
    pub(super) fn emit_udiv_core(&mut self, label: &str, want: u8) {
        // want: 0 = quotient, 1 = remainder.
        // Locals: cnt@1, q@2, r@3; params a@4, b@5. Leaf.
        self.comment(&format!("{label} — 16-iteration shift-subtract (divisor pre-checked non-zero)"));
        self.begin_routine(label, 3, 2, false);
        self.il(4, "\tld\tft,$10");
        self.store_ft_slot(1); // cnt = 16
        self.il(4, "\tld\tft,$0000");
        self.store_ft_slot(2); // q = 0
        self.store_ft_slot(3); // r = 0
        let l_loop = self.fresh();
        let l_done = self.fresh();
        let l_skip = self.fresh();
        let l_z = self.fresh();
        self.label(l_loop.clone());
        // bit = MSB(a) → 0/1 → BC.
        self.il(2, "\tpick\tde,4");
        self.il(1, "\tld\tft,de");
        self.il(1, "\tld\tt,f");
        self.il(2, "\tand\tt,$80");
        self.il(2, "\tcmp\tt,$00");
        self.il(2, "\tld\tt,$00");
        self.jump(Jump::Jcc("eq".into(), l_z.clone()));
        self.il(2, "\tld\tt,$01");
        self.label(l_z);
        self.il(2, "\tld\tb,$00");
        self.il(1, "\tld\tc,t"); // BC = bit
        // a <<= 1.
        self.il(2, "\tpick\tde,4");
        self.il(1, "\tld\tft,de");
        self.il(2, "\tls\tft,1");
        self.store_ft_slot(4);
        // r = (r << 1) + bit.
        self.il(2, "\tpick\tde,3");
        self.il(1, "\tld\tft,de");
        self.il(2, "\tls\tft,1");
        self.il(2, "\tadd\tft,bc");
        self.store_ft_slot(3);
        // compare r and b (unsigned).
        self.il(2, "\tpick\tde,5");
        self.il(1, "\tld\tft,de");
        self.il(1, "\tld\tbc,ft"); // BC = b
        self.il(2, "\tpick\tde,3");
        self.il(1, "\tld\tft,de"); // FT = r
        self.il(1, "\tcmp\tft,bc");
        self.jump(Jump::Jcc("ltu".into(), l_skip.clone()));
        // r -= b.
        self.il(2, "\tpick\tde,3");
        self.il(1, "\tld\tft,de");
        self.il(2, "\tsub\tft,bc");
        self.store_ft_slot(3);
        // q = (q << 1) | 1.
        self.il(2, "\tpick\tde,2");
        self.il(1, "\tld\tft,de");
        self.il(2, "\tls\tft,1");
        self.il(2, "\tadd\tft,1");
        self.store_ft_slot(2);
        let l_qend = self.fresh();
        self.jump(Jump::J(l_qend.clone()));
        self.label(l_skip);
        // q <<= 1 on EVERY iteration: a skip still shifts the 0 quotient
        // bit into place. Leaving the skip unshifted compressed the
        // quotient bits together (M4 runtime escalation: 42/7 returned 3,
        // 300/7 returned 7 — reproduced by simulating the emitted loop).
        self.il(2, "\tpick\tde,2");
        self.il(1, "\tld\tft,de");
        self.il(2, "\tls\tft,1");
        self.store_ft_slot(2);
        self.label(l_qend);
        // cnt -= 1; loop while ≠ 0.
        self.il(2, "\tpick\tde,1");
        self.il(1, "\tld\tft,de");
        self.il(2, "\tsub\tft,1");
        self.store_ft_slot(1);
        self.il(1, "\ttst\tft");
        self.jump(Jump::Jcc("ne".into(), l_loop.clone()));
        self.label(l_done);
        match want {
            0 => {
                self.il(2, "\tpick\tde,2");
                self.il(1, "\tld\tft,de"); // quotient
            }
            _ => {
                self.il(2, "\tpick\tde,3");
                self.il(1, "\tld\tft,de"); // remainder
            }
        }
        self.end_routine();
    }

    /// ml8_sdiv16 / ml8_smod16 — truncation toward zero via magnitudes:
    /// |min| fits the unsigned width, the sign correction wraps (`min / -1`
    /// → `min`, `min mod -1` → 0 fall out of the wrap arithmetic).
    pub(super) fn emit_sdiv16(&mut self) -> Result<(), EmitError> {
        self.comment("ml8_sdiv16(a, b) -> FT — signed division, truncation toward zero");
        // Locals: sa@1, sb@2, aa@3, bb@4, qs@5; params a@6, b@7. Calls udiv16.
        self.begin_routine("ml8_sdiv16", 5, 2, true);
        let a = self.rparam(0);
        let b = self.rparam(1);
        // sa = (a >> 15) & 1 → 0/1.
        self.emit_sign_bit(a, 1);
        self.emit_sign_bit(b, 2);
        // aa = sa ? −a : a.
        self.emit_cond_negate(a, 1, 3);
        // bb = sb ? −b : b.
        self.emit_cond_negate(b, 2, 4);
        // q = udiv16(aa, bb).
        self.rcall("ml8_udiv16", &[(3, 1), (4, 1)]);
        self.store_ft_slot(5); // qs = q_mag
        // Signs differ → negate.
        self.il(2, "\tpick\tde,1");
        self.il(1, "\tld\tt,e"); // T = sa
        self.il(1, "\tld\tc,t"); // C = sa
        self.il(2, "\tpick\tde,2");
        self.il(1, "\tld\tt,e"); // T = sb
        self.il(1, "\tcmp\tt,c");
        let l_same = self.fresh();
        self.jump(Jump::Jcc("eq".into(), l_same.clone()));
        self.il(2, "\tpick\tde,5");
        self.il(1, "\tld\tft,de");
        self.il(1, "\tneg\tft");
        let j = self.fresh();
        self.jump(Jump::J(j.clone()));
        self.label(l_same);
        self.il(2, "\tpick\tde,5");
        self.il(1, "\tld\tft,de");
        self.label(j);
        self.end_routine();
        Ok(())
    }

    pub(super) fn emit_smod16(&mut self) -> Result<(), EmitError> {
        self.comment("ml8_smod16(a, b) -> FT — signed remainder, sign of the dividend");
        // Locals: qs@1, ps@2; params a@3, b@4. Calls sdiv16 + mul16.
        self.begin_routine("ml8_smod16", 2, 2, true);
        let a = self.rparam(0);
        let b = self.rparam(1);
        self.rcall("ml8_sdiv16", &[(a, 1), (b, 1)]);
        self.store_ft_slot(1); // qs
        self.rcall("ml8_mul16", &[(1, 1), (b, 1)]);
        self.store_ft_slot(2); // ps = qs * b
        // r = a − ps.
        self.il(2, format!("\tpick\tde,{}", a));
        self.il(1, "\tld\tft,de");
        self.il(2, "\tpick\tde,2");
        self.il(1, "\tld\tft,de");
        self.il(1, "\tld\tbc,ft");
        self.il(2, format!("\tpick\tde,{}", a));
        self.il(1, "\tld\tft,de");
        self.il(2, "\tsub\tft,bc");
        self.end_routine();
        Ok(())
    }

    /// T = the sign bit (bit 7 of the high byte) of the word at slot `s`,
    /// normalized to 0/1, stored into slot `dst`.
    fn emit_sign_bit(&mut self, s: u16, dst: u16) {
        self.il(2, format!("\tpick\tde,{}", s));
        self.il(1, "\tld\tft,de");
        self.il(1, "\tld\tt,f");
        self.il(2, "\tand\tt,$80");
        self.il(2, "\tcmp\tt,$00");
        self.il(2, "\tld\tt,$00");
        let l_z = self.fresh();
        self.jump(Jump::Jcc("eq".into(), l_z.clone()));
        self.il(2, "\tld\tt,$01");
        self.label(l_z);
        // F-as-data hygiene: CMP left its flags in F and store_ft_slot parks
        // the whole FT word — clear F so the slot holds exactly 0/1 (the
        // readers take the low byte, but the slot must not carry flag bits).
        self.il(2, "\tld\tf,$00");
        self.store_ft_slot(dst);
    }

    /// dst pair = sign ? −src pair : src pair (the sign bit lives in `sgn`).
    fn emit_cond_negate(&mut self, sm: u16, sgn: u16, dm: u16) {
        // NOTE: for 16-bit values sm is the single source slot and dm is the
        // single destination slot.
        let l_yes = self.fresh();
        self.il(2, format!("\tpick\tde,{}", sgn));
        self.il(1, "\tld\tt,e");
        self.il(2, "\tcmp\tt,$00");
        self.jump(Jump::Jcc("ne".into(), l_yes.clone()));
        self.il(2, format!("\tpick\tde,{}", sm));
        self.il(1, "\tld\tft,de");
        self.store_ft_slot(dm);
        let j = self.fresh();
        self.jump(Jump::J(j.clone()));
        self.label(l_yes);
        self.il(2, format!("\tpick\tde,{}", sm));
        self.il(1, "\tld\tft,de");
        self.il(1, "\tneg\tft");
        self.store_ft_slot(dm);
        self.label(j);
    }

    // -- 32-bit division ----------------------------------------------------------------------

    pub(super) fn emit_udiv32(&mut self) -> Result<(), EmitError> {
        self.emit_udiv32_core("ml8_udiv32", 0);
        Ok(())
    }

    pub(super) fn emit_umod32(&mut self) -> Result<(), EmitError> {
        self.emit_udiv32_core("ml8_umod32", 1);
        Ok(())
    }

    /// The shared 32-bit unsigned long-division loop: 32 fixed iterations,
    /// word-pair registers (the divisor is pre-checked non-zero).
    fn emit_udiv32_core(&mut self, label: &str, want: u8) {
        self.comment(&format!("{label} — 32-iteration shift-subtract on word pairs"));
        // Locals: cnt@1, q_m@2, q_l@3, r_m@4, r_l@5, bs@6;
        // params a_m@7, a_l@8, b_m@9, b_l@10. Leaf.
        self.begin_routine(label, 6, 4, false);
        self.il(4, "\tld\tft,$20");
        self.store_ft_slot(1); // cnt = 32
        self.il(4, "\tld\tft,$0000");
        self.store_ft_slot(2);
        self.store_ft_slot(3); // q = 0
        self.store_ft_slot(4);
        self.store_ft_slot(5); // r = 0
        let l_loop = self.fresh();
        let l_skip = self.fresh();
        let l_dsub = self.fresh();
        let l_z = self.fresh();
        self.label(l_loop.clone());
        // bit = MSB(a_msw) → 0/1 → bs.
        self.il(2, "\tpick\tde,7");
        self.il(1, "\tld\tft,de");
        self.il(1, "\tld\tt,f");
        self.il(2, "\tand\tt,$80");
        self.il(2, "\tcmp\tt,$00");
        self.il(2, "\tld\tt,$00");
        self.jump(Jump::Jcc("eq".into(), l_z.clone()));
        self.il(2, "\tld\tt,$01");
        self.label(l_z);
        // CMP leaves its flags in F, and store_ft_slot parks the whole FT —
        // without clearing F the "bit" lands as 0x02xx and the r += bit
        // below pollutes r with 512 on every zero-bit iteration (M4 runtime
        // escalation: every 32-bit div/mod result came out garbage). The
        // flags are dead here: the j/eq above already consumed them.
        self.il(2, "\tld\tf,$00");
        self.store_ft_slot(6);
        // a <<= 1 (word pair with internal carry).
        self.shl32_slot(7, 8);
        // r = (r << 1) + bit.
        self.shl32_slot(4, 5);
        self.il(2, "\tpick\tde,6");
        self.il(1, "\tld\tft,de");
        self.il(1, "\tld\tbc,ft"); // BC = bit
        self.il(2, "\tpick\tde,5");
        self.il(1, "\tld\tft,de");
        self.il(2, "\tadd\tft,bc");
        self.store_ft_slot(5);
        // compare r and b (unsigned 32): msw first, then lsw.
        self.il(2, "\tpick\tde,9");
        self.il(1, "\tld\tft,de");
        self.il(1, "\tld\tbc,ft"); // BC = b_m
        self.il(2, "\tpick\tde,4");
        self.il(1, "\tld\tft,de"); // FT = r_m
        self.il(1, "\tcmp\tft,bc");
        self.jump(Jump::Jcc("gtu".into(), l_dsub.clone()));
        self.jump(Jump::Jcc("ltu".into(), l_skip.clone()));
        self.il(2, "\tpick\tde,10");
        self.il(1, "\tld\tft,de");
        self.il(1, "\tld\tbc,ft"); // BC = b_l
        self.il(2, "\tpick\tde,5");
        self.il(1, "\tld\tft,de"); // FT = r_l
        self.il(1, "\tcmp\tft,bc");
        self.jump(Jump::Jcc("ltu".into(), l_skip.clone()));
        self.label(l_dsub);
        // r -= b (r >= b overall — but the WORD-wise subtraction borrows:
        // K12, the MSW subtract must absorb the LSW borrow or 65536/65535
        // and friends come out wrong). borrow = (r_l <u b_l), computed
        // before r_l is overwritten; slot 6 (bs) is free here — the shift
        // bit was consumed above.
        self.il(2, "\tpick\tde,10"); // b_l
        self.il(1, "\tld\tft,de");
        self.il(1, "\tld\tbc,ft");
        self.il(2, "\tpick\tde,5"); // r_l
        self.il(1, "\tld\tft,de");
        self.il(1, "\tcmp\tft,bc");
        self.il(2, "\tld\tt,$00");
        let l_nc = self.fresh();
        self.jump(Jump::Jcc("geu".into(), l_nc.clone()));
        self.il(2, "\tld\tt,$01");
        self.label(l_nc);
        // F-as-data hygiene (the same rule as the bit-extraction store
        // above): CMP left its flags in F and store_ft_slot parks the whole
        // FT word — without clearing, the "borrow" would store as 0x02xx.
        // Only the low byte is read back, but the slot stays clean.
        self.il(2, "\tld\tf,$00");
        self.store_ft_slot(6); // bs = borrow (low byte)
        // r_l -= b_l.
        self.il(2, "\tpick\tde,10");
        self.il(1, "\tld\tft,de");
        self.il(1, "\tld\tbc,ft");
        self.il(2, "\tpick\tde,5");
        self.il(1, "\tld\tft,de");
        self.il(2, "\tsub\tft,bc");
        self.store_ft_slot(5);
        // r_m' = r_m − b_m − borrow, folded as r_m − (b_m + borrow): mod
        // 2^16 the two are identical even when b_m + borrow wraps. The fold
        // exists because the naive shape — sub ft,bc, then load the borrow
        // into T, CMP it, conditionally sub ft,1, store — CORRUPTS the
        // result: `ld t,e` overwrites FT's low byte and CMP writes F, so
        // the parked word becomes (flags:borrow) instead of the remainder.
        // M5 escalation (found by the stdlib Print/File decimal smoke):
        // every subtraction corrupted r_m; a quotient stayed right only
        // while no later iteration compared the corrupted word — 65536/65535
        // subtracts on the final iteration (the M4 witness) but 42/10
        // subtracts at iteration 30 of 32, and the corrupted r_m forced
        // spurious subtractions at 31/32 (q came out 7, hardware-stepped).
        // The fixed shape has no CMP/TST/branch between `sub ft,bc` and the
        // store, and neither ADD nor SUB touches F — the parked word is
        // exact. (umod32 shares this core; sdiv32/smod32 ride udiv32.)
        self.il(2, "\tpick\tde,6"); // bs word
        self.il(1, "\tld\tft,de");
        self.il(1, "\tld\tt,e"); // T = borrow
        self.il(2, "\tld\tf,$00"); // clear F before moving the word
        self.il(1, "\tld\tbc,ft"); // BC = borrow
        self.il(2, "\tpick\tde,9"); // b_m
        self.il(1, "\tld\tft,de");
        self.il(2, "\tadd\tft,bc"); // FT = b_m + borrow (mod 2^16)
        self.il(1, "\tld\tbc,ft");
        self.il(2, "\tpick\tde,4"); // r_m
        self.il(1, "\tld\tft,de");
        self.il(2, "\tsub\tft,bc"); // FT = r_m − (b_m + borrow) — exact
        self.store_ft_slot(4);
        // q = (q << 1) | 1 — the pair shift carries the LSW's bit15 into
        // the MSW (the old hand-rolled two-word shift dropped that carry,
        // wrong whenever an intermediate quotient straddled 16 bits).
        self.shl32_slot(2, 3);
        self.il(2, "\tpick\tde,3");
        self.il(1, "\tld\tft,de");
        self.il(2, "\tadd\tft,1");
        self.store_ft_slot(3);
        let l_qend = self.fresh();
        self.jump(Jump::J(l_qend.clone()));
        self.label(l_skip);
        // q <<= 1 on EVERY iteration: a skip still shifts the 0 quotient
        // bit into place (skipping it compressed the quotient bits — the
        // 16-bit core had the same defect; M4 runtime escalation).
        self.shl32_slot(2, 3);
        self.label(l_qend);
        // cnt -= 1; loop.
        self.il(2, "\tpick\tde,1");
        self.il(1, "\tld\tft,de");
        self.il(2, "\tsub\tft,1");
        self.store_ft_slot(1);
        self.il(1, "\ttst\tft");
        self.jump(Jump::Jcc("ne".into(), l_loop.clone()));
        // Result.
        match want {
            0 => self.build_ladder(2, 3),
            _ => self.build_ladder(4, 5),
        }
        self.end_routine();
    }

    pub(super) fn emit_sdiv32(&mut self) -> Result<(), EmitError> {
        self.comment("ml8_sdiv32(a32, b32) -> ladder — signed division, truncation toward zero");
        // Locals: sa@1, sb@2, aa@3-4, bb@5-6, qq@7-8; params @9..12. Calls udiv32.
        self.begin_routine("ml8_sdiv32", 8, 4, true);
        let a_m = self.rparam(0);
        let a_l = self.rparam(1);
        let b_m = self.rparam(2);
        let _b_l = self.rparam(3);
        self.emit_sign_bit32(a_m, 1);
        self.emit_sign_bit32(b_m, 2);
        // aa = sa ? −a : a.
        self.emit_cond_negate32(a_m, a_l, 1, 3, 4);
        self.emit_cond_negate32(b_m, _b_l, 2, 5, 6);
        // q = udiv32(aa, bb) → ladder → qq.
        self.rcall("ml8_udiv32", &[(3, 2), (5, 2)]);
        self.consume_ladder(7);
        // Signs differ → negate qq in place.
        self.il(2, "\tpick\tde,1");
        self.il(1, "\tld\tt,e");
        self.il(1, "\tld\tc,t");
        self.il(2, "\tpick\tde,2");
        self.il(1, "\tld\tt,e");
        self.il(1, "\tcmp\tt,c");
        let l_same = self.fresh();
        self.jump(Jump::Jcc("eq".into(), l_same.clone()));
        self.emit_negate32(7, 8, 7, 8);
        self.label(l_same);
        self.build_ladder(7, 8);
        self.end_routine();
        Ok(())
    }

    pub(super) fn emit_smod32(&mut self) -> Result<(), EmitError> {
        self.comment("ml8_smod32(a32, b32) -> ladder — signed remainder, sign of the dividend");
        // Locals: qq@1-2, pp@3-4, bs@5, rl@6, rm@7; params @8..11.
        self.begin_routine("ml8_smod32", 7, 4, true);
        let a_m = self.rparam(0);
        let a_l = self.rparam(1);
        let b_m = self.rparam(2);
        let _b_l = self.rparam(3);
        self.rcall("ml8_sdiv32", &[(a_m, 2), (b_m, 2)]);
        self.consume_ladder(1); // qq@1-2
        self.rcall("ml8_mul32", &[(1, 2), (b_m, 2)]);
        self.consume_ladder(3); // pp@3-4
        // borrow = (a_l <u p_l).
        self.il(2, "\tpick\tde,4");
        self.il(1, "\tld\tft,de");
        self.il(1, "\tld\tbc,ft"); // BC = p_l
        self.il(2, format!("\tpick\tde,{}", a_l));
        self.il(1, "\tld\tft,de");
        self.il(1, "\tcmp\tft,bc");
        let l_nc = self.fresh();
        self.il(2, "\tld\tt,$00");
        self.jump(Jump::Jcc("geu".into(), l_nc.clone()));
        self.il(2, "\tld\tt,$01");
        self.label(l_nc);
        // F-as-data hygiene: CMP left flags in F; the slot holds exactly 0/1.
        self.il(2, "\tld\tf,$00");
        self.store_ft_slot(5); // bs
        // r_l = a_l − p_l.
        self.il(2, "\tpick\tde,4");
        self.il(1, "\tld\tft,de");
        self.il(1, "\tld\tbc,ft");
        self.il(2, format!("\tpick\tde,{}", a_l));
        self.il(1, "\tld\tft,de");
        self.il(2, "\tsub\tft,bc");
        self.store_ft_slot(6);
        // r_m = a_m − p_m − borrow, folded as a_m − (p_m + borrow): mod 2^16
        // the two are identical even when p_m + borrow wraps. Two defects
        // fixed together (M5 escalation, hardware-stepped on 123 mod 10):
        // (1) the operand was b_m — the DIVISOR's MSW — it must be p_m
        // (slot 3), the product's MSW; compute's 65536 mod 65535 masked it
        // because both words were zero there. (2) the naive shape — sub
        // ft,bc, then `ld t,e` (borrow read), CMP it, conditional sub ft,1,
        // store — clobbers FT's low byte (the borrow read) and F (the CMP)
        // before the store, parking (flags:borrow) into rm instead of the
        // remainder: the same defect class as udiv32's K12 path. The fixed
        // shape has no CMP/TST/branch between `sub ft,bc` and the store,
        // and neither ADD nor SUB touches F.
        self.il(2, "\tpick\tde,5"); // bs word
        self.il(1, "\tld\tft,de");
        self.il(1, "\tld\tt,e"); // T = borrow
        self.il(2, "\tld\tf,$00"); // clear F before moving the word
        self.il(1, "\tld\tbc,ft"); // BC = borrow
        self.il(2, "\tpick\tde,3"); // p_m — the product's MSW
        self.il(1, "\tld\tft,de");
        self.il(2, "\tadd\tft,bc"); // FT = p_m + borrow (mod 2^16)
        self.il(1, "\tld\tbc,ft");
        self.il(2, format!("\tpick\tde,{}", a_m));
        self.il(1, "\tld\tft,de");
        self.il(2, "\tsub\tft,bc"); // FT = a_m − (p_m + borrow) — exact
        self.store_ft_slot(7); // rm
        self.build_ladder(7, 6);
        self.end_routine();
        Ok(())
    }

    /// The 32-bit sign bit = bit 31 = bit 7 of the MSW's high byte. The MSW
    /// is an ordinary 16-bit slot here, so the 16-bit emitter is the whole
    /// story (F-as-data hygiene included).
    fn emit_sign_bit32(&mut self, msw: u16, dst: u16) {
        self.emit_sign_bit(msw, dst);
    }

    /// 32-bit conditional negate (the sign bit in slot `sgn`).
    fn emit_cond_negate32(&mut self, sm: u16, sl: u16, sgn: u16, dm: u16, dl: u16) {
        let l_yes = self.fresh();
        self.il(2, format!("\tpick\tde,{}", sgn));
        self.il(1, "\tld\tt,e");
        self.il(2, "\tcmp\tt,$00");
        self.jump(Jump::Jcc("ne".into(), l_yes.clone()));
        self.copy_pair(sm, sl, dm, dl);
        let j = self.fresh();
        self.jump(Jump::J(j.clone()));
        self.label(l_yes);
        self.emit_negate32(sm, sl, dm, dl);
        self.label(j);
    }

    // -- 32-bit shifts --------------------------------------------------------------------------

    pub(super) fn emit_shift32(&mut self, op: crate::core::CoreBinOp) -> Result<(), EmitError> {
        let name = match op {
            crate::core::CoreBinOp::Lsl => "ml8_shl32",
            crate::core::CoreBinOp::Lsr => "ml8_shr32",
            crate::core::CoreBinOp::Asr => "ml8_sar32",
            _ => return Err(EmitError::internal("internal: not a shift op")),
        };
        self.comment(&format!("{name}(a32, count) -> ladder — 32-bit shift assembled from both words"));
        // Locals: c@1, tmp@2, m@3, rmsw@4, rlsw@5; params a_m@6, a_l@7, cnt@8.
        self.begin_routine(name, 5, 3, false);
        let a_m = self.rparam(0);
        let a_l = self.rparam(1);
        let cnt = self.rparam(2);
        // c = [cnt].
        self.load_slot(cnt);
        self.store_ft_slot(1);
        // c == 0 → result = a.
        self.load_slot(1);
        self.il(1, "\ttst\tft");
        let l_nz = self.fresh();
        self.jump(Jump::Jcc("ne".into(), l_nz.clone()));
        self.build_ladder(a_m, a_l);
        let l_ret = self.fresh();
        self.jump(Jump::J(l_ret.clone()));
        self.label(l_nz);
        // c < 16?
        self.load_slot(1);
        self.il(4, "\tld\tbc,$0010");
        self.il(1, "\tcmp\tft,bc");
        let l_low = self.fresh();
        let l_six = self.fresh();
        self.jump(Jump::Jcc("ltu".into(), l_low.clone()));
        self.jump(Jump::Jcc("eq".into(), l_six.clone()));
        // -- c > 16: s = c − 16 in B --
        self.il(2, "\tpick\tde,1");
        self.il(1, "\tld\tt,e");
        self.il(2, "\tsub\tt,16");
        self.il(1, "\tld\tb,t");
        match op {
            crate::core::CoreBinOp::Lsl => {
                // rmsw = a_l << s; rlsw = 0.
                self.il(2, format!("\tpick\tde,{}", a_l));
                self.il(1, "\tld\tft,de");
                self.il(1, "\tls\tft,b");
                self.store_ft_slot(4);
                self.il(4, "\tld\tft,$0000");
                self.store_ft_slot(5);
            }
            crate::core::CoreBinOp::Lsr => {
                // rlsw = a_m >> s; rmsw = 0.
                self.il(2, format!("\tpick\tde,{}", a_m));
                self.il(1, "\tld\tft,de");
                self.il(1, "\trs\tft,b");
                self.store_ft_slot(5);
                self.il(4, "\tld\tft,$0000");
                self.store_ft_slot(4);
            }
            _ => {
                // rlsw = a_m >>>s s; rmsw = sign fill.
                self.il(2, format!("\tpick\tde,{}", a_m));
                self.il(1, "\tld\tft,de");
                self.il(1, "\trsa\tft,b");
                self.store_ft_slot(5);
                self.emit_sign_fill(a_m, 4);
            }
        }
        let l_cases_end = self.fresh();
        self.jump(Jump::J(l_cases_end.clone()));
        // -- c == 16 --
        self.label(l_six);
        match op {
            crate::core::CoreBinOp::Lsl => {
                // rmsw = a_l; rlsw = 0.
                self.il(2, format!("\tpick\tde,{}", a_l));
                self.il(1, "\tld\tft,de");
                self.store_ft_slot(4);
                self.il(4, "\tld\tft,$0000");
                self.store_ft_slot(5);
            }
            crate::core::CoreBinOp::Lsr => {
                // rmsw = 0; rlsw = a_m.
                self.il(4, "\tld\tft,$0000");
                self.store_ft_slot(4);
                self.il(2, format!("\tpick\tde,{}", a_m));
                self.il(1, "\tld\tft,de");
                self.store_ft_slot(5);
            }
            _ => {
                // rmsw = sign fill; rlsw = a_m.
                self.emit_sign_fill(a_m, 4);
                self.il(2, format!("\tpick\tde,{}", a_m));
                self.il(1, "\tld\tft,de");
                self.store_ft_slot(5);
            }
        }
        self.jump(Jump::J(l_cases_end.clone()));
        // -- 0 < c < 16: B = c, D = 16 − c --
        self.label(l_low);
        self.il(2, "\tpick\tde,1");
        self.il(1, "\tld\tt,e");
        self.il(1, "\tld\tb,t"); // B = c
        self.il(2, "\tpick\tde,1");
        self.il(1, "\tld\tt,e");
        self.il(1, "\tneg\tt");
        self.il(2, "\tadd\tt,16");
        self.il(1, "\tld\td,t"); // D = 16 − c
        match op {
            crate::core::CoreBinOp::Lsl => {
                // m = a_m << c.
                self.il(2, format!("\tpick\tde,{}", a_m));
                self.il(1, "\tld\tft,de");
                self.il(1, "\tls\tft,b");
                self.store_ft_slot(3);
                // tmp = a_l >> (16−c).
                self.il(2, format!("\tpick\tde,{}", a_l));
                self.il(1, "\tld\tft,de");
                self.il(1, "\trs\tft,d");
                self.store_ft_slot(2);
                // rmsw = m | tmp (FT = m, BC = tmp).
                self.il(2, "\tpick\tde,2");
                self.il(1, "\tld\tft,de");
                self.il(1, "\tld\tbc,ft");
                self.il(2, "\tpick\tde,3");
                self.il(1, "\tld\tft,de");
                self.emit_or_idiom("or");
                self.store_ft_slot(4);
                // rlsw = a_l << c.
                self.il(2, format!("\tpick\tde,{}", a_l));
                self.il(1, "\tld\tft,de");
                self.il(1, "\tls\tft,b");
                self.store_ft_slot(5);
            }
            crate::core::CoreBinOp::Lsr => {
                // rmsw = a_m >> c (logical).
                self.il(2, format!("\tpick\tde,{}", a_m));
                self.il(1, "\tld\tft,de");
                self.il(1, "\trs\tft,b");
                self.store_ft_slot(4);
                // tmp = a_l >> (16−c).
                self.il(2, format!("\tpick\tde,{}", a_l));
                self.il(1, "\tld\tft,de");
                self.il(1, "\trs\tft,d");
                self.store_ft_slot(2);
                // rlsw = tmp | (a_m << (16−c)): BC = tmp, FT = part2.
                self.il(2, "\tpick\tde,2");
                self.il(1, "\tld\tft,de");
                self.il(1, "\tld\tbc,ft");
                self.il(2, format!("\tpick\tde,{}", a_m));
                self.il(1, "\tld\tft,de");
                self.il(1, "\tls\tft,d");
                self.emit_or_idiom("or");
                self.store_ft_slot(5);
            }
            _ => {
                // rmsw = a_m >>>s c (arithmetic — the sign survives).
                self.il(2, format!("\tpick\tde,{}", a_m));
                self.il(1, "\tld\tft,de");
                self.il(1, "\trsa\tft,b");
                self.store_ft_slot(4);
                // tmp = a_l >> (16−c).
                self.il(2, format!("\tpick\tde,{}", a_l));
                self.il(1, "\tld\tft,de");
                self.il(1, "\trs\tft,d");
                self.store_ft_slot(2);
                // rlsw = tmp | (a_m << (16−c)).
                self.il(2, "\tpick\tde,2");
                self.il(1, "\tld\tft,de");
                self.il(1, "\tld\tbc,ft");
                self.il(2, format!("\tpick\tde,{}", a_m));
                self.il(1, "\tld\tft,de");
                self.il(1, "\tls\tft,d");
                self.emit_or_idiom("or");
                self.store_ft_slot(5);
            }
        }
        self.label(l_cases_end);
        // Result ladder: MSW = rmsw@4, LSW = rlsw@5.
        self.build_ladder(4, 5);
        // The c == 0 fast path (result = a, already laddered) jumps here.
        self.label(l_ret);
        self.end_routine();
        Ok(())
    }

    fn emit_or_idiom(&mut self, mnem: &str) {
        self.il(2, format!("\t{mnem}\tt,c"));
        self.il(1, "\texg\tf,t");
        self.il(2, format!("\t{mnem}\tt,b"));
        self.il(1, "\texg\tf,t");
    }

    fn emit_sign_fill(&mut self, a_m: u16, dst: u16) {
        self.il(2, format!("\tpick\tde,{}", a_m));
        self.il(1, "\tld\tft,de");
        self.il(1, "\tld\tt,f");
        self.il(2, "\tand\tt,$80");
        self.il(2, "\tcmp\tt,$00");
        self.il(4, "\tld\tft,$0000");
        let l_neg = self.fresh();
        self.jump(Jump::Jcc("ne".into(), l_neg.clone()));
        self.store_ft_slot(dst);
        let j = self.fresh();
        self.jump(Jump::J(j.clone()));
        self.label(l_neg);
        self.il(4, "\tld\tft,$ffff");
        self.store_ft_slot(dst);
        self.label(j);
    }
}

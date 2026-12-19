use crate::emit::buf::Jump;
use crate::emit::EmitError;
use crate::emit::Emitter;

impl<'p> Emitter<'p> {
    // -- eqseq / ordstr ----------------------------------------------------------------

    /// ml8_eqseq(pa, pb, n) -> bool T — the unsigned-byte content loop
    /// (iterative; the caller checked the lengths).
    pub(super) fn emit_eqseq(&mut self) -> Result<(), EmitError> {
        self.comment("ml8_eqseq(pa, pb, n) -> bool — iterative byte-content equality");
        // Locals: i@1; params pa@2, pb@3, n@4.
        self.begin_routine("ml8_eqseq", 1, 3, false);
        let pa = self.rparam(0);
        let pb = self.rparam(1);
        let pn = self.rparam(2);
        self.il(4, "\tld\tft,$0000");
        self.store_ft_slot(1); // i = 0
        let l_loop = self.fresh();
        let l_true = self.fresh();
        let l_false = self.fresh();
        self.label(l_loop.clone());
        // i == n → all bytes equal → true.
        self.il(2, "\tpick\tde,1");
        self.il(1, "\tld\tft,de");
        self.il(1, "\tld\tbc,ft");
        self.load_slot(pn);
        self.il(1, "\tcmp\tft,bc");
        self.jump(Jump::Jcc("eq".into(), l_true.clone()));
        // byte_a = [pa + 6 + i] → C.
        self.il(2, "\tpick\tde,1");
        self.il(1, "\tld\tft,de");
        self.il(1, "\tld\tbc,ft"); // BC = i
        self.il(2, format!("\tpick\tde,{}", pa));
        self.il(1, "\tld\tft,de");
        self.il(2, "\tadd\tft,6");
        self.il(2, "\tadd\tft,bc");
        self.il(1, "\tld\tt,(ft)");
        self.il(1, "\tld\tc,t");
        // byte_b = [pb + 6 + i] → T; compare. NOTE: this side's address
        // must NOT ride BC — `ld bc,ft` (BC = i) would clobber C, which
        // carries byte_a down from the side above, and every comparison
        // then tested byte_b against the loop counter instead (M4 runtime
        // escalation: ("abc" = "abc") came out false; only the empty
        // string — which never reaches this code — compared equal). i
        // rides DE instead: pick loads it directly and ADD R16,R16 takes
        // DE as well as BC.
        self.il(2, format!("\tpick\tde,{}", pb));
        self.il(1, "\tld\tft,de");
        self.il(2, "\tadd\tft,6");
        self.il(2, "\tpick\tde,1");
        self.il(2, "\tadd\tft,de");
        self.il(1, "\tld\tt,(ft)");
        self.il(1, "\tcmp\tt,c");
        self.jump(Jump::Jcc("ne".into(), l_false.clone()));
        // i += 1.
        self.il(2, "\tpick\tde,1");
        self.il(1, "\tld\tft,de");
        self.il(2, "\tadd\tft,1");
        self.store_ft_slot(1);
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

    /// ml8_ordstr(pa, pb) -> i8 (−1/0/1) — unsigned-byte lexicographic
    /// ordering (iterative; on a common prefix the shorter string is lesser).
    pub(super) fn emit_ordstr(&mut self) -> Result<(), EmitError> {
        self.comment("ml8_ordstr(pa, pb) -> i8 — unsigned-byte lexicographic order (−1/0/1)");
        // Locals: i@1, n@2, la@3, lb@4; params pa@5, pb@6.
        self.begin_routine("ml8_ordstr", 4, 2, false);
        let pa = self.rparam(0);
        let pb = self.rparam(1);
        // n = min(la, lb). BOTH hazards the old shape carried are gone here
        // (M5 review C-2, root-caused): (1) the general-pair borrow load
        // (`load_word_ft`: `exg ft,bc` + stepped loads) CLOBBERS BC — the old
        // shape staged BC = la and then re-loaded lb through the borrow, so
        // `cmp ft,bc` compared lb against a stale block pointer (>= $4000):
        // the compare ALWAYS borrowed, j/ltu was taken on every input, and
        // every common-prefix finish returned +1 (compare(x,x) = +1!). The
        // lengths now ride slots la@3/lb@4 and BC is staged from la with
        // T-only writes AFTER lb is parked, with FT = lb loaded last via
        // pick/ld-ft (which never touch BC). (2) `cmp` writes its flags into
        // F — the high half of FT — so the l_b_lt path reloads lb from its
        // slot before storing it as n (the old shape parked
        // (flags<<8)|lb_lo, corrupting every lb < la min).
        self.load_at_off(pa, 4); // FT = la
        self.store_ft_slot(3); // la@3
        self.load_at_off(pb, 4); // FT = lb
        self.store_ft_slot(4); // lb@4
        // BC = la (DE→T dance; the T writes clobber FT's low byte — dead here).
        // D/E hold la's HIGH/LOW byte; B/C are BC's HIGH/LOW — high goes to B,
        // low to C (swapping the pair would multiply la by 256 and make every
        // compare borrow: M5 review C-2, caught by the line-faithful sim).
        self.il(2, "\tpick\tde,3");
        self.il(1, "\tld\tt,d");
        self.il(1, "\tld\tb,t");
        self.il(1, "\tld\tt,e");
        self.il(1, "\tld\tc,t");
        // FT = lb — pick/ld-ft leave BC untouched.
        self.il(2, "\tpick\tde,4");
        self.il(1, "\tld\tft,de");
        self.il(1, "\tcmp\tft,bc"); // flags[lb − la] — a true length compare
        // lb < la → n = lb; else n = la.
        let l_b_lt = self.fresh();
        self.jump(Jump::Jcc("ltu".into(), l_b_lt.clone()));
        self.il(1, "\tld\tft,bc"); // n = la (BC still holds la — cmp writes F only)
        self.store_ft_slot(2);
        let l_have_n = self.fresh();
        self.jump(Jump::J(l_have_n.clone()));
        self.label(l_b_lt);
        // The CMP left its flags in F, not lb's high byte: reload lb from
        // its slot before storing (FT here is (flags<<8)|lb_lo).
        self.il(2, "\tpick\tde,4");
        self.il(1, "\tld\tft,de"); // FT = lb, fresh
        self.store_ft_slot(2);
        self.label(l_have_n);
        // i = 0.
        self.il(4, "\tld\tft,$0000");
        self.store_ft_slot(1);
        let l_loop = self.fresh();
        let l_end = self.fresh();
        self.label(l_loop.clone());
        // i == n → common prefix: decide by the lengths.
        self.il(2, "\tpick\tde,1");
        self.il(1, "\tld\tft,de");
        self.il(1, "\tld\tbc,ft");
        self.load_slot(2);
        self.il(1, "\tcmp\tft,bc");
        let l_final = self.fresh();
        self.jump(Jump::Jcc("eq".into(), l_final.clone()));
        // byte_a = [pa+6+i] → C.
        self.il(2, "\tpick\tde,1");
        self.il(1, "\tld\tft,de");
        self.il(1, "\tld\tbc,ft");
        self.il(2, format!("\tpick\tde,{}", pa));
        self.il(1, "\tld\tft,de");
        self.il(2, "\tadd\tft,6");
        self.il(2, "\tadd\tft,bc");
        self.il(1, "\tld\tt,(ft)");
        self.il(1, "\tld\tc,t");
        // byte_b = [pb+6+i] → T; the first DIFFERING pair decides — equal
        // bytes advance i and continue the loop (the old shape had no
        // equal path at all: every comparison terminated on the first pair).
        // Addressing rides DE, never BC: `ld bc,ft` would clobber C, which
        // carries byte_a down from the side above (the same collision that
        // broke ml8_eqseq — M4 runtime escalation). cmp t,c gives the
        // flags of byte_b − byte_a.
        self.il(2, format!("\tpick\tde,{}", pb));
        self.il(1, "\tld\tft,de");
        self.il(2, "\tadd\tft,6");
        self.il(2, "\tpick\tde,1");
        self.il(2, "\tadd\tft,de");
        self.il(1, "\tld\tt,(ft)");
        self.il(1, "\tcmp\tt,c"); // flags[byte_b − byte_a]
        let l_eq = self.fresh();
        self.jump(Jump::Jcc("eq".into(), l_eq.clone()));
        let l_plus = self.fresh();
        self.jump(Jump::Jcc("ltu".into(), l_plus.clone())); // byte_b < byte_a → a > b → +1
        self.il(2, "\tld\tt,$ff"); // byte_b > byte_a → a < b → −1
        self.jump(Jump::J(l_end.clone()));
        self.label(l_plus);
        self.il(2, "\tld\tt,$01");
        self.jump(Jump::J(l_end.clone()));
        self.label(l_eq);
        // i += 1; loop.
        self.il(2, "\tpick\tde,1");
        self.il(1, "\tld\tft,de");
        self.il(2, "\tadd\tft,1");
        self.store_ft_slot(1);
        self.jump(Jump::J(l_loop.clone()));
        // Common prefix: the shorter string is lesser. la@3/lb@4 still hold
        // the lengths (the byte loop only wrote slot 1 and read slot 2), so
        // stage them with the same BC-safe shape as the min computation — the
        // old shape re-loaded through the BC-clobbering borrow and compared
        // lb against a pointer (M5 review C-2).
        self.label(l_final);
        self.il(2, "\tpick\tde,3");
        self.il(1, "\tld\tt,d");
        self.il(1, "\tld\tb,t");
        self.il(1, "\tld\tt,e");
        self.il(1, "\tld\tc,t"); // BC = la (high→B, low→C)
        self.il(2, "\tpick\tde,4");
        self.il(1, "\tld\tft,de"); // FT = lb
        self.il(1, "\tcmp\tft,bc"); // flags[lb − la]
        let l_fin_less = self.fresh();
        let l_fin_gt = self.fresh();
        // flags are those of lb − la: lb > la → a is the shorter prefix →
        // a < b → −1; lb < la → a > b → +1. (The old shape had the two
        // conditions swapped — M4 runtime escalation audit.)
        self.jump(Jump::Jcc("gtu".into(), l_fin_less.clone())); // lb > la → −1
        self.jump(Jump::Jcc("ltu".into(), l_fin_gt.clone())); // lb < la → +1
        self.il(2, "\tld\tt,$00"); // equal lengths, common prefix → equal
        self.jump(Jump::J(l_end.clone()));
        self.label(l_fin_less);
        self.il(2, "\tld\tt,$ff");
        self.jump(Jump::J(l_end.clone()));
        self.label(l_fin_gt);
        self.il(2, "\tld\tt,$01");
        self.label(l_end);
        self.end_routine();
        Ok(())
    }
}

use crate::emit::layout::Family;
use crate::emit::buf::Jump;
use crate::emit::EmitError;
use crate::emit::Emitter;

impl<'p> Emitter<'p> {
    // -- retain ----------------------------------------------------------------------

    pub(super) fn emit_retain_primitive(&mut self) -> Result<(), EmitError> {
        self.comment("ml8_retain(ptr) — rc += 1; a no-op while rc == 0 (static data)");
        self.begin_routine("ml8_retain", 0, 1, false);
        let p = self.rparam(0);
        self.il(2, format!("\tpick\tde,{}", p));
        self.il(4, "\tld\tft,(de)");
        self.il(1, "\ttst\tft");
        let l_epi = self.fresh();
        self.jump(Jump::Jcc("eq".into(), l_epi.clone()));
        // TST wrote its flags into F — the high half of FT — so FT is no
        // longer rc. Reload before the increment (M5 review M-1: an rc of
        // 256+ stored back as (flags<<8)|rc_lo + 1, silently collapsing the
        // count; the reload keeps every width correct). DE still holds ptr.
        self.il(4, "\tld\tft,(de)");
        self.il(2, "\tadd\tft,1");
        self.il(4, "\tld\t(de),ft");
        self.label(l_epi);
        self.il(1, "\tpop\tde");
        self.il(1, "\tj\t(hl)");
        self.ctx = None;
        self.blank();
        Ok(())
    }

    // -- drain -------------------------------------------------------------------------

    /// ml8_drain: the iterative sweep. Repeats passes until every family
    /// worklist is empty; each block pops, its family destructor runs (the
    /// closure family dispatches on the record's `code` field), and the
    /// destructor consumes the block. Children threaded during a destructor
    /// are picked up by later passes — nothing recurses over data depth.
    pub(super) fn emit_drain(&mut self) -> Result<(), EmitError> {
        self.comment("ml8_drain — iterative worklist sweep (per-type heads; see the emit module docs)");
        self.begin_routine("ml8_drain", 0, 0, true);
        let l_pass = self.fresh();
        self.label(l_pass.clone());
        self.il(4, "\tld\tbc,ml8_drain_any");
        self.il(4, "\tld\tft,$0000");
        self.il(4, "\tld\t(bc),ft");
        let families = self.needs.families.clone();
        for fam in &families {
            let wl = self.family_wl_label(fam);
            let li = self.fresh();
            let ln = self.fresh();
            self.label(li.clone());
            self.il(4, format!("\tld\tbc,{wl}"));
            self.il(4, "\tld\tft,(bc)");
            self.il(1, "\ttst\tft");
            self.jump(Jump::Jcc("eq".into(), ln.clone()));
            // TST is a CMP against zero and CMP leaves its flags in F — the
            // test DESTROYS FT's high byte. The block pointer must survive
            // the test, so reload it from the (not-yet-advanced) head. The
            // old shape exg'd the mangled word into DE: every popped block
            // pointer became (flags<<8)|lo, the sweep chased garbage links
            // and never terminated (M4 runtime escalation; caught by
            // single-stepping the pop with per-step register dumps).
            self.il(4, "\tld\tft,(bc)");
            self.il(1, "\texg\tft,de"); // DE = b
            self.il(4, "\tld\tft,(de)"); // FT = [b] = next
            self.il(4, "\tld\t(bc),ft"); // wl = next
            // any = 1
            self.il(4, "\tld\tbc,ml8_drain_any");
            self.il(4, "\tld\tft,$0001");
            self.il(4, "\tld\t(bc),ft");
            if matches!(fam, Family::Cl) {
                // Closure records: dispatch on the code field. K7: the match
                // branch INVERTS — a mismatch skips past this destructor
                // (`j/ne` over the `jal`), and a match runs it and leaves the
                // chain. The old shape labelled the destructor's fallthrough
                // as the hit target, so EVERY record ran EVERY closure
                // destructor. K5: the code word loads through the borrow.
                // M5 review C-1: the code word is reloaded BEFORE EVERY
                // comparison. `cmp` writes its flags into F — the high half of
                // FT — so the old shape (load the code once, then one `cmp`
                // per entry) left every entry after the first comparing
                // (flags<<8)|code_lo against the label: no later code ever
                // matched, the record fell through the whole chain without
                // running its destructor, and the pushed arg cell leaked (the
                // DE ring drifted — the root cause of the escalated
                // "defect B" shape-dependent corruption). DE keeps the live
                // block pointer throughout: the record stays intact until its
                // destructor consumes it.
                self.il(1, "\tpush\tde"); // the arg cell = the record
                let codes = self.needs.cl_codes.clone();
                let l_chain = self.fresh();
                for &fid in &codes {
                    let code_label = self.fn_at(fid).label.clone();
                    let l_next = self.fresh();
                    self.il(1, "\tld\tft,de"); // reload the record pointer (DE intact)
                    self.il(2, "\tadd\tft,4");
                    self.load_word_ft(); // FT = code (the borrow leaves BC dead)
                    self.il(4, format!("\tld\tbc,{code_label}"));
                    self.il(1, "\tcmp\tft,bc");
                    self.jump(Jump::Jcc("ne".into(), l_next.clone()));
                    let dtor = format!("ml8_dtor_cl{}", fid);
                    self.il(5, format!("\tjal\t{dtor}"));
                    self.jump(Jump::J(l_chain.clone()));
                    self.label(l_next);
                }
                self.label(l_chain);
                self.jump(Jump::J(li.clone()));
                self.label(ln);
            } else {
                let dtor = self.family_dtor_label(fam);
                self.il(1, "\tpush\tde"); // the arg cell = the block
                self.il(5, format!("\tjal\t{dtor}"));
                self.jump(Jump::J(li.clone()));
                self.label(ln);
            }
        }
        // Repeat while any block was processed.
        self.il(4, "\tld\tbc,ml8_drain_any");
        self.il(4, "\tld\tft,(bc)");
        self.il(1, "\ttst\tft");
        self.jump(Jump::Jcc("ne".into(), l_pass.clone()));
        self.end_routine();
        Ok(())
    }
}

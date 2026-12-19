use crate::emit::buf::Jump;
use crate::emit::EmitError;
use crate::emit::Emitter;

impl<'p> Emitter<'p> {
    // -- allocator -----------------------------------------------------------------

    /// ml8_free(ptr) and ml8_alloc(size32) -> ptr (brief §3.3 — the pinned
    /// allocator design: first-fit free list with splitting, bump fallback,
    /// overflow-safe arithmetic, OOM trap, no coalescing).
    pub(super) fn emit_allocator(&mut self) -> Result<(), EmitError> {
        self.needs.trap_oom = true;
        // ---- ml8_free ----
        self.comment("ml8_free(ptr) — overlay rc with the free-head, push onto the free list");
        self.begin_routine("ml8_free", 0, 1, false);
        let p = self.rparam(0);
        self.emit_free_inline(p);
        self.end_routine();

        // ---- ml8_alloc ----
        self.comment("ml8_alloc(size32) -> ptr — first-fit free list, then bump; OOM on exhaustion/oversize");
        // Reserved locals: sb, sp, ssz, sn, srem, srest, sbump, send, stot = 9.
        self.begin_routine("ml8_alloc", 9, 2, false);
        let p_msw = self.rparam(0);
        let p_lsw = self.rparam(1);
        let sb = 1u16;
        let sp = 2u16;
        let ssz = 3u16;
        let sn = 4u16;
        let srem = 5u16;
        let srest = 6u16;
        let sbump = 7u16;
        let send = 8u16;
        let stot = 9u16;

        // Ceiling: size ≤ 65,531 (header + payload must not wrap the window).
        // K2: the MSW check is CONDITIONAL — `j/ne` traps only an oversize
        // request (MSW ≠ 0, i.e. size > 65,535); the old unconditional jump
        // trapped every allocation.
        self.load_slot(p_msw);
        self.il(1, "\ttst\tft");
        self.jump(Jump::Jcc("ne".into(), "ml8_trap_oom".into()));
        self.load_slot(p_lsw);
        self.il(4, "\tld\tbc,$fffb");
        self.il(1, "\tcmp\tft,bc");
        self.jump(Jump::Jcc("gtu".into(), "ml8_trap_oom".into()));
        // total = 4 + size_lsw.
        self.load_slot(p_lsw);
        self.il(2, "\tadd\tft,4");
        self.store_ft_slot(stot);

        // First-fit walk: b = free_head; pred = 0.
        self.il(4, "\tld\tbc,ml8_free_head");
        self.il(4, "\tld\tft,(bc)");
        self.store_ft_slot(sb);
        self.il(4, "\tld\tft,$0000");
        self.store_ft_slot(sp);
        let l_walk = self.fresh();
        let l_bump = self.fresh();
        self.label(l_walk.clone());
        self.load_slot(sb);
        self.il(1, "\ttst\tft");
        self.jump(Jump::Jcc("eq".into(), l_bump.clone()));
        // ssz = [b+2..3]  (K5: general-pair borrow load)
        self.il(2, format!("\tpick\tde,{}", sb));
        self.il(1, "\tld\tft,de");
        self.il(2, "\tadd\tft,2");
        self.load_word_ft();
        self.store_ft_slot(ssz);
        // sz < size_lsw → advance to the next free block.
        self.il(2, format!("\tpick\tde,{}", p_lsw));
        self.il(1, "\tld\tft,de");
        self.il(1, "\tld\tbc,ft");
        self.load_slot(ssz);
        self.il(1, "\tcmp\tft,bc");
        let l_next = self.fresh();
        let l_found = self.fresh();
        self.jump(Jump::Jcc("ltu".into(), l_next.clone()));
        self.jump(Jump::J(l_found.clone()));
        self.label(l_next);
        // pred = b; b = [b] (the next-free link threads the rc field).
        // K5: general-pair borrow load.
        self.load_slot(sb);
        self.store_ft_slot(sp);
        self.il(2, format!("\tpick\tde,{}", sb));
        self.il(1, "\tld\tft,de");
        self.load_word_ft();
        self.store_ft_slot(sb);
        self.jump(Jump::J(l_walk.clone()));
        self.label(l_found);
        // -- found: unlink b --
        // sn = [b+0..1]  (K5: general-pair borrow load)
        self.il(2, format!("\tpick\tde,{}", sb));
        self.il(1, "\tld\tft,de");
        self.load_word_ft();
        self.store_ft_slot(sn);
        // if pred == 0: free_head = sn else [pred] = sn
        self.load_slot(sp);
        self.il(1, "\ttst\tft");
        let l_haspred = self.fresh();
        self.jump(Jump::Jcc("ne".into(), l_haspred.clone()));
        self.load_slot(sn);
        self.il(4, "\tld\tbc,ml8_free_head");
        self.il(4, "\tld\t(bc),ft");
        let l_unlinked = self.fresh();
        self.jump(Jump::J(l_unlinked.clone()));
        self.label(l_haspred);
        self.load_slot(sn); // FT = sn
        self.il(2, format!("\tpick\tde,{}", sp)); // DE = pred
        self.il(4, "\tld\t(de),ft");
        self.label(l_unlinked);
        // srem = ssz − size_lsw (the remainder's TOTAL bytes: header +
        // payload — the free block keeps its {rc, size} header, so the
        // payload semantics stored below subtract the 4 header bytes, K8).
        self.il(2, format!("\tpick\tde,{}", p_lsw));
        self.il(1, "\tld\tft,de");
        self.il(1, "\tld\tbc,ft");
        self.load_slot(ssz);
        self.il(2, "\tsub\tft,bc");
        self.store_ft_slot(srem);
        // split iff srem >= 5 (a 4-byte header + ≥1 payload byte — the same
        // bound read in payload semantics: remainder payload = srem − 4 ≥ 1)
        self.il(4, "\tld\tbc,$0005");
        self.load_slot(srem);
        self.il(1, "\tcmp\tft,bc");
        let l_whole = self.fresh();
        self.jump(Jump::Jcc("ltu".into(), l_whole.clone()));
        // -- split --
        // [b+2..3] = size_lsw (the allocated block's size)
        self.il(2, format!("\tpick\tde,{}", p_lsw));
        self.il(1, "\tld\tft,de");
        self.il(2, format!("\tpick\tde,{}", sb));
        self.il(2, "\tadd\tde,2");
        self.il(4, "\tld\t(de),ft");
        // srest = b + 4 + size_lsw
        self.il(2, format!("\tpick\tde,{}", p_lsw));
        self.il(1, "\tld\tft,de");
        self.il(1, "\tld\tbc,ft");
        self.il(2, format!("\tpick\tde,{}", sb));
        self.il(1, "\tld\tft,de");
        self.il(2, "\tadd\tft,4");
        self.il(2, "\tadd\tft,bc");
        self.store_ft_slot(srest);
        // [srest+2..3] = the remainder's PAYLOAD size (K8: srem − 4 — the
        // old code stored srem itself, over-claiming the header bytes; a
        // later split of this block would then write past its end).
        self.load_slot(srem);
        self.il(2, "\tsub\tft,4");
        self.il(2, format!("\tpick\tde,{}", srest));
        self.il(2, "\tadd\tde,2");
        self.il(4, "\tld\t(de),ft");
        // [srest+0..1] = sn (the remainder inherits b's next-free link)
        self.load_slot(sn);
        self.il(2, format!("\tpick\tde,{}", srest));
        self.il(4, "\tld\t(de),ft");
        // Splice the remainder at the FOUND position (F-2 / M5.1): the
        // unlink above removed b from the list, so the remainder takes b's
        // place — [pred] = srest when pred ≠ 0, and free_head = srest only
        // when pred == 0. The old unconditional `free_head = srest`
        // re-anchored the head on every split, orphaning the whole
        // head..pred prefix whenever the match was not the list head (a
        // permanent leak — first-fit/premature-OOM class under pressure).
        self.load_slot(sp); // FT = pred
        self.il(1, "\ttst\tft");
        let l_haspred2 = self.fresh();
        self.jump(Jump::Jcc("ne".into(), l_haspred2.clone()));
        // pred == 0: free_head = srest
        self.il(2, format!("\tpick\tde,{}", srest));
        self.il(1, "\tld\tft,de");
        self.il(4, "\tld\tbc,ml8_free_head");
        self.il(4, "\tld\t(bc),ft");
        let l_spliced = self.fresh();
        self.jump(Jump::J(l_spliced.clone()));
        self.label(l_haspred2);
        // pred ≠ 0: [pred] = srest
        self.load_slot(srest); // FT = srest
        self.il(2, format!("\tpick\tde,{}", sp)); // DE = pred
        self.il(4, "\tld\t(de),ft");
        self.label(l_spliced);
        // [b+0..1] = 1 (rc)
        self.il(4, "\tld\tft,$0001");
        self.il(2, format!("\tpick\tde,{}", sb));
        self.il(4, "\tld\t(de),ft");
        self.load_slot(sb);
        let l_epi = self.fresh();
        self.jump(Jump::J(l_epi.clone()));
        self.label(l_whole);
        // -- whole block: [b+0..1] = 1 --
        self.il(4, "\tld\tft,$0001");
        self.il(2, format!("\tpick\tde,{}", sb));
        self.il(4, "\tld\t(de),ft");
        self.load_slot(sb);
        self.jump(Jump::J(l_epi.clone()));
        // -- bump path --
        self.label(l_bump);
        self.il(4, "\tld\tbc,ml8_heap_bump");
        self.il(4, "\tld\tft,(bc)");
        self.store_ft_slot(sbump);
        // send = sbump + stot (may wrap — checked)
        self.il(2, format!("\tpick\tde,{}", stot));
        self.il(1, "\tld\tft,de");
        self.il(1, "\tld\tbc,ft");
        self.load_slot(sbump);
        self.il(2, "\tadd\tft,bc");
        self.store_ft_slot(send);
        // wrap check: send < sbump → OOM
        self.load_slot(sbump);
        self.il(1, "\tld\tbc,ft");
        self.load_slot(send);
        self.il(1, "\tcmp\tft,bc");
        self.jump(Jump::Jcc("ltu".into(), "ml8_trap_oom".into()));
        // limit check: send > limit → OOM
        self.il(4, "\tld\tde,ml8_heap_limit");
        self.il(4, "\tld\tft,(de)");
        self.il(1, "\tld\tbc,ft");
        self.load_slot(send);
        self.il(1, "\tcmp\tft,bc");
        self.jump(Jump::Jcc("gtu".into(), "ml8_trap_oom".into()));
        // [ml8_heap_bump] = send
        self.il(4, "\tld\tbc,ml8_heap_bump");
        self.load_slot(send);
        self.il(4, "\tld\t(bc),ft");
        // [sbump+0..1] = 1; [sbump+2..3] = size_lsw
        self.il(4, "\tld\tft,$0001");
        self.il(2, format!("\tpick\tde,{}", sbump));
        self.il(4, "\tld\t(de),ft");
        self.il(2, format!("\tpick\tde,{}", p_lsw));
        self.il(1, "\tld\tft,de");
        self.il(2, format!("\tpick\tde,{}", sbump));
        self.il(2, "\tadd\tde,2");
        self.il(4, "\tld\t(de),ft");
        self.load_slot(sbump);
        // -- epilogue (result in FT; k = 9 + 2 = 11 → the LCR path parks it) --
        self.label(l_epi);
        self.il(1, "\tpush\tft");
        self.il(2, "\tld\tc,2");
        self.il(1, "\tlcr\tt,(c)");
        self.il(2, "\tadd\tt,11");
        self.il(1, "\tlcr\t(c),t");
        self.il(1, "\tpop\tft");
        self.il(1, "\tj\t(hl)");
        self.ctx = None;
        self.blank();
        Ok(())
    }
}

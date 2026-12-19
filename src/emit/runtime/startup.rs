use crate::core::CoreType;

use crate::emit::frame::{fmt16, VRef};
use crate::emit::layout::ValueClass;
use crate::emit::buf::Jump;
use crate::emit::EmitError;
use crate::emit::Emitter;

/// The reserved vector page ($0040-$00FF): inert under the kernel (SYS
/// switches to the kernel MMU config; the program runs `di`), the landing
/// zone for simulator shims in headless runs.
const VECTOR_PAGE_START: u32 = 0x0040;
const VECTOR_PAGE_SIZE: u32 = 0xC0;

/// Trap messages — the exact fixed strings (brief §3.4).
pub(super) const MSG_OOM: &[u8] = b"ml8: out of memory\n";
pub(super) const MSG_DIV: &[u8] = b"ml8: division by zero\n";
pub(super) const MSG_SYS: &[u8] = b"ml8: invalid syscall\n";

impl<'p> Emitter<'p> {
    // =========================================================================
    // Startup / exit / traps
    // =========================================================================

    /// Emit the entry block + startup: the vector reservation, the SP
    /// snapshots, the control-word initialisation, the top-level
    /// initialisers (source order), the `main` call and the exit path.
    /// The entry stub: `Entry::` at $0000 (xlink: the entry must be the first
    /// location of the first section — the kernel reti's to $0000), then the
    /// jump to the startup body and the reserved interrupt-vector page. Emitted
    /// FIRST (before anything else) so the layout constraint holds; the
    /// startup body itself is emitted after the needs collection completes
    /// (it zeroes every worklist head).
    pub(crate) fn emit_entry_stub(&mut self) {
        self.code.comment("Entry — first location of the first section ($0000): the kernel reti's here");
        self.label("Entry::");
        // di: the client space owns $0000-$003F as interrupt vectors and the
        // program never services interrupts (the demo programs do the same).
        self.il(1, "\tdi");
        self.il(5, "\tjal\tml8_start");
        // Pad to the reserved vector page, then reserve $0040-$00FF.
        let used: u32 = 1 + 5; // di + jal (LD HL,label / JAL (HL))
        let pad = VECTOR_PAGE_START - used;
        if pad > 0 {
            self.il(pad as usize, format!("\tDS\t{pad}\t; pad to the reserved vector page"));
        }
        self.il(VECTOR_PAGE_SIZE as usize, "\tDS\t192\t; reserved interrupt-vector page (inert under the kernel)");
        self.blank();
    }

    /// The startup body (`ml8_start`): SP snapshots → heap control words →
    /// worklist heads + drain flags (every family is known by now) →
    /// `jal ml8_init_run` → the main call → the exit path + SP restore.
    pub(crate) fn emit_startup_body(&mut self) -> Result<(), EmitError> {
        self.label("ml8_start");
        self.comment("startup — every control word is initialised BEFORE any allocation or release");

        // -- SP snapshots (LCR on indices 0-3) --------------------------------
        for (idx, name) in [(0u8, "ft"), (1, "bc"), (2, "de"), (3, "hl")] {
            self.il(2, format!("\tld\tc,{}", idx));
            self.il(1, "\tlcr\tt,(c)");
            self.il(4, format!("\tld\tde,ml8_sp_{name}"));
            self.il(1, "\tld\t(de+),t");
        }

        // -- heap control words ------------------------------------------------
        // limit = base + heap_size with a wrap check (a wrapped window is
        // unusable — deterministic OOM trap at startup). K1: the trap jump
        // is CONDITIONAL — it fires only when the sum wrapped (the wrapped
        // limit lands below the base: unsigned `gtu` of base over limit);
        // an unconditional jump trapped every run.
        self.il(4, "\tld\tft,ml8_heap");
        self.il(4, format!("\tadd\tft,{}", fmt16(self.heap_size as u16)));
        self.il(1, "\tld\tbc,ft");
        self.il(4, "\tld\tft,ml8_heap");
        self.il(1, "\tcmp\tft,bc");
        self.jump(Jump::Jcc("gtu".into(), "ml8_trap_oom".into()));
        // CMP leaves its flags in F and the store below writes the whole FT
        // — re-materialise the base word after the branch. The old shape
        // stored (flags<<8)|base_lo into heap_base, so every program started
        // up with a corrupted base high byte (M4 runtime escalation; caught
        // by polling the control cells slice-by-slice on the emulator).
        self.il(4, "\tld\tft,ml8_heap");
        self.il(4, "\tld\tde,ml8_heap_base");
        self.il(4, "\tld\t(de),ft");
        self.il(1, "\tld\tft,bc");
        self.il(4, "\tld\tde,ml8_heap_limit");
        self.il(4, "\tld\t(de),ft");
        self.il(4, "\tld\tft,ml8_heap");
        self.il(4, "\tld\tde,ml8_heap_bump");
        self.il(4, "\tld\t(de),ft");
        self.il(4, "\tld\tft,$0000");
        self.il(4, "\tld\tde,ml8_free_head");
        self.il(4, "\tld\t(de),ft");

        // -- worklist heads + drain flag ---------------------------------------
        for fam in self.needs.families.clone() {
            let wl = self.family_wl_label(&fam);
            self.il(4, "\tld\tft,$0000");
            self.il(4, format!("\tld\tde,{wl}"));
            self.il(4, "\tld\t(de),ft");
        }
        self.il(2, "\tld\tt,$00");
        self.il(4, "\tld\tde,ml8_draining");
        self.il(3, "\tld\t(de),t");
        self.il(4, "\tld\tft,$0000");
        self.il(4, "\tld\tde,ml8_drain_any");
        self.il(4, "\tld\t(de),ft");

        // -- the top-level initialisers (their own routine) ----------------------
        self.comment("run the top-level global initialisers (source order)");
        self.il(5, "\tjal\tml8_init_run");
        self.blank();

        // -- the main call -------------------------------------------------------
        self.emit_main_call()?;

        // -- the exit path (shared with Sys.exit — M5 hooks this label) ---------
        self.label("ml8_exit");
        self.comment("exit path — restore the entry SPs, then SYS KExit");
        self.il(5, "\tjal\tml8_restore_sps");
        // K4: the SP_HL write reloads HL from the new stack top — it must
        // happen AFTER the link-carrying routine returns, with HL dead
        // afterwards (SYS KExit never returns).
        self.emit_restore_sp_hl();
        self.il(2, "\tsys\tML8_SYS_EXIT".to_string());
        self.blank();

        // -- the SP-restore routine ----------------------------------------------
        self.comment("ml8_restore_sps — reload the FT/BC/DE entry SP snapshots (leaf; returns through JAL's link). K4: SP_HL is NOT restored here — the LCR write clobbers HL, which carries the link this routine returns through; every exit site inlines emit_restore_sp_hl after the call.");
        self.label("ml8_restore_sps");
        for (idx, name) in [(0u8, "ft"), (1, "bc"), (2, "de")] {
            self.il(4, format!("\tld\tde,ml8_sp_{name}"));
            self.il(3, "\tld\tt,(de)");
            self.il(2, format!("\tld\tc,{}", idx));
            self.il(1, "\tlcr\t(c),t");
        }
        self.il(1, "\tj\t(hl)");
        self.blank();
        Ok(())
    }

    /// Inline the SP_HL restore (K4): the LCR SP write reloads HL from the
    /// new top, so it is legal only where HL is dead afterwards. Every exit
    /// path (normal exit, each trap) calls this AFTER `ml8_restore_sps`
    /// returns and BEFORE its continuation — the trap order stays
    /// restore-SPs → print → KExit (brief §3.4).
    fn emit_restore_sp_hl(&mut self) {
        self.il(4, "\tld\tde,ml8_sp_hl");
        self.il(3, "\tld\tt,(de)");
        self.il(2, "\tld\tc,3");
        self.il(1, "\tlcr\t(c),t"); // clobbers HL — dead at every exit site
    }

    /// One trap path: restore SPs → print the exact message → SYS KExit.
    pub(super) fn emit_trap(&mut self, label: &str, msg: &str, len: usize) {
        self.comment(format!("{label} — trap order: restore SPs → print → KExit (brief §3.4)"));
        self.label(label);
        self.il(5, "\tjal\tml8_restore_sps");
        // K4: SP_HL inline (the routine cannot do it — the write would eat
        // the return link). DE/B/T are re-loaded below, after every clobber.
        self.emit_restore_sp_hl();
        self.il(4, format!("\tld\tde,{msg}"));
        self.il(2, format!("\tld\tb,{}", len));
        let l_loop = self.fresh();
        self.label(l_loop.clone());
        self.il(1, "\tld\tt,(de+)");
        self.il(2, "\tsys\tML8_SYS_DBGCHAROUT");
        self.il(2, format!("\tdj\tb,{l_loop}"));
        self.il(2, "\tsys\tML8_SYS_EXIT");
        self.blank();
    }

    /// The top-level initialisers in source order, evaluated in a synthetic
    /// frame (their binders get cells; the scratch high-water is measured
    /// first, exactly like a function body).
    /// `ml8_init_run` — the top-level global initialisers in source order,
    /// run in a synthetic frame as their own routine (the startup body calls
    /// it through JAL; initialiser expressions may jal, so the routine saves
    /// the link and restores it in its epilogue).
    pub(crate) fn emit_init_run(&mut self) -> Result<(), EmitError> {
        // Collect the inits to run (source order) with their expressions.
        let mut inits: Vec<(u32, crate::core::CoreExpr)> = vec![];
        for &gid in &self.prog.inits {
            let g = self.global_at(gid);
            if let Some(init) = &g.init {
                inits.push((gid, (**init).clone()));
            }
        }
        self.comment("ml8_init_run — top-level global initialisers (synthetic binder frame; source order)");
        self.label("ml8_init_run");
        if inits.is_empty() {
            // Leaf trampoline back through the JAL link.
            self.il(1, "\tj\t(hl)");
            self.blank();
            return Ok(());
        }
        // Binder union across all initialisers (pre-order per init, inits in
        // order — deterministic).
        let mut binders: Vec<(crate::core::LocalId, CoreType)> = vec![];
        let mut seen: std::collections::HashSet<crate::core::LocalId> = std::collections::HashSet::new();
        for (_, init) in &inits {
            for (local, ty) in crate::emit::expr::collect_binders(init) {
                if seen.insert(local) {
                    binders.push((local, ty));
                }
            }
        }
        let mut slots = std::collections::HashMap::new();
        let mut local_tys = std::collections::HashMap::new();
        let mut cursor: u16 = 1;
        let mut binder_cells: u16 = 0;
        for (local, ty) in &binders {
            slots.insert(*local, cursor);
            local_tys.insert(*local, ty.clone());
            let n = self.cells_of(ty);
            cursor += n;
            binder_cells += n;
        }
        // Two-pass: measure the scratch high-water over the whole sequence.
        use crate::emit::frame::FnCtx;
        let mk = |measure: bool, local_cells: u16| FnCtx {
            label: "ml8_init_run".to_string(),
            span: crate::span::Span::default(),
            slots: slots.clone(),
            param_off: std::collections::HashMap::new(),
            local_tys: local_tys.clone(),
            binders: binder_cells,
            params: 0,
            // Initialiser expressions carry no tail marks (tails belong to
            // function bodies); no padding reserved.
            tail_pad: 0,
            saves_hl: true,
            local_cells,
            scratch: vec![],
            scratch_used: 0,
            scratch_max: 0,
            measure,
            captures: vec![],
        };
        let mut discard = crate::emit::buf::AsmBuf::new();
        std::mem::swap(&mut self.code, &mut discard);
        self.ctx = Some(mk(true, binder_cells));
        let mut r = Ok(());
        for (_, init) in &inits {
            if let Err(e) = self.expr(init) {
                r = Err(e);
                break;
            }
        }
        let h = self.ctx.as_ref().map(|c| c.scratch_max).unwrap_or(0);
        std::mem::swap(&mut self.code, &mut discard);
        self.ctx = None;
        r?;
        let local_cells = binder_cells + h;
        if local_cells > 127 {
            return Err(EmitError::frame_too_large(
                crate::span::Span::default(),
                "ml8_init_run",
                local_cells,
            ));
        }
        // Real pass: save the link, push the synthetic frame's cells, run each
        // initialiser and store its result into the global cell, then return
        // through the standard epilogue (frame pop + link restore).
        self.ctx = Some(mk(false, local_cells));
        self.il(1, "\tpush\thl");
        for _ in 0..local_cells {
            self.il(1, "\tpush\tde");
        }
        for (gid, init) in &inits {
            let d0 = self.scratch_depth();
            let v = self.expr(init)?;
            let g = self.global_at(*gid);
            let label = g.label.clone();
            let ty = g.ty.clone();
            self.store_global(&label, &ty, &v)?;
            self.restore_scratch(d0);
        }
        self.emit_epilogue(ValueClass::Unit, &VRef::None)?;
        self.ctx = None;
        self.blank();
        Ok(())
    }

    /// Store a value VRef into a global cell (the Assign/initialiser store).
    fn store_global(&mut self, label: &str, ty: &CoreType, v: &VRef) -> Result<(), EmitError> {
        match self.class_of(ty) {
            ValueClass::Unit => {}
            ValueClass::Byte => {
                self.to_t(v)?;
                self.il(4, format!("\tld\tbc,{label}"));
                self.il(3, "\tld\t(bc),t");
            }
            ValueClass::Word => {
                self.to_ft(v)?;
                self.il(4, format!("\tld\tbc,{label}"));
                self.il(4, "\tld\t(bc),ft");
            }
            ValueClass::Double => {
                let s = self.alloc_scratch(2)?;
                self.to_slot(v, s)?;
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
        Ok(())
    }

    /// The `main` call: directly when main is a function instance, or through
    /// its global cell when main is an alias binding (a value holding the
    /// function — a closure record; the indirect-call machinery applies).
    fn emit_main_call(&mut self) -> Result<(), EmitError> {
        let entry = self.prog.entry.ok_or_else(|| {
            EmitError::internal("internal: the program has no entry point")
        })?;
        match entry {
            crate::core::CoreEntry::Func(fid) => {
                let label = self.fn_at(fid).label.clone();
                self.comment("call main () — unit argument cell (no bits)");
                self.il(4, "\tld\tde,$0000");
                self.il(1, "\tpush\tde");
                self.il(5, format!("\tjal\t{label}"));
            }
            crate::core::CoreEntry::Global(gid) => {
                let g = self.global_at(gid);
                let label = g.label.clone();
                self.comment("call main through its global cell (the record): env + unit arg");
                self.il(4, format!("\tld\tde,{label}"));
                self.il(4, "\tld\tft,(de)"); // FT = the record pointer
                // Push the x cell first (unit — no bits), then the env cell.
                self.il(4, "\tld\tde,$0000");
                self.il(1, "\tpush\tde");
                self.il(1, "\tld\tde,ft");
                self.il(1, "\tpush\tde");
                // Code word at payload+0 = record+4 → JAL (FT). K5 load.
                self.il(2, "\tadd\tft,4");
                self.load_word_ft();
                self.il(1, "\tjal\t(ft)");
            }
        }
        Ok(())
    }
}

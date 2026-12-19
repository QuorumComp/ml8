//! The emitted runtime (M4 tasks 5–9): startup/exit/traps, the allocator,
//! the RC machinery (retain / release entries / drain sweep), the `raw`
//! stubs with the 19-entry syscall dispatch table, extern wrappers,
//! conversion functions and the arithmetic/equality helpers.
//!
//! Every runtime function follows the same internal ABI as program code
//! (args in DE frame cells, callee pops its frame and the argument cells,
//! HL is the link register, results per the destination classes). Hand-
//! emitted routines use `begin_routine`/`end_routine` (a reserved local area
//! + params above it; scratch stays inside the reserved area).
//!
//! Key pinned sequences:
//! - **Startup** (brief §3.5): the entry runs `di`, jumps over the reserved
//!   $0040-$00FF vector page, snapshots the four register-stack pointers
//!   (LCR on indices 0-3 into BSS_S), explicitly initialises every control
//!   word (heap base/limit/bump/free-head, worklist heads, drain flag — the
//!   kernel does not zero BSS), runs the top-level initialisers in source
//!   order, calls `main ()`, then restores the SPs and `SYS KExit`.
//! - **Trap order** (brief §3.4): restore SPs → print the exact fixed
//!   message via `KDebugCharacterOut` → `SYS KExit`.
//! - **Allocator** (brief §3.3): first-fit free list (byte-granular, free
//!   blocks overlay `rc` with the next-free pointer, `size` stays the payload
//!   size), split only when the remainder holds a 4-byte header + ≥1 payload
//!   byte, else whole; bump fallback; overflow-safe 16-bit arithmetic;
//!   exhaustion/oversize → the OOM trap; no coalescing (documented v2).

use crate::core::{CoreStaticData, CoreType, ExternId};

use super::frame::{fmt16, VRef};
use super::layout::{Family, ValueClass};
use super::buf::Jump;
use super::EmitError;
use super::{Emitter, DEFAULT_HEAP_SIZE};

/// The reserved vector page ($0040-$00FF): inert under the kernel (SYS
/// switches to the kernel MMU config; the program runs `di`), the landing
/// zone for simulator shims in headless runs.
const VECTOR_PAGE_START: u32 = 0x0040;
const VECTOR_PAGE_SIZE: u32 = 0xC0;

/// The kernel syscall immediates (abstract id → immediate = 8 + id; the
/// kernel's vector table starts at $0040 = SYS 8 and `SYS n` jumps to n*8).
const SYS_IMM_BASE: u16 = 8;
pub(crate) const SYS_NAMES: [&str; 19] = [
    "RESET", "CLEARSCREEN", "TEXTSETATTRIBUTES", "CHAROUT", "EXECUTE", "EXIT", "DBGCHAROUT",
    "CHARIN", "GETBLOCKDEVICE", "GETVOLUME", "OPENDIRECTORY", "READDIRECTORY", "PRINTERROR",
    "GETCOMMANDLINE", "OPENFILE", "CLOSEFILE", "READFILE", "CLOSEDIRECTORY", "GETKERNELVERSION",
];

/// Trap messages — the exact fixed strings (brief §3.4).
pub(crate) const MSG_OOM: &[u8] = b"ml8: out of memory\n";
pub(crate) const MSG_DIV: &[u8] = b"ml8: division by zero\n";
pub(crate) const MSG_SYS: &[u8] = b"ml8: invalid syscall\n";

impl<'p> Emitter<'p> {
    // =========================================================================
    // EQU block (self-contained constants — no firmware INCLUDE)
    // =========================================================================

    pub(crate) fn equ_block(&self) -> String {
        let mut s = String::new();
        s.push_str("; -- Configuration registers (LCR index bytes) -------------------------\n");
        s.push_str("RC8_SP_FT\tEQU\t$00\n");
        s.push_str("RC8_SP_BC\tEQU\t$01\n");
        s.push_str("RC8_SP_DE\tEQU\t$02\n");
        s.push_str("RC8_SP_HL\tEQU\t$03\n");
        s.push_str("\n");
        s.push_str("; -- Kernel syscall immediates: abstract id n -> SYS (8+n) --------------\n");
        s.push_str("; (the kernel's vector table starts at $0040 = SYS 8; SYS n jumps to n*8)\n");
        for (i, name) in SYS_NAMES.iter().enumerate() {
            s.push_str(&format!("ML8_SYS_{name}\tEQU\t{}\n", SYS_IMM_BASE + i as u16));
        }
        s.push_str("\n");
        s.push_str(&format!("; -- Heap configuration (--heap, default {DEFAULT_HEAP_SIZE}) --------\n"));
        s.push_str(&format!("ML8_HEAP_SIZE\tEQU\t{}\n", self.heap_size));
        s.push('\n');
        s
    }

    // =========================================================================
    // Data section
    // =========================================================================

    pub(crate) fn data_section(&self) -> String {
        let mut s = String::new();
        s.push_str("\tSECTION\t\"Data\",DATA_S\n");
        // String literals and nullary static blocks (referenced only).
        for &sid in &self.needs.statics {
            let st = self.static_at(sid);
            match &st.data {
                CoreStaticData::Str(bytes) => {
                    s.push_str(&format!("; string literal ({len} bytes, rc=0 — immortal)\n", len = bytes.len()));
                    s.push_str(&format!("{}\n", st.label));
                    s.push_str("\tDW\t$0000\n"); // rc = 0
                    s.push_str(&format!("\tDW\t{}\n", bytes.len() + 2)); // size = length + bytes
                    s.push_str(&format!("\tDW\t{}\n", bytes.len())); // length : u16
                    s.push_str(&db_bytes(bytes));
                }
                CoreStaticData::NullaryBlock { tag, .. } => {
                    s.push_str(&format!("; nullary static block (tag {}, rc=0)\n", tag));
                    s.push_str(&format!("{}\n", st.label));
                    s.push_str("\tDW\t$0000\n");
                    s.push_str("\tDW\t$0001\n");
                    s.push_str(&format!("\tDB\t${:02X}\n", tag));
                }
            }
        }
        // Trap messages.
        if self.needs.trap_oom || self.needs.alloc {
            s.push_str("\n; trap messages (exact fixed strings — brief §3.4)\n");
            s.push_str("ml8_msg_oom:\n");
            s.push_str(&db_bytes(MSG_OOM));
        }
        if self.needs.trap_div {
            s.push_str("ml8_msg_div:\n");
            s.push_str(&db_bytes(MSG_DIV));
        }
        if self.needs.trap_sys {
            s.push_str("ml8_msg_sys:\n");
            s.push_str(&db_bytes(MSG_SYS));
        }
        // The syscall dispatch table (abstract id -> stub address).
        if self.needs.raw.contains("syscall") {
            s.push_str("\n; raw.syscall dispatch table: entry n = the stub executing SYS (8+n)\n");
            s.push_str("ml8_systab:\n");
            for i in 0..19usize {
                s.push_str(&format!("\tDW\tml8_sys_stub_{i}\n"));
            }
        }
        s
    }

    // =========================================================================
    // BSS section
    // =========================================================================

    pub(crate) fn bss_section(&self) -> String {
        let mut s = String::new();
        s.push_str("\tSECTION\t\"Bss\",BSS_S\n");
        s.push_str("; Global cells (BSS_S — ≥ $4000: everything crossing a syscall boundary)\n");
        for &gid in &self.needs.globals {
            let g = self.global_at(gid);
            let size = self.storage_of(&g.ty);
            s.push_str(&format!("; global `{}`{}\n", g.name, if g.mutable { " (mutable)" } else { "" }));
            s.push_str(&format!("{}\n", g.label));
            if size > 0 {
                s.push_str(&format!("\tDS\t{size}\n"));
            }
        }
        s.push_str("\n; The heap (ml8_heap — BSS_S, --heap bytes)\n");
        s.push_str("ml8_heap:\n");
        s.push_str(&format!("\tDS\t{}\n", self.heap_size));
        // M5: the command-line buffer — only when Sys.command_line (the
        // `__ml8_cmdline_buffer` primitive) is reachable. BSS_S placement
        // keeps it ≥ $4000 (the kernel-invisible-below rule).
        if self.needs.primitives.iter().any(|p| p == "__ml8_cmdline_buffer") {
            s.push_str("\n; M5: the 256-byte KGetCommandLine destination buffer (BSS_S ≥ $4000)\n");
            s.push_str("ml8_cmdline_buf:\n");
            s.push_str("\tDS\t256\n");
        }
        s.push_str("\n; Runtime control words — EXPLICITLY initialised at startup (the kernel\n");
        s.push_str("; neither zeroes nor loads BSS; stale residue must never reach an alloc/release)\n");
        s.push_str("ml8_heap_base:\tDS\t2\n");
        s.push_str("ml8_heap_limit:\tDS\t2\n");
        s.push_str("ml8_heap_bump:\tDS\t2\n");
        s.push_str("ml8_free_head:\tDS\t2\n");
        s.push_str("ml8_draining:\tDS\t1\n");
        // drain_any is accessed as a WORD everywhere (the startup init and the
        // drain sweep both `ld (bc),ft` / `ld ft,(bc)` it) — it must be declared
        // DS 2. Declaring it DS 1 made the word store spill into the NEXT BSS
        // cell: with no destructor families that cell is ml8_sp_ft, and the
        // startup initialization zeroed the SP_FT snapshot itself — every exit
        // then restored SP_FT=0 and the kernel's next push faulted (M4 review
        // escalation, root cause of the "Stack Overflow at $1BE0" runs).
        s.push_str("ml8_drain_any:\tDS\t2\n");
        s.push_str("\n; RC worklist heads (one per destructor family — see the emit module docs)\n");
        for fam in &self.needs.families {
            let wl = self.family_wl_label(fam);
            s.push_str(&format!("{wl}:\tDS\t2\n"));
        }
        if self.needs.families.is_empty() {
            s.push_str("; (no families used)\n");
        }
        s.push_str("\n; Entry register-stack-pointer snapshots (restored on every exit path)\n");
        s.push_str("ml8_sp_ft:\tDS\t1\n");
        s.push_str("ml8_sp_bc:\tDS\t1\n");
        s.push_str("ml8_sp_de:\tDS\t1\n");
        s.push_str("ml8_sp_hl:\tDS\t1\n");
        s
    }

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
        self.il(2, format!("\tsys\tML8_SYS_EXIT"));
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
    fn emit_trap(&mut self, label: &str, msg: &str, len: usize) {
        self.comment(&format!("{label} — trap order: restore SPs → print → KExit (brief §3.4)"));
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
            for (local, ty) in super::expr::collect_binders(init) {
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
        use super::frame::FnCtx;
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
        let mut discard = super::buf::AsmBuf::new();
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

fn db_bytes(bytes: &[u8]) -> String {
    let mut s = String::new();
    for chunk in bytes.chunks(12) {
        let parts: Vec<String> = chunk.iter().map(|b| format!("${:02X}", b)).collect();
        s.push_str(&format!("\tDB\t{}\n", parts.join(",")));
    }
    s
}

// ===========================================================================
// Runtime phase (part 2): allocator, RC primitives, drain, raw stubs
// ===========================================================================

impl<'p> Emitter<'p> {
    /// Emit every needed runtime block in a fixed deterministic order.
    /// Destructor families (encounter order) + closure-code destructors, to a
    /// fixpoint: emitting a family (or a closure destructor) discovers the
    /// pointer-child families through `emit_release_field`, so both queues
    /// drain until neither grows — a family registered by a late dtor still
    /// gets its release/dtor pair. Runs BEFORE the drain emission (drain
    /// unrolls one pop loop per family) and before the startup body (which
    /// zeroes every worklist head).
    pub(crate) fn emit_family_fixpoint(&mut self) -> Result<(), EmitError> {
        let mut fi = 0usize;
        let mut ci = 0usize;
        loop {
            let grew_f = self.needs.families.len();
            let grew_c = self.needs.cl_codes.len();
            while fi < self.needs.families.len() {
                let fam = self.needs.families[fi].clone();
                fi += 1;
                self.emit_family(&fam)?;
            }
            if self.needs.families.iter().any(|f| matches!(f, Family::Cl)) {
                while ci < self.needs.cl_codes.len() {
                    let fid = self.needs.cl_codes[ci];
                    ci += 1;
                    self.emit_closure_dtor(fid)?;
                }
            }
            if self.needs.families.len() == grew_f && self.needs.cl_codes.len() == grew_c {
                break;
            }
        }
        Ok(())
    }

    pub(crate) fn emit_runtime(&mut self) -> Result<(), EmitError> {
        self.emit_allocator()?;
        self.emit_retain_primitive()?;
        // -- trap paths (order: restore SPs → print → KExit) ---------------------
        // Emitted here rather than in startup: the needs they key on are
        // collected while the function bodies run (startup precedes them),
        // and the allocator above always sets `trap_oom` (its OOM paths and
        // the startup heap-wrap check jump here unconditionally).
        if self.needs.trap_oom || self.needs.alloc {
            self.emit_trap("ml8_trap_oom", "ml8_msg_oom", MSG_OOM.len());
        }
        if self.needs.trap_div {
            self.emit_trap("ml8_trap_div", "ml8_msg_div", MSG_DIV.len());
        }
        if self.needs.trap_sys {
            self.emit_trap("ml8_trap_sys", "ml8_msg_sys", MSG_SYS.len());
        }
        if !self.needs.families.is_empty() {
            self.emit_drain()?;
        }
        // Equality: per-instance routines first (nodes reference them), then
        // the per-node routines.
        for &inst in &self.needs.eq_instances.clone() {
            self.emit_eq_instance(inst)?;
        }
        for rec in self.needs.eq_nodes.clone() {
            self.emit_eq_routine(&rec)?;
        }
        if self.needs.eqseq {
            self.emit_eqseq()?;
        }
        if self.needs.ord_str {
            self.emit_ordstr()?;
        }
        if self.needs.raw.contains("peek8") {
            self.emit_raw_peek8()?;
        }
        if self.needs.raw.contains("poke8") {
            self.emit_raw_poke8()?;
        }
        if self.needs.raw.contains("addr_of") {
            self.emit_raw_addr_of()?;
        }
        if self.needs.raw.contains("syscall") {
            self.emit_raw_syscall()?;
        }
        // M5: the reserved `__ml8_*` internal primitives (stdlib-only
        // runtime helpers — brief §3.4; see the section below).
        if !self.needs.primitives.is_empty() {
            self.emit_primitives()?;
        }
        for &(from, to) in &self.needs.convs.clone() {
            self.emit_conversion_fn(from, to)?;
        }
        self.emit_arith_helpers()?;
        for &eid in &self.needs.externs.clone() {
            self.emit_extern_wrapper(eid)?;
        }
        Ok(())
    }

    // -- small helpers -------------------------------------------------------------

    /// Load a slot's word into FT.
    fn load_slot(&mut self, s: u16) {
        self.il(2, format!("\tpick\tde,{}", s));
        self.il(1, "\tld\tft,de");
    }

    /// A raw internal call from a hand-emitted routine: push the staged temp
    /// cells (reverse slot order, shift-accounted) and jal. The callee pops
    /// its frame and the argument cells.
    fn rcall(&mut self, label: &str, temps: &[(u16, u16)]) {
        self.push_temp_cells(temps);
        self.il(5, format!("\tjal\t{label}"));
    }

    /// Consume a 32-bit ladder result (FT = MSW, FT-stack[1] = LSW) into the
    /// slot pair (`msw` at `d`, `lsw` at `d+1`), popping the ladder cell.
    fn consume_ladder(&mut self, d: u16) {
        // Same sequence as to_slot's Ladder arm: MSW → DE-ring slot d,
        // LSW → slot d+1, SP_ft restored by the pop.
        self.il(1, "\texg\tft,de");
        self.il(2, format!("\tstow\tde,{}", d)); // MSW
        self.il(1, "\tpop\tft"); // LSW → FT, SP_ft restored
        self.il(1, "\texg\tft,de");
        self.il(2, format!("\tstow\tde,{}", d + 1)); // LSW
    }

    /// Build the return ladder from the slot pair (`msw` at `m`, `lsw` at `l`).
    fn build_ladder(&mut self, m: u16, l: u16) {
        self.il(2, format!("\tpick\tde,{}", l));
        self.il(1, "\tld\tft,de");
        self.il(1, "\tpush\tft");
        self.il(2, format!("\tpick\tde,{}", m));
        self.il(1, "\tld\tft,de");
    }

    /// 32-bit negate: dst = −src (two's complement, wrapping): lsw' = −lsw;
    /// msw' = ~msw + (lsw == 0).
    fn emit_negate32(&mut self, sm: u16, sl: u16, dm: u16, dl: u16) {
        // carry = (lsw == 0) → BC = (0:carry)
        self.il(2, format!("\tpick\tde,{}", sl));
        self.il(1, "\tld\tft,de");
        self.il(1, "\ttst\tft");
        self.il(2, "\tld\tt,$00");
        let l_nc = self.fresh();
        self.jump(Jump::Jcc("ne".into(), l_nc.clone()));
        self.il(2, "\tld\tt,$01");
        self.label(l_nc);
        self.il(2, "\tld\tb,$00");
        self.il(1, "\tld\tc,t");
        // msw' = ~msw + carry
        self.il(2, format!("\tpick\tde,{}", sm));
        self.il(1, "\tld\tft,de");
        self.il(2, "\txor\tt,$ff");
        self.il(1, "\tnot\tf");
        self.il(2, "\tadd\tft,bc");
        self.store_ft_slot(dm);
        // lsw' = −lsw
        self.il(2, format!("\tpick\tde,{}", sl));
        self.il(1, "\tld\tft,de");
        self.il(1, "\tneg\tft");
        self.store_ft_slot(dl);
    }

    /// Copy a slot pair (32-bit value) from (sm, sl) to (dm, dl).
    fn copy_pair(&mut self, sm: u16, sl: u16, dm: u16, dl: u16) {
        self.il(2, format!("\tpick\tde,{}", sm));
        self.il(2, format!("\tstow\tde,{}", dm));
        self.il(2, format!("\tpick\tde,{}", sl));
        self.il(2, format!("\tstow\tde,{}", dl));
    }

    /// 32-bit unsigned left shift by one with the lsw's bit-15 carrying into
    /// the msw (the division-loop primitive).
    fn shl32_slot(&mut self, m: u16, l: u16) {
        // lsw bit15 → BC
        self.il(2, format!("\tpick\tde,{}", l));
        self.il(1, "\tld\tft,de");
        self.il(2, "\trs\tft,15");
        self.il(2, "\tld\tb,$00");
        self.il(1, "\tld\tc,t");
        // lsw <<= 1
        self.il(2, format!("\tpick\tde,{}", l));
        self.il(1, "\tld\tft,de");
        self.il(2, "\tls\tft,1");
        self.store_ft_slot(l);
        // msw = (msw << 1) + carry
        self.il(2, format!("\tpick\tde,{}", m));
        self.il(1, "\tld\tft,de");
        self.il(2, "\tls\tft,1");
        self.il(2, "\tadd\tft,bc");
        self.store_ft_slot(m);
    }

    // -- allocator -----------------------------------------------------------------

    /// ml8_free(ptr) and ml8_alloc(size32) -> ptr (brief §3.3 — the pinned
    /// allocator design: first-fit free list with splitting, bump fallback,
    /// overflow-safe arithmetic, OOM trap, no coalescing).
    fn emit_allocator(&mut self) -> Result<(), EmitError> {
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

    // -- retain ----------------------------------------------------------------------

    fn emit_retain_primitive(&mut self) -> Result<(), EmitError> {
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
    fn emit_drain(&mut self) -> Result<(), EmitError> {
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

impl<'p> Emitter<'p> {
    // -- raw stubs -------------------------------------------------------------------

    /// raw.peek8 : u16 -> u8 — the byte at the address (no bounds guarantee).
    fn emit_raw_peek8(&mut self) -> Result<(), EmitError> {
        self.comment("ml8_ns_raw_peek8(addr) -> u8 — data byte at the address");
        self.begin_routine("ml8_ns_raw_peek8", 0, 1, false);
        let p = self.rparam(0);
        self.load_slot(p);
        self.il(1, "\tld\tt,(ft)"); // LD T,(FT) — native hub-byte load
        self.end_routine();
        Ok(())
    }

    /// raw.poke8 : u16 -> u8 -> unit — write the byte.
    fn emit_raw_poke8(&mut self) -> Result<(), EmitError> {
        self.comment("ml8_ns_raw_poke8(addr, val) — write the byte at the address");
        self.begin_routine("ml8_ns_raw_poke8", 0, 2, false);
        let pa = self.rparam(0);
        let pv = self.rparam(1);
        // addr → BC first (it rides the FT hub), then val → T.
        self.load_slot(pa);
        self.il(1, "\tld\tbc,ft");
        self.load_slot(pv);
        self.il(1, "\tld\tt,e"); // hmm — FT holds the val word; T = its low byte
        self.il(3, "\tld\t(bc),t");
        self.end_routine();
        Ok(())
    }

    /// raw.addr_of : bytes -> u16 — the address of the first data byte
    /// (header 4 + length 2 → payload+2).
    fn emit_raw_addr_of(&mut self) -> Result<(), EmitError> {
        self.comment("ml8_ns_raw_addr_of(bytes) -> u16 — address of the first data byte");
        self.begin_routine("ml8_ns_raw_addr_of", 0, 1, false);
        let p = self.rparam(0);
        self.load_slot(p);
        self.il(2, "\tadd\tft,6");
        self.end_routine();
        Ok(())
    }

    /// raw.syscall : u8 -> u16 -> u16 -> u16 -> u16 — the abstract-id syscall
    /// boundary: validate n (0..18), dispatch through the 19-entry table to
    /// `SYS (8+n)`; out-of-range takes the invalid-syscall trap. The args
    /// load into FT/BC/DE per the kernel protocol (the result comes back in
    /// FT). Each stub is self-contained (arg load + SYS + epilogue) so the
    /// post-SYS fallthrough never chains into another stub.
    fn emit_raw_syscall(&mut self) -> Result<(), EmitError> {
        self.comment("ml8_ns_raw_syscall(n, a1, a2, a3) -> u16 — abstract id 0..18 → SYS (8+n)");
        self.begin_routine("ml8_ns_raw_syscall", 0, 4, false);
        // Params: n@1, a1@2, a2@3, a3@4 (n:u8 — one cell; the stub table is
        // indexed by 2n bytes).
        self.il(2, "\tpick\tde,1");
        self.il(2, "\tcmp\te,18");
        // CMP R8,i8 writes F — the branch consumes the flags first. Out of
        // range (unsigned above 18; u8 has no negatives) → the syscall trap.
        self.jump(Jump::Jcc("gtu".into(), "ml8_trap_sys".into()));
        // Sanitize the index word: the cell's high byte may hold anything,
        // and a dirty word would shift the table read.
        self.il(1, "\tld\tt,e");
        self.il(2, "\tld\tf,$00");
        self.il(1, "\texg\tft,de"); // DE = n, zero-extended
        // N2: the predicted size of `add de,de` — motorrc8 synthesizes the
        // doubling as EXG / LS FT,1 / EXG = 4 bytes (measured), not 2.
        self.il(4, "\tadd\tde,de"); // 2n (synthesized doubling)
        self.il(4, "\tld\tft,ml8_systab");
        self.il(2, "\tadd\tft,de");
        self.load_word_ft(); // K5: FT = the stub address
        self.il(1, "\tj\t(ft)");
        // Defensive unreachable epilogue.
        for _ in 0..4 {
            self.il(1, "\tpop\tde");
        }
        self.il(1, "\tj\t(hl)");
        self.ctx = None;
        self.blank();
        // The 19 stubs: arg load + SYS + epilogue (each contiguous, each
        // returning through its own epilogue copy).
        for i in 0..19usize {
            self.comment(&format!("stub {i}: SYS {} ({})", SYS_IMM_BASE + i as u16, SYS_NAMES[i]));
            self.code.label(format!("ml8_sys_stub_{i}"));
            // a1 → FT (parked on the FT ring), a2 → BC, a3 → DE.
            self.il(2, "\tpick\tde,2");
            self.il(1, "\tld\tft,de");
            self.il(1, "\tpush\tft");
            self.il(2, "\tpick\tde,3");
            self.il(1, "\tld\tft,de");
            self.il(1, "\tld\tbc,ft");
            self.il(1, "\tpop\tft");
            self.il(2, "\tpick\tde,4");
            self.il(2, format!("\tsys\t{}", SYS_IMM_BASE + i as u16));
            for _ in 0..4 {
                self.il(1, "\tpop\tde");
            }
            self.il(1, "\tj\t(hl)");
        }
        self.blank();
        Ok(())
    }

    // =========================================================================
    // M5 internal primitives (`__ml8_*`)
    // =========================================================================
    //
    // The reserved primitive surface the stdlib sources compile against
    // (crate::stdlib::PRIMITIVE_NAMES — user code can never reference these;
    // the inference intrinsics layer closes before the user declarations).
    // Each is a hand-written runtime routine under its own name, following
    // the pinned internal ABI (DE-ring frame + args, results per class, HL
    // link). Block layouts (brief §3.3): header {rc:u16, size:u16} at +0,
    // payload at +4; string/bytes payload = length:u16 at +0 then data, so
    // the data starts at block+6 (`raw.addr_of` agrees). The allocator
    // initialises rc=1 and size on both paths — these routines write only
    // the length field / zero-fill.
    //
    // Ceiling discipline (§3.1/§3.3): a bytes/string block's payload is
    // 2 + content; the allocator rejects payloads above 65,531 (the
    // overflow-safe bound) and the content format ceiling is 65,533. The
    // create/concat guards below fire ABOVE the allocator bound only where
    // the 16-bit length computation could otherwise wrap (n ≥ 65,534);
    // every oversize request still ends in the one deterministic OOM trap.

    /// Dispatch every referenced primitive (first-encounter order — deterministic).
    fn emit_primitives(&mut self) -> Result<(), EmitError> {
        for name in self.needs.primitives.clone() {
            match name.as_str() {
                "__ml8_bytes_create" => self.emit_prim_bytes_create()?,
                "__ml8_bytes_length" => self.emit_prim_seq_length("__ml8_bytes_length")?,
                "__ml8_string_length" => self.emit_prim_seq_length("__ml8_string_length")?,
                "__ml8_string_get_byte" => self.emit_prim_string_get_byte()?,
                "__ml8_string_from_bytes" => self.emit_prim_string_from_bytes()?,
                "__ml8_string_concat" => self.emit_prim_string_concat()?,
                "__ml8_file_alloc" => self.emit_prim_file_alloc()?,
                "__ml8_file_ptr" => self.emit_prim_file_ptr()?,
                "__ml8_cmdline_buffer" => self.emit_prim_cmdline_buffer()?,
                "__ml8_sys_exit" => self.emit_prim_sys_exit()?,
                other => {
                    return Err(EmitError::internal(format!("unknown internal primitive `{other}`")))
                }
            }
        }
        Ok(())
    }

    /// The iterative block-copy loop (the ml8_eqseq addressing idiom):
    /// `[db + i] = [src + 6 + i]` for `i < n`. `db_slot` holds the
    /// destination DATA address, `src_slot` the source block pointer,
    /// `n_slot` the byte count, `i_slot` the index. All slot traffic rides
    /// DE; BC is re-derived per iteration (never a carry register — the M4
    //  eqseq escalation collision); the byte is loaded fresh per iteration
    /// so no register carries it across the address computations.
    fn emit_block_copy(&mut self, db_slot: u16, src_slot: u16, n_slot: u16, i_slot: u16) {
        // i = 0.
        self.il(4, "\tld\tft,$0000");
        self.store_ft_slot(i_slot);
        let l_loop = self.fresh();
        let l_done = self.fresh();
        self.label(l_loop.clone());
        // i == n → done.
        self.il(2, format!("\tpick\tde,{}", i_slot));
        self.il(1, "\tld\tft,de");
        self.il(1, "\tld\tbc,ft");
        self.load_slot(n_slot);
        self.il(1, "\tcmp\tft,bc");
        self.jump(Jump::Jcc("eq".into(), l_done.clone()));
        // dst address → BC: db + i (i rides DE; BC free).
        self.load_slot(db_slot);
        self.il(2, format!("\tpick\tde,{}", i_slot));
        self.il(2, "\tadd\tft,de");
        self.il(1, "\tld\tbc,ft");
        // src byte → T: [src + 6 + i].
        self.load_slot(src_slot);
        self.il(2, "\tadd\tft,6");
        self.il(2, format!("\tpick\tde,{}", i_slot));
        self.il(2, "\tadd\tft,de");
        self.il(1, "\tld\tt,(ft)");
        // store (the poke8 idiom: address in BC, byte in T).
        self.il(3, "\tld\t(bc),t");
        // i += 1.
        self.il(2, format!("\tpick\tde,{}", i_slot));
        self.il(1, "\tld\tft,de");
        self.il(2, "\tadd\tft,1");
        self.store_ft_slot(i_slot);
        self.jump(Jump::J(l_loop.clone()));
        self.label(l_done);
    }

    /// The iterative zero-fill loop: `[db + i] = 0` for `i < n`.
    fn emit_zero_fill(&mut self, db_slot: u16, n_slot: u16, i_slot: u16) {
        self.il(4, "\tld\tft,$0000");
        self.store_ft_slot(i_slot);
        let l_loop = self.fresh();
        let l_done = self.fresh();
        self.label(l_loop.clone());
        self.il(2, format!("\tpick\tde,{}", i_slot));
        self.il(1, "\tld\tft,de");
        self.il(1, "\tld\tbc,ft");
        self.load_slot(n_slot);
        self.il(1, "\tcmp\tft,bc");
        self.jump(Jump::Jcc("eq".into(), l_done.clone()));
        // dst address → BC, zero via T, store.
        self.load_slot(db_slot);
        self.il(2, format!("\tpick\tde,{}", i_slot));
        self.il(2, "\tadd\tft,de");
        self.il(1, "\tld\tbc,ft");
        self.il(2, "\tld\tt,$00");
        self.il(3, "\tld\t(bc),t");
        self.il(2, format!("\tpick\tde,{}", i_slot));
        self.il(1, "\tld\tft,de");
        self.il(2, "\tadd\tft,1");
        self.store_ft_slot(i_slot);
        self.jump(Jump::J(l_loop.clone()));
        self.label(l_done);
    }

    /// __ml8_bytes_create(n) -> bytes — allocate the zero-filled block
    /// (payload = 2 + n), write the length field, zero-fill the data.
    /// n ≥ 65,530 takes the OOM trap here (payload above the allocatable
    /// ceiling, and n ≥ 65,534 would wrap the 16-bit length computation);
    /// the allocator independently rejects every payload above 65,531.
    fn emit_prim_bytes_create(&mut self) -> Result<(), EmitError> {
        self.comment("__ml8_bytes_create(n) -> bytes — zero-filled block; OOM trap above the ceiling");
        // Locals: s_ptr@1, s_i@2, s_db@3, s_msw@4, s_lsw@5; param n@6.
        self.begin_routine("__ml8_bytes_create", 5, 1, true);
        let p_n = self.rparam(0);
        // Guard: n > 65,529 → the payload (n+2) exceeds the allocatable
        // ceiling (or the length field would wrap). One trap, one message.
        self.load_slot(p_n);
        self.il(4, "\tld\tbc,$FFE9"); // 65,529
        self.il(1, "\tcmp\tft,bc");
        self.jump(Jump::Jcc("gtu".into(), "ml8_trap_oom".into()));
        // size32 = {MSW: 0, LSW: n+2} (n+2 ≤ 65,531 here — no wrap).
        self.load_slot(p_n);
        self.il(2, "\tadd\tft,2");
        self.store_ft_slot(5);
        self.il(4, "\tld\tft,$0000");
        self.store_ft_slot(4);
        self.rcall("ml8_alloc", &[(4, 2)]);
        // ptr → s_ptr.
        self.to_slot(&VRef::FT, 1)?;
        // [ptr+4..5] = n (the length field; the allocator wrote rc/size).
        self.load_slot(p_n);
        self.il(2, "\tpick\tde,1");
        self.il(2, "\tadd\tde,4");
        self.il(4, "\tld\t(de),ft");
        // s_db = ptr+6 (the data address), then zero-fill [db, db+n).
        self.load_slot(1);
        self.il(2, "\tadd\tft,6");
        self.store_ft_slot(3);
        self.emit_zero_fill(3, p_n, 2);
        // Return ptr (Word).
        self.load_slot(1);
        self.emit_epilogue(ValueClass::Word, &VRef::FT)?;
        self.ctx = None;
        self.blank();
        Ok(())
    }

    /// __ml8_bytes_length / __ml8_string_length (p) -> u16 — the content
    /// length: the u16 length field at payload+0 = block+4 (string and
    /// bytes share the block shape, brief §3.3).
    fn emit_prim_seq_length(&mut self, label: &str) -> Result<(), EmitError> {
        self.comment(format!("{label}(p) -> u16 — the content length field at block+4"));
        self.begin_routine(label, 0, 1, false);
        let p = self.rparam(0);
        self.load_slot(p);
        self.il(2, "\tadd\tft,4");
        self.load_word_ft(); // K5: FT = [block+4..5]
        self.emit_epilogue(ValueClass::Word, &VRef::FT)?;
        self.ctx = None;
        self.blank();
        Ok(())
    }

    /// __ml8_string_get_byte(s, i) -> u8 — the byte at string index i.
    /// UNCHECKED by contract: the stdlib bounds-checks via
    /// __ml8_string_length before calling (the raw.peek8 discipline).
    fn emit_prim_string_get_byte(&mut self) -> Result<(), EmitError> {
        self.comment("__ml8_string_get_byte(s, i) -> u8 — byte at [s+6+i] (unchecked; stdlib bounds-checks)");
        // Param cells: s@1, i@2. BC = i first, then the address rides FT.
        self.begin_routine("__ml8_string_get_byte", 0, 2, false);
        let p_s = self.rparam(0);
        let p_i = self.rparam(1);
        self.il(2, format!("\tpick\tde,{}", p_i));
        self.il(1, "\tld\tft,de");
        self.il(1, "\tld\tbc,ft"); // BC = i
        self.load_slot(p_s);
        self.il(2, "\tadd\tft,6");
        self.il(2, "\tadd\tft,bc"); // FT = s+6+i
        self.il(1, "\tld\tt,(ft)"); // T = the byte (FT consumed — fine)
        self.emit_epilogue(ValueClass::Byte, &VRef::T)?;
        self.ctx = None;
        self.blank();
        Ok(())
    }

    /// __ml8_string_from_bytes(b) -> string — copy a bytes block into a
    /// fresh immutable string block (length field + data; the M4 review's
    /// copy-loop discipline: per-iteration addressing, no carry registers).
    fn emit_prim_string_from_bytes(&mut self) -> Result<(), EmitError> {
        self.comment("__ml8_string_from_bytes(b) -> string — fresh block, length + data copied");
        // Locals: s_n@1, s_p2@2, s_i@3, s_db@4, s_msw@5, s_lsw@6; param b@7.
        self.begin_routine("__ml8_string_from_bytes", 6, 1, true);
        let p_b = self.rparam(0);
        // n = [b+4].
        self.load_slot(p_b);
        self.il(2, "\tadd\tft,4");
        self.load_word_ft();
        self.store_ft_slot(1);
        // Guard: n > 65,529 → the payload (n+2) would exceed the ceiling
        // (legitimate bytes never do — create rejects those).
        self.load_slot(1);
        self.il(4, "\tld\tbc,$FFE9");
        self.il(1, "\tcmp\tft,bc");
        self.jump(Jump::Jcc("gtu".into(), "ml8_trap_oom".into()));
        // p2 = alloc({0, n+2}).
        self.load_slot(1);
        self.il(2, "\tadd\tft,2");
        self.store_ft_slot(6);
        self.il(4, "\tld\tft,$0000");
        self.store_ft_slot(5);
        self.rcall("ml8_alloc", &[(5, 2)]);
        self.to_slot(&VRef::FT, 2)?;
        // [p2+4..5] = n.
        self.load_slot(1);
        self.il(2, "\tpick\tde,2");
        self.il(2, "\tadd\tde,4");
        self.il(4, "\tld\t(de),ft");
        // s_db = p2+6; copy [b+6+i] → [db+i] for i < n.
        self.load_slot(2);
        self.il(2, "\tadd\tft,6");
        self.store_ft_slot(4);
        self.emit_block_copy(4, p_b, 1, 3);
        // Return p2 (Word).
        self.load_slot(2);
        self.emit_epilogue(ValueClass::Word, &VRef::FT)?;
        self.ctx = None;
        self.blank();
        Ok(())
    }

    /// __ml8_string_concat(a, b) -> string — the one primitive whose guard
    /// cannot live in ml8: a total above the 65,533 representable ceiling
    /// (or a 32-bit wrap of the two lengths) takes the OOM trap, which only
    /// runtime code can do. Both halves are copied through the block-copy
    /// loop; the allocator re-checks the payload ceiling independently.
    fn emit_prim_string_concat(&mut self) -> Result<(), EmitError> {
        self.comment("__ml8_string_concat(a, b) -> string — total above the ceiling takes the OOM trap");
        // Locals: s_la@1, s_lb@2, s_tot@3, s_pa@4, s_db@5, s_i@6,
        //         s_msw@7, s_lsw@8; params a@9, b@10.
        self.begin_routine("__ml8_string_concat", 8, 2, true);
        let p_a = self.rparam(0);
        let p_b = self.rparam(1);
        // la = [a+4]; lb = [b+4].
        self.load_slot(p_a);
        self.il(2, "\tadd\tft,4");
        self.load_word_ft();
        self.store_ft_slot(1);
        self.load_slot(p_b);
        self.il(2, "\tadd\tft,4");
        self.load_word_ft();
        self.store_ft_slot(2);
        // sum = la + lb (16-bit add; the wrap is detected below).
        self.load_slot(2);
        self.il(1, "\tld\tbc,ft"); // BC = lb
        self.load_slot(1);
        self.il(2, "\tadd\tft,bc"); // FT = la+lb
        self.store_ft_slot(3);
        // Wrap: sum < la (unsigned) ⟺ the sum passed 65,535 → trap.
        self.il(2, "\tpick\tde,1");
        self.il(1, "\tld\tft,de");
        self.il(1, "\tld\tbc,ft"); // BC = la
        self.load_slot(3);
        self.il(1, "\tcmp\tft,bc");
        self.jump(Jump::Jcc("ltu".into(), "ml8_trap_oom".into()));
        // Ceiling: sum > 65,533 → trap (the format bound on content).
        self.load_slot(3);
        self.il(4, "\tld\tbc,$FFFD"); // 65,533
        self.il(1, "\tcmp\tft,bc");
        self.jump(Jump::Jcc("gtu".into(), "ml8_trap_oom".into()));
        // p = alloc({0, sum+2}) — sum+2 ≤ 65,535 here (no wrap); the
        // allocator rejects payloads above 65,531 (sum ≥ 65,530).
        self.load_slot(3);
        self.il(2, "\tadd\tft,2");
        self.store_ft_slot(8);
        self.il(4, "\tld\tft,$0000");
        self.store_ft_slot(7);
        self.rcall("ml8_alloc", &[(7, 2)]);
        self.to_slot(&VRef::FT, 4)?;
        // [p+4..5] = sum.
        self.load_slot(3);
        self.il(2, "\tpick\tde,4");
        self.il(2, "\tadd\tde,4");
        self.il(4, "\tld\t(de),ft");
        // Copy #1: a's bytes → p+6.
        self.load_slot(4);
        self.il(2, "\tadd\tft,6");
        self.store_ft_slot(5);
        self.emit_block_copy(5, p_a, 1, 6);
        // Copy #2: b's bytes → p+6+la.
        self.load_slot(1);
        self.il(1, "\tld\tbc,ft"); // BC = la
        self.load_slot(4);
        self.il(2, "\tadd\tft,6");
        self.il(2, "\tadd\tft,bc");
        self.store_ft_slot(5);
        self.emit_block_copy(5, p_b, 2, 6);
        // Return p (Word).
        self.load_slot(4);
        self.emit_epilogue(ValueClass::Word, &VRef::FT)?;
        self.ctx = None;
        self.blank();
        Ok(())
    }

    /// __ml8_file_alloc() -> file — allocate/zero the handle block: header
    /// + the 28-byte kernel file struct (payload = 28; BSS_S placement keeps
    /// it ≥ $4000, the kernel-invisible-below rule). The kernel re-clears
    /// and fills the struct on open; the zero-fill gives a deterministic
    /// state before that (volume pointer = 0).
    fn emit_prim_file_alloc(&mut self) -> Result<(), EmitError> {
        self.comment("__ml8_file_alloc() -> file — zeroed 28-byte kernel-struct block");
        // Locals: s_p@1, s_msw@2, s_lsw@3; param unit@4.
        self.begin_routine("__ml8_file_alloc", 3, 1, true);
        // p = alloc({0, 28}).
        self.il(4, "\tld\tft,$001C"); // 28
        self.store_ft_slot(3);
        self.il(4, "\tld\tft,$0000");
        self.store_ft_slot(2);
        self.rcall("ml8_alloc", &[(2, 2)]);
        self.to_slot(&VRef::FT, 1)?;
        // Zero the payload [p+4, p+32): DE walker + the DJ F counter
        // (28 ≤ 255; the stepped store preserves F, DJ tests its own result).
        self.il(2, "\tpick\tde,1");
        self.il(2, "\tadd\tde,4");
        self.il(2, "\tld\tt,$00");
        self.il(2, "\tld\tf,$1C"); // 28
        let l_zero = self.fresh();
        self.label(l_zero.clone());
        self.il(1, "\tld\t(de+),t");
        self.il(2, format!("\tdj\tf,{}", l_zero));
        // Return p (Word).
        self.load_slot(1);
        self.emit_epilogue(ValueClass::Word, &VRef::FT)?;
        self.ctx = None;
        self.blank();
        Ok(())
    }

    /// __ml8_file_ptr(f) -> u16 — the handle's payload/struct address
    /// (block+4): the pointer the file syscalls take (≥ $4000 by placement).
    fn emit_prim_file_ptr(&mut self) -> Result<(), EmitError> {
        self.comment("__ml8_file_ptr(f) -> u16 — the struct address (block+4)");
        self.begin_routine("__ml8_file_ptr", 0, 1, false);
        let p = self.rparam(0);
        self.load_slot(p);
        self.il(2, "\tadd\tft,4");
        self.emit_epilogue(ValueClass::Word, &VRef::FT)?;
        self.ctx = None;
        self.blank();
        Ok(())
    }

    /// __ml8_cmdline_buffer() -> u16 — the address of the 256-byte BSS_S
    /// buffer KGetCommandLine fills (§3.4).
    fn emit_prim_cmdline_buffer(&mut self) -> Result<(), EmitError> {
        self.comment("__ml8_cmdline_buffer() -> u16 — the 256-byte BSS_S command-line buffer");
        self.begin_routine("__ml8_cmdline_buffer", 0, 1, false);
        self.il(4, "\tld\tft,ml8_cmdline_buf");
        self.emit_epilogue(ValueClass::Word, &VRef::FT)?;
        self.ctx = None;
        self.blank();
        Ok(())
    }

    /// __ml8_sys_exit() -> unit — the shared exit path: restore the entry
    /// SPs then SYS KExit (non-returning; brief §3.6). `ml8_exit` is the
    /// startup fall-through's label — the same sequence Sys.exit and the
    /// normal return take; the epilogue below is unreachable defence.
    fn emit_prim_sys_exit(&mut self) -> Result<(), EmitError> {
        self.comment("__ml8_sys_exit() — restore entry SPs, SYS KExit (non-returning)");
        // Param cell: unit@1 (the caller pushes it; KExit never returns,
        // but the frame discipline keeps the defensive epilogue honest).
        self.begin_routine("__ml8_sys_exit", 0, 1, false);
        self.il(5, "\tjal\tml8_exit");
        self.end_routine();
        Ok(())
    }

    // -- conversion functions ----------------------------------------------------------

    /// Emit `ml8_builtin_{name}` for a conversion used as a value (the stage
    /// wrappers call these directly — the M5-compiled stdlib must match the
    /// same labels).
    fn emit_conversion_fn(
        &mut self,
        from: crate::core::CoreScalar,
        to: crate::core::CoreScalar,
    ) -> Result<(), EmitError> {
        // Find the builtin carrying these endpoints (its label is the
        // interface — first match in creation order, deterministic).
        let mut label = None;
        for b in &self.prog.builtins {
            if b.conv == Some((from, to)) {
                label = Some(b.label.clone());
                break;
            }
        }
        let label = label.unwrap_or_else(|| {
            format!("ml8_builtin_{}_to_{}", from.name(), to.name())
        });
        let from_cells = match from {
            crate::core::CoreScalar::Int(crate::core::IntTy::I32 | crate::core::IntTy::U32) => 2,
            _ => 1,
        };
        let to_d = matches!(to, crate::core::CoreScalar::Int(crate::core::IntTy::I32 | crate::core::IntTy::U32));
        self.comment(&format!("{label}: flat conversion {} -> {} (value-use target)", from.name(), to.name()));
        // Reserved: 2 locals when the target is 32-bit (the dst pair).
        self.begin_routine(&label, if to_d { 2 } else { 0 }, from_cells, false);
        let src = if from_cells == 2 {
            VRef::Pair32(self.rparam(0))
        } else {
            VRef::Slot(self.rparam(0))
        };
        let res = self.convert_seq(&src, from, to)?;
        let class = if to_d {
            ValueClass::Double
        } else if matches!(to, crate::core::CoreScalar::Char)
            || matches!(to, crate::core::CoreScalar::Int(crate::core::IntTy::I8 | crate::core::IntTy::U8))
        {
            ValueClass::Byte
        } else {
            ValueClass::Word
        };
        self.emit_epilogue(class, &res)?;
        self.ctx = None;
        self.blank();
        Ok(())
    }
}

impl<'p> Emitter<'p> {
    /// Load the word at [slot + off] into FT (slot holds a pointer).
    fn load_at_off(&mut self, s: u16, off: u16) {
        self.il(2, format!("\tpick\tde,{}", s));
        self.il(1, "\tld\tft,de");
        self.il(4, format!("\tadd\tft,{}", fmt16(off)));
        self.load_word_ft(); // K5: general-pair borrow load
    }

    // -- eqseq / ordstr ----------------------------------------------------------------

    /// ml8_eqseq(pa, pb, n) -> bool T — the unsigned-byte content loop
    /// (iterative; the caller checked the lengths).
    fn emit_eqseq(&mut self) -> Result<(), EmitError> {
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
    fn emit_ordstr(&mut self) -> Result<(), EmitError> {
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

    // -- arithmetic helpers ----------------------------------------------------------------

    /// ml8_mul16(a, b) -> FT — the low 16 bits of the product (shift-add).
    fn emit_mul16(&mut self) -> Result<(), EmitError> {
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
    fn emit_mul16w(&mut self) -> Result<(), EmitError> {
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
    fn emit_mul32(&mut self) -> Result<(), EmitError> {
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
    fn emit_udiv_core(&mut self, label: &str, want: u8) {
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
    fn emit_sdiv16(&mut self) -> Result<(), EmitError> {
        self.comment("ml8_sdiv16(a, b) -> FT — signed division, truncation toward zero");
        // Locals: sa@1, sb@2, aa@3, bb@4, qs@5; params a@6, b@7. Calls udiv16.
        self.begin_routine("ml8_sdiv16", 5, 2, true);
        let a = self.rparam(0);
        let b = self.rparam(1);
        // sa = (a >> 15) & 1 → 0/1.
        self.emit_sign_bit(a, 1);
        self.emit_sign_bit(b, 2);
        // aa = sa ? −a : a.
        self.emit_cond_negate(a, 1, 3, 4);
        // bb = sb ? −b : b.
        self.emit_cond_negate(b, 2, 5 - 1, 5 - 0);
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

    fn emit_smod16(&mut self) -> Result<(), EmitError> {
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
    fn emit_cond_negate(&mut self, sm: u16, sgn: u16, dm: u16, dl: u16) {
        // NOTE: for 16-bit values sm is the single source slot and dm/dl
        // collapse — callers pass (slot, sgn, dst, dst).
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
        let _ = dl;
    }

    // -- 32-bit division ----------------------------------------------------------------------

    fn emit_udiv32(&mut self) -> Result<(), EmitError> {
        self.emit_udiv32_core("ml8_udiv32", 0);
        Ok(())
    }

    fn emit_umod32(&mut self) -> Result<(), EmitError> {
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

    fn emit_sdiv32(&mut self) -> Result<(), EmitError> {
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

    fn emit_smod32(&mut self) -> Result<(), EmitError> {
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

    /// The 32-bit sign bit = bit 31 = bit 7 of the MSW's high byte.
    fn emit_sign_bit32(&mut self, msw: u16, dst: u16) {
        self.il(2, format!("\tpick\tde,{}", msw));
        self.il(1, "\tld\tft,de");
        self.il(1, "\tld\tt,f");
        self.il(2, "\tand\tt,$80");
        self.il(2, "\tcmp\tt,$00");
        self.il(2, "\tld\tt,$00");
        let l_z = self.fresh();
        self.jump(Jump::Jcc("eq".into(), l_z.clone()));
        self.il(2, "\tld\tt,$01");
        self.label(l_z);
        // F-as-data hygiene (see emit_sign_bit): the slot holds exactly 0/1.
        self.il(2, "\tld\tf,$00");
        self.store_ft_slot(dst);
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

    fn emit_shift32(&mut self, op: crate::core::CoreBinOp) -> Result<(), EmitError> {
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

    // -- extern wrappers ------------------------------------------------------------------

    /// Emit the ABI wrapper for an `extern` declaration (brief §3.4, task 8 —
    /// the pinned dual-ABI sequence): internal-ABI entry (args in DE frame
    /// cells, HL = internal link) → `push hl` saves the internal link →
    /// standard HL-stack params pushed in reverse declaration order (wide
    /// params: high word first — the hand-written callee consumes/discards
    /// them) → standard register params per the T/B/C/D/E lanes and FT/BC/DE
    /// pairs (D1: a register byte carries only its 8 bits; D2: the first
    /// unplaceable param starts the stack phase; M1: the FT-resident
    /// placements load last; M6.1/MAJOR-1: the D/E-lane bytes park in H/L
    /// across the ring reads and restore after phase B, and the DE-pair load
    /// is the last ring read before the call) → `JAL extern` → `pop hl`
    /// restores the internal link → the result maps through unchanged (FT /
    /// T / `FT:FT'` are identical in both conventions) → the internal DE
    /// argument cells pop in the epilogue → `J (HL)`. The wrapper is
    /// non-leaf and preserves the internal link across the standard call.
    fn emit_extern_wrapper(&mut self, eid: ExternId) -> Result<(), EmitError> {
        let x = self.extern_at(eid);
        let label = x.label.clone();
        let name = x.name.clone();
        let ty = x.ty.clone();
        let (params, _ret) = self.peel_arrow(&ty, &format!("extern `{name}`"), x.span)?;
        // Cell counts and signedness per param.
        let cells: Vec<u16> = params.iter().map(|p| self.cells_of(p)).collect();
        let sizes: Vec<u16> = params
            .iter()
            .map(|p| match p {
                CoreType::Int(t) => t.size(),
                CoreType::Char | CoreType::Bool => 1,
                _ => 0,
            })
            .collect();
        let signed: Vec<bool> = params
            .iter()
            .map(|p| matches!(p, CoreType::Int(crate::core::IntTy::I8 | crate::core::IntTy::I16 | crate::core::IntTy::I32)))
            .collect();

        // -- the standard assignment (argabi rules) --
        #[derive(Clone, Copy, Debug, PartialEq)]
        enum Place {
            Lane(u8),   // 1=T 2=B 3=C 4=D 5=E
            Pair(u8),   // 0=FT 1=BC 2=DE
            Ladder,     // wide FIRST param: MSW in FT, LSW on the FT stack
            Stack,      // HL-stack phase
            Unit,       // unit param: carries no bits — no lane, no word (M1 audit)
        }
        let mut places: Vec<Place> = vec![];
        let mut claimed = [false; 6]; // lanes 1..5
        let mut cursor: u8 = 0;
        let mut stack_phase = false;
        for (i, &size) in sizes.iter().enumerate() {
            if size == 0 {
                // A unit parameter carries no bits: nothing to place (v1 —
                // the internal arg cell still exists; the standard side
                // sees no lane and no stack word).
                places.push(Place::Unit);
                continue;
            }
            if stack_phase {
                places.push(Place::Stack);
                continue;
            }
            match size {
                1 => {
                    let mut found = None;
                    for l in (cursor + 1)..=5u8 {
                        if !claimed[l as usize] {
                            found = Some(l);
                            break;
                        }
                    }
                    match found {
                        Some(l) => {
                            claimed[l as usize] = true;
                            cursor = l;
                            places.push(Place::Lane(l));
                        }
                        None => {
                            stack_phase = true;
                            places.push(Place::Stack);
                        }
                    }
                }
                2 => {
                    // First free pair: FT (T free), BC (B+C free), DE (D+E free).
                    if !claimed[1] {
                        claimed[1] = true;
                        cursor = cursor.max(1);
                        places.push(Place::Pair(0));
                    } else if !claimed[2] && !claimed[3] {
                        claimed[2] = true;
                        claimed[3] = true;
                        cursor = cursor.max(3);
                        places.push(Place::Pair(1));
                    } else if !claimed[4] && !claimed[5] {
                        claimed[4] = true;
                        claimed[5] = true;
                        cursor = cursor.max(5);
                        places.push(Place::Pair(2));
                    } else {
                        stack_phase = true;
                        places.push(Place::Stack);
                    }
                }
                _ => {
                    // 32-bit: only the FIRST param keeps the FT ladder; any
                    // other wide param cannot be placed → stack phase (D2).
                    if i == 0 && !claimed[1] {
                        claimed[1] = true;
                        cursor = 1;
                        places.push(Place::Ladder);
                    } else {
                        stack_phase = true;
                        places.push(Place::Stack);
                    }
                }
            }
        }
        // Param cell offsets (internal ABI: param j's cells at slot off+1..).
        let mut offs: Vec<u16> = vec![0; params.len()];
        let mut acc = 0u16;
        for (j, c) in cells.iter().enumerate() {
            offs[j] = acc;
            acc += c;
        }
        let a_cells = acc;

        self.comment(&format!(
            "{label}: extern wrapper for `{name}` — internal ABI in, standard RC800 ABI out (the pinned dual-ABI sequence)"
        ));
        self.code.label(label);
        // (1) Internal entry: args in DE frame cells at slots 1..A; HL = internal link.
        // (2) Save the internal link on the HL stack.
        self.il(1, "\tpush\thl");
        // (3) HL-stack params in reverse declaration order (wide: high word first).
        for j in (0..params.len()).rev() {
            if places[j] != Place::Stack {
                continue;
            }
            let slot = offs[j] + 1;
            match sizes[j] {
                1 => {
                    self.il(2, format!("\tpick\tde,{}", slot));
                    self.il(1, "\tld\tt,e");
                    if signed[j] {
                        self.il(1, "\text");
                    } else {
                        self.il(2, "\tld\tf,$00");
                    }
                    self.il(1, "\tld\thl,ft");
                    self.il(1, "\tpush\thl");
                }
                2 => {
                    self.il(2, format!("\tpick\tde,{}", slot));
                    self.il(1, "\tld\tft,de");
                    self.il(1, "\tld\thl,ft");
                    self.il(1, "\tpush\thl");
                }
                _ => {
                    // Wide: high word first, low word last (closest to the RA).
                    self.il(2, format!("\tpick\tde,{}", slot));
                    self.il(1, "\tld\tft,de");
                    self.il(1, "\tld\thl,ft");
                    self.il(1, "\tpush\thl");
                    self.il(2, format!("\tpick\tde,{}", slot + 1));
                    self.il(1, "\tld\tft,de");
                    self.il(1, "\tld\thl,ft");
                    self.il(1, "\tpush\thl");
                }
            }
        }
        // (4) Register params per the lanes/pairs (D1: bytes carry 8 bits).
        // M1: TWO PHASES — every transfer that routes through T/FT (the lane
        // loads stage through T; the BC pair uses FT as its transfer hub)
        // runs FIRST, and the FT-resident placements (lane T, the FT pair,
        // the wide ladder) load LAST. The old single declaration-order loop
        // clobbered an earlier FT-resident param with a later transfer
        // (u16 -> u16: FT = a, then FT = b loses a). The FT-resident
        // placements are mutually exclusive (each claims lane T), so phase
        // B loads at most one param.
        // M6.1 (MAJOR-1): two further clobber fixes ride on top of the M1
        // ordering. Every ring read (`pick de,k`) rewrites the WHOLE DE pair,
        // and a lane store into D/E is likewise rewritten by the next ring
        // read — while the FT-resident load must stay last (its T/FT writes
        // would clobber any lane load that ran after it). So:
        //   * the DE-pair load is DEFERRED out of phase 0 to the very last
        //     ring read before `jal` (block 4c) — nothing after it writes DE,
        //     and the standard callee preserves DE (callee-saved), so the
        //     value survives the call;
        //   * the D/E-lane bytes PARK in H/L instead of storing into D/E
        //     (below) — H/L survive every ring read and all of phase B (which
        //     writes DE/T/F/BC and the FT ring only), and the restore block
        //     (4b) puts them into D/E after phase B.
        // The two fixes never meet in one wrapper: the DE pair claims lanes
        // D+E, so a signature placing DE can place no D/E lane and vice
        // versa (claimed lanes are monotonic and ascending). Reordering alone
        // cannot fix the lane case (the constraint cycle of the MAJOR-1
        // record); the park/restore route adds instructions ONLY to wrappers
        // that actually place a D/E lane, and touches no stack (the HL stack
        // layout at `jal` is byte-identical to the unparked case).
        for phase in [0u8, 1] {
            for (j, place) in places.iter().enumerate() {
                let ft_resident =
                    matches!(place, Place::Lane(1) | Place::Pair(0) | Place::Ladder);
                if (ft_resident as u8) != phase {
                    continue;
                }
                let slot = offs[j] + 1;
                match place {
                    Place::Lane(l) => {
                        self.il(2, format!("\tpick\tde,{}", slot));
                        self.il(1, "\tld\tt,e");
                        if *l == 2 {
                            self.il(1, "\tld\tb,t");
                        } else if *l == 3 {
                            self.il(1, "\tld\tc,t");
                        } else if *l == 4 {
                            // M6.1: PARK in H — the store into D would not
                            // survive the next ring read (a `pick de,k`
                            // rewrites the whole DE pair). H/L are dead
                            // scratch here: the internal link rides the HL
                            // stack (saved above) and step 3's pushes already
                            // ran. Restored by block 4b after phase B.
                            self.il(1, "\tld\th,t");
                        } else if *l == 5 {
                            self.il(1, "\tld\tl,t"); // M6.1: PARK in L
                        }
                        // l == 1 (lane T): the byte stays in T — that IS the
                        // FT-resident phase-B placement.
                    }
                    Place::Pair(0) => {
                        self.il(2, format!("\tpick\tde,{}", slot));
                        self.il(1, "\tld\tft,de");
                    }
                    Place::Pair(1) => {
                        self.il(2, format!("\tpick\tde,{}", slot));
                        self.il(1, "\tld\tft,de");
                        self.il(1, "\tld\tbc,ft");
                    }
                    // M6.1: DEFERRED — the DE-pair load is emitted in block
                    // 4c, after phase B (the last ring read before `jal`);
                    // here a phase-B `pick de,k` would rewrite the whole DE
                    // pair and lose the value. Mutually exclusive with the
                    // D/E-lane placement (the DE pair claims lanes D+E), so
                    // 4c never shares a wrapper with the 4b restore.
                    Place::Pair(2) => {}
                    // Unreachable: only pairs FT/BC/DE (0..=2) are placed.
                    Place::Pair(_) => {}
                    Place::Ladder => {
                        // LSW onto the FT stack first, MSW left in FT.
                        self.il(2, format!("\tpick\tde,{}", slot + 1));
                        self.il(1, "\tld\tft,de");
                        self.il(1, "\tpush\tft");
                        self.il(2, format!("\tpick\tde,{}", slot));
                        self.il(1, "\tld\tft,de");
                    }
                    Place::Stack | Place::Unit => {}
                }
            }
        }
        // (4b) M6.1: the D/E-lane restore — after phase B, before the call.
        // Exact sequence (only wrappers that parked a D/E lane pay for it):
        //
        //   exg ft,hl   ; FT <- the parked bytes (F = H = the D-lane byte,
        //                T = L = the E-lane byte); HL <- the FT-resident value
        //   ld  e,t     ; [E lane only] E = the parked E byte — BEFORE T is
        //                reused by the D restore
        //   ld  t,f     ; T = the parked D byte
        //   ld  d,t     ; D = the parked D byte
        //   exg ft,hl   ; FT <- the FT-resident value, restored byte-exact
        //
        // Invariants: the double EXG round-trips the FT-resident value through
        // HL untouched — byte-exact for all three phase-B shapes (lane T:
        // (F:T), the FT pair, the ladder MSW) — so the restore's T/F writes
        // never clobber it, and the parked bytes never route through T while
        // a live FT-resident value sits there. EXG is a pure register
        // exchange: no stack cell, no flag, no ring SP is written, so the
        // HL-stack layout at `jal` is exactly the standard-ABI one (stack
        // params, then the internal link — the parks rode in REGISTERS, not
        // cells), the ladder's FT-ring cell protocol is untouched, and BC /
        // the stack-param words survive. The D/E values then ride `jal` in
        // callee-saved DE (the standard convention). Lane claims ascend, so a
        // parked E always comes with a parked D — an E-only park cannot arise
        // from the table. The D store is unconditional inside the
        // `parked_d || parked_e` guard for that reason; the only shape it
        // could write past is that unreachable E-only case (harmless), and a
        // wrapper that placed no D/E lane never enters the block at all.
        let parked_d = places.contains(&Place::Lane(4));
        let parked_e = places.contains(&Place::Lane(5));
        if parked_d || parked_e {
            self.il(1, "\texg\tft,hl");
            if parked_e {
                self.il(1, "\tld\te,t");
            }
            self.il(1, "\tld\tt,f");
            self.il(1, "\tld\td,t");
            self.il(1, "\texg\tft,hl");
        }
        // (4c) M6.1: the DE-pair load — the LAST ring read before `jal`.
        // Nothing between here and the call writes DE, and the standard
        // callee preserves DE (callee-saved, including stack values), so the
        // value survives to the callee. The frame slot is unchanged (SP_DE
        // never moves inside the wrapper body), so the read sees the same
        // cell the phase-0 position would have.
        if let Some(pj) = places.iter().position(|p| *p == Place::Pair(2)) {
            let slot = offs[pj] + 1;
            self.il(2, format!("\tpick\tde,{}", slot));
        }
        // (5) The standard call. The hand-written callee consumes/discards
        // its HL-stack params before returning (the pinned contract).
        self.il(5, format!("\tjal\t{name}"));
        // (6) Restore the internal link.
        self.il(1, "\tpop\thl");
        // (7) The result maps through unchanged (FT / T / FT:FT' identical in
        // both conventions); pop the internal DE argument cells and return.
        for _ in 0..a_cells {
            self.il(1, "\tpop\tde");
        }
        self.il(1, "\tj\t(hl)");
        self.blank();
        Ok(())
    }

    /// Emit every arithmetic helper the program needs (fixed order for
    /// determinism). The dependency closure matters: `smod16` calls
    /// `mul16`, `mul32` calls `mul16`+`mul16w`, and `smod32` calls
    /// `mul32`+`sdiv32` — each consumer drags its dependencies in.
    pub(crate) fn emit_arith_helpers(&mut self) -> Result<(), EmitError> {
        let need_mul16 =
            self.needs.mul16 || self.needs.mul32 || self.needs.div16 || self.needs.div32;
        let need_wide = self.needs.mul32 || self.needs.div32;
        if need_mul16 {
            self.emit_mul16()?;
        }
        if need_wide {
            self.emit_mul16w()?;
            self.emit_mul32()?;
        }
        if self.needs.div16 {
            self.emit_udiv_core("ml8_udiv16", 0);
            self.emit_udiv_core("ml8_umod16", 1);
            self.emit_sdiv16()?;
            self.emit_smod16()?;
        }
        if self.needs.div32 {
            self.emit_udiv32()?;
            self.emit_umod32()?;
            self.emit_sdiv32()?;
            self.emit_smod32()?;
        }
        if self.needs.shifts32 {
            self.emit_shift32(crate::core::CoreBinOp::Lsl)?;
            self.emit_shift32(crate::core::CoreBinOp::Lsr)?;
            self.emit_shift32(crate::core::CoreBinOp::Asr)?;
        }
        Ok(())
    }
}

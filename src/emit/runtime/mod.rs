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

use super::buf::Jump;
use super::layout::Family;
use super::EmitError;
use super::Emitter;

use startup::{MSG_DIV, MSG_OOM, MSG_SYS};

mod alloc;
mod arith;
mod conv;
mod eqord;
mod extern_wrapper;
mod primitives;
mod rcrt;
mod sections;
mod startup;
mod syscalls;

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
                let fam = self.needs.families.get(fi).expect("loop bound: fi < families.len()").clone();
                fi += 1;
                self.emit_family(&fam)?;
            }
            if self.needs.families.iter().any(|f| matches!(f, Family::Cl)) {
                while ci < self.needs.cl_codes.len() {
                    let fid = *self.needs.cl_codes.get(ci).expect("loop bound: ci < cl_codes.len()");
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

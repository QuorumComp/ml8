use crate::core::CoreStaticData;

use crate::emit::DEFAULT_HEAP_SIZE;
use crate::emit::Emitter;

use super::startup::{MSG_DIV, MSG_OOM, MSG_SYS};
use super::syscalls::{SYS_IMM_BASE, SYS_NAMES};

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
}

fn db_bytes(bytes: &[u8]) -> String {
    let mut s = String::new();
    for chunk in bytes.chunks(12) {
        let parts: Vec<String> = chunk.iter().map(|b| format!("${:02X}", b)).collect();
        s.push_str(&format!("\tDB\t{}\n", parts.join(",")));
    }
    s
}

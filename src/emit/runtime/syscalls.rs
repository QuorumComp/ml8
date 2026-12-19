use crate::emit::buf::Jump;
use crate::emit::EmitError;
use crate::emit::Emitter;

/// The kernel syscall immediates (abstract id → immediate = 8 + id; the
/// kernel's vector table starts at $0040 = SYS 8 and `SYS n` jumps to n*8).
pub(super) const SYS_IMM_BASE: u16 = 8;
pub(super) const SYS_NAMES: [&str; 19] = [
    "RESET", "CLEARSCREEN", "TEXTSETATTRIBUTES", "CHAROUT", "EXECUTE", "EXIT", "DBGCHAROUT",
    "CHARIN", "GETBLOCKDEVICE", "GETVOLUME", "OPENDIRECTORY", "READDIRECTORY", "PRINTERROR",
    "GETCOMMANDLINE", "OPENFILE", "CLOSEFILE", "READFILE", "CLOSEDIRECTORY", "GETKERNELVERSION",
];

impl<'p> Emitter<'p> {
    // -- raw stubs -------------------------------------------------------------------

    /// raw.peek8 : u16 -> u8 — the byte at the address (no bounds guarantee).
    pub(super) fn emit_raw_peek8(&mut self) -> Result<(), EmitError> {
        self.comment("ml8_ns_raw_peek8(addr) -> u8 — data byte at the address");
        self.begin_routine("ml8_ns_raw_peek8", 0, 1, false);
        let p = self.rparam(0);
        self.load_slot(p);
        self.il(1, "\tld\tt,(ft)"); // LD T,(FT) — native hub-byte load
        self.end_routine();
        Ok(())
    }

    /// raw.poke8 : u16 -> u8 -> unit — write the byte.
    pub(super) fn emit_raw_poke8(&mut self) -> Result<(), EmitError> {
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
    pub(super) fn emit_raw_addr_of(&mut self) -> Result<(), EmitError> {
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
    pub(super) fn emit_raw_syscall(&mut self) -> Result<(), EmitError> {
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
        // returning through its own epilogue copy). Driven by SYS_NAMES —
        // the same table the EQU block is generated from.
        for (i, name) in SYS_NAMES.iter().enumerate() {
            self.comment(format!("stub {i}: SYS {} ({})", SYS_IMM_BASE + i as u16, name));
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
}

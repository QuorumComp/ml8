use crate::emit::frame::VRef;
use crate::emit::layout::ValueClass;
use crate::emit::buf::Jump;
use crate::emit::EmitError;
use crate::emit::Emitter;

impl<'p> Emitter<'p> {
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
    pub(super) fn emit_primitives(&mut self) -> Result<(), EmitError> {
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

    /// __ml8_file_alloc() -> file — allocate/zero the handle block:
    /// header + the 28-byte kernel file struct (payload = 28; BSS_S
    /// placement keeps it ≥ $4000, the kernel-invisible-below rule). The
    /// kernel re-clears and fills the struct on open; the zero-fill gives
    /// a deterministic state before that (volume pointer = 0).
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
}

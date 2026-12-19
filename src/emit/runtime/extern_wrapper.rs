use crate::core::{CoreType, ExternId};

use crate::emit::EmitError;
use crate::emit::Emitter;

impl<'p> Emitter<'p> {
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
    pub(super) fn emit_extern_wrapper(&mut self, eid: ExternId) -> Result<(), EmitError> {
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
}

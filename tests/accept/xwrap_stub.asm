; xwrap_stub.asm — M4 carry-forward runtime witness (b): hand-written stubs
; for the externs declared in tests/accept/xwrap.ml8, linked alongside the
; emitted wrapper object via `ml8 build`. Each stub implements the pinned
; standard-ABI callee contract (brief §3.4, M4 dispositions N5/N6):
; CONSUME every HL-stack param word before returning, so the wrapper's
; `pop hl` finds the saved internal link where it expects it.
;
; The M6.1 hotfix (MAJOR-1) extends the witness with two more stubs —
; `mix` (the DE-pair case) and `lanes` (the D/E-lane case); see below.
;
; The register-side entry state is the wrapper's placement (emit/runtime.rs
; emit_extern_wrapper): a wide FIRST param rides the FT ladder (MSW in FT,
; its LSW committed to the FT-ring cell Stack[SP_FT+1] by the wrapper's
; `push ft`); byte lanes stage through T (their neighbouring half is
; don't-care per D1 — the stub normalises F); every param past the first
; unplaceable one starts the HL-stack phase, pushed high word first / low
; word last (a wide spill puts the LOW word on top, closest to the return
; address — N6); the return address rides HL (JAL wrote it — it is NOT on
; the stack). The swap-pop consumption idiom (REFERENCE.md, Stack
; Parameters): `swap hl` parks RA and brings the word into HL; `pop hl`
; discards the word and reloads RA.
	EXPORT	spill3
	EXPORT	combine
	EXPORT	mix
	EXPORT	lanes
	SECTION	"Stub",CODE

; spill3 : u8 -> i32 -> u16 -> u16
; at entry: T = p0 (lane T, the FT-resident phase-B load), F = don't-care,
; the HL stack from the top: p1's LOW word, p1's HIGH word (the wide i32
; spill, N6 order), p2's single word, the saved internal link. Result:
; p0 + p1-low + p2 — every consumed word contributes except the high word
; (consumed, unused: the N6 ordering witness proper rides `combine`).
spill3:
	ld	f,$00		; normalise the byte lane's don't-care high half
	swap	hl		; HL = p1's low word (top), RA parked
	add	ft,hl		; FT = p0 + p1-low
	pop	hl		; discard the low word; HL = RA (N5)
	swap	hl		; HL = p1's high word
	pop	hl		; discard the high word; HL = RA (N5)
	swap	hl		; HL = p2's single spilled word
	add	ft,hl		; FT += p2
	pop	hl		; discard the word; HL = RA
	j	(hl)

; combine : i32 -> i32 -> i32
; at entry: FT = the high word of p0 (the ladder; its low word sits in the
; FT-ring cell Stack[SP_FT+1]); the SECOND i32 spilled to the HL stack —
; top word = the LOW word, next = the HIGH word (N6), the saved internal
; link below. The stub returns p1 RECONSTRUCTED in the correct word order
; as the result ladder: low word into the FT-ring cell (STOW, over the
; wrapper's committed ladder cell), high word left in FT. Reading the
; words in the wrong order, or forgetting the STOW, prints a different
; value — the test operands keep high != low and the wrapper's committed
; low word (7's low half) differs from p1's low word.
combine:
	swap	hl		; HL = the low word (top), RA parked
	exg	ft,hl		; FT = the low word; the dead p0-high leaves FT
	stow	ft,1		; result LSW -> Stack[SP_FT+1] (the result-ladder cell)
	pop	hl		; discard the low word; HL = RA (N5)
	swap	hl		; HL = the high word
	exg	ft,hl		; FT = the high word = the result MSW
	pop	hl		; discard the high word; HL = RA (N5)
	j	(hl)

; mix : u16 -> u16 -> u16 -> u16 -> u16   (the M6.1 DE-PAIR witness — the
; recorded MAJOR-1 shape: FT/BC/DE + ONE spilled word)
; at entry: FT = p0, BC = p1, DE = p2 (the deferred last ring read — post-
; fix the value is intact; pre-fix the phase-B pick had rewritten DE to
; p0's cell and this stub printed exactly 8000), the HL stack from the top:
; p3's word (the single spill — pushed last, so it sits closest to the
; return address), the saved internal link. Result: p0+p1+p2+p3 = 10000
; for the distinct operands 1000/2000/3000/4000. The spilled word is
; consumed with the swap-pop idiom (N5) so the wrapper's `pop hl` finds
; the link.
mix:
	add	ft,bc		; FT = p0 + p1
	add	ft,de		; FT += p2 — the DE-pair witness proper
	swap	hl		; HL = p3 (top), RA parked
	add	ft,hl		; FT += p3
	pop	hl		; discard the word; HL = RA (N5)
	j	(hl)

; lanes : u8 -> u8 -> u8 -> u8 -> u8   (the M6.1 D/E-LANE witness)
; at entry (post-fix): T = p0, B = p1, C = p2, D = p3, E = p4 — the D/E
; bytes were parked in H/L across the ring reads and restored by the exg
; sandwich; pre-fix D/E held p0's cell bytes here. The stub computes an
; ASYMMETRIC weighted sum — Horner doublings weight T/B/C at 8/4/2 and the
; packed DE word at 256/1 — so any lane swap, clobber or misrestored byte
; changes the result (operands 1/2/4/8/16: 8*1+4*2+2*4+256*8+16 = 2088; a
; pure D/E transposition would give 24+4104 = 4128). No HL-stack params:
; the stack at entry holds only the saved internal link, untouched here —
; the wrapper's `pop hl` finds it directly.
lanes:
	ld	f,$00		; normalise the lane byte's don't-care high half
	add	t,t		; T = 2*p0
	add	t,b		; T = 2*p0 + p1
	add	t,t		; T = 4*p0 + 2*p1
	add	t,c		; T = 4*p0 + 2*p1 + p2
	add	t,t		; T = 8*p0 + 4*p1 + 2*p2  (24 for the test operands)
	add	ft,de		; FT += (D:E) = p3*256 + p4  ->  2088
	j	(hl)
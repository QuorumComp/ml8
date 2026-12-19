; xwrap_stub.asm — M4 carry-forward runtime witness (b): hand-written stubs
; for the externs declared in tests/accept/xwrap.ml8, linked alongside the
; emitted wrapper object via `ml8 build`. Both stubs implement the pinned
; standard-ABI callee contract (brief §3.4, M4 dispositions N5/N6):
; CONSUME every HL-stack param word before returning, so the wrapper's
; `pop hl` finds the saved internal link where it expects it.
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
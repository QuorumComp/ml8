; N5 witness: a hand-written extern routine MUST consume/discard its
; HL-stack params before returning (the pinned contract, brief §3.4) —
; otherwise the wrapper's `pop hl` (internal-link restore) pops a param
; word and the program returns through garbage.
;
; combine : i32 -> i32 -> i32 — the SECOND i32 cannot be placed in a
; register (D2), so the wrapper spills it to the HL stack: high word
; first, low word last (N6 order). The internal link sits BELOW the
; spilled words. The return address rides in the HL register (JAL wrote
; it), so each consumed cell is swapped with RA and popped back — the
; documented swap-pop consumption idiom (REFERENCE.md, Stack
; Parameters): after the two pops the link is the top cell for the
; wrapper's `pop hl`.
	EXPORT	combine
	SECTION	"Stub",CODE
combine:
	swap	hl		; RA <-> top stack word (the spilled low word)
	pop	hl		; discard the low word; HL = RA again
	swap	hl		; RA <-> next stack word (the spilled high word)
	pop	hl		; discard the high word; HL = RA
	ld	ft,$0000	; the stub's "result" (contract: FT)
	j	(hl)
# tools/probes — investigation corpus & one-off runners

Nothing in this directory is wired into any shipped harness (`cargo test`,
`tools/smoke.py`, `tools/acceptance.py`) — it is the evidence trail of the
F-3 investigation and the M4 runtime bring-up, kept for reproduction. Two
families live here:

1. **F-3 investigation corpus** (relocated at M5 acceptance, 2026-12-18,
   from ad-hoc scratch `tools/repro_*.ml8`, `~/.local/tmp/m5res/`) — the
   repro/characterization probes for the F-3 defect (heap corruption
   following TAIL-CALL consumption of a `Dir.list` result — see the M5
   acceptance record in `IMPLEMENTATION-PLAN.md`).
2. **M4 runner scripts** (relocated at M6b tidy-up, 2026-12-19, from
   `tools/` top level) — the emulator debug-protocol instruments behind the
   M4 runtime claims (see the second table below).

The permanent regression witnesses live in `tools/smoke/` (f3t1/f3t2/f3tq/
f3fc/f3t5); `tools/dbg_run.py` (top level) stays as the single-program
debug companion for both families.

**Status: F-3 CLOSED 2026-12-18** — root cause confirmed as F-1's phantom-arm
double release (the tail shape's pre-jump release runs while the retained list
head is still rc=2, so the dtor's non-dying decrement leaves T=1 = the Error
tag; the fall-through chain then re-released the live head through the wrong
family). The decisive fix is the M5.1 F-1 chain exit (attribution experiment:
a pre-fix tree carrying only the plans.rs change reproduces the fixed
behavior). Full record: `IMPLEMENTATION-PLAN.md` F-3 investigation. The
permanent regression witnesses now live in `tools/smoke/` (f3t1/f3t2/f3tq/
f3fc/f3t5); the probes below are the investigation corpus, kept for the
evidence trail.

**None of these programs is wired into any harness** (`cargo test`,
`tools/smoke.py`): the defect shapes fail or corrupt on pre-fix builds by
design and must not join the suite. Run them manually with `tools/dbg_run.py`
(`ML8_BIN=<compiler>` selects the build under test) when investigating.

**Long-stem caveat (reviewer LOW L4):** the kernel stages only short NP
stems — a stem over 7 characters draws `Error 03: Not available` at launch
(recorded boundary: the whole ≤7-char battery stages fine; an 8-char stem
already fails — M5.2 record, residual 4). `repro_tail2` / `repro_nontail2` /
`repro_tail_then_manual` stage as `REPRO_TAIL2` / `REPRO_NONTAIL2` /
`REPRO_TAIL_THEN_MANUAL` (11 / 14 / 22 characters) and trap before their
verdict prints: copy each to a short-stem alias (e.g. `rt2.ml8`, ≤7 chars)
before running under `dbg_run.py` / `dbg_run_patched.py`, and read any Error
03 as a staging artifact, not a probe result.

| Probe | Shape | Role in the characterization |
|---|---|---|
| `repro_tail2.ml8` | tail-consumer ×2 `Dir.list` | the residual defect shape itself (`2tail` in scratch) — pre-fix `14 65535`, post-fix `14 14` |
| `repro_nontail2.ml8` | non-tail consumer ×2 | control — clean on both builds (`14 14`): the non-tail release runs after the walk left every cell rc=1, so the phantom hits the immortal no-op guard |
| `repro_tail_then_manual.ml8` | tail-consumed listing, then manual open+scan with NO mid-scan client allocation | isolation — the manual scan stays clean |
| `q1.ml8` | tail ×1 → non-tail ×1 | single-tail poison — does ONE tail consumption poison the heap? Pre-fix `14 65535`, post-fix `14 14` |
| `t5.ml8` | tail ×5 (the `edr` shape) | stress — pre-fix: `Illegal Instruction at $179F` (hangs/crashes are the free-list-cycle/wild-link signatures); post-fix: `14 14 14 14 14` |
| `show1.ml8` | tail-consumer → show-consumer → tail-consumer | multi-consumer Dir shape — pre-fix lost all 14 entries (`14 \| 0 \| 14`); post-fix prints the full listing |
| `e1.ml8` | kernel-free Dir-like churn (Bytes.create + String.of_bytes + tuple cons), tail ×2 | discriminator — clean on BOTH builds (`41 41`): the phantom fires here too, but the corrupted continuation stayed dormant in this layout (the subsequent allocations fit before reaching the corrupted link) — the "layout luck" the M5 record noted, now explained |
| `e2.ml8` | as e1 but with `List.rev` per listing | discriminator variant (reversed spine) — clean on both (`41 41`) |
| `e3.ml8` | pure-ml8 + a 280-byte block held across the build + a mid-build syscall (`kernel_version`), tail ×2 | adds the Dir-struct-sized resident block and a syscall to the kernel-free shape — clean on both (`41 4100`) |
| `f3w2.ml8` | tail-consumed Dir.list, then a free-list integrity walk | the instrumented walker. NOTE: its pure-source marker blocks never reach the free list (a `raw.addr_of` read of a heap binder retains-orphan / move-evaporates it — the leak-class finding in the F-3 record), so the source-level seeds only walk the leaked marker's rc word (v1/v2 verdict artifact: `mn=1`). Use `dbg_run_patched.py` for the seeding instrument of record: it rewrites the emitted asm so both walks seed from `ml8_free_head`'s VALUE. HEAD verdict: 55-node chain, bad=0, all nodes inside the heap window; pre-fix: machine death mid-walk. |
| `dbg_run_patched.py` | — | INVESTIGATION-ONLY runner (scratch asm rewrite, never touches the compiler or anything shipped): dbg_run.py + the free-head seeding patch. Beware the emission idiom: `ld ft,label` loads the label ADDRESS (immediate); the word-load idiom the emitter itself uses in `ml8_alloc` is `ld bc,label` / `ld ft,(bc)`. |

## M4 runner scripts (evidence trail — relocated at M6b tidy-up, 2026-12-19)

The M4 record (IMPLEMENTATION-PLAN.md) lists the `tools/` probe scripts as
the M4 evidence trail and dispositions their prune/label at M6 tidy-up:
they are the emulator debug-protocol instruments behind the M4 runtime
bring-up (the R2-series runtime-escalation fixes, the register-stack/DE-ring
discipline, the trap/exit sequence). Investigation-only — none is wired into
a harness, all use absolute repo paths (moving them broke nothing), and they
predate `tools/harness.py` (which supersedes them for battery runs). Kept
here rather than deleted because the M4 record cites them by name.

| Script | Role in the M4 evidence trail |
|---|---|
| `crash_probe.py` | boot, break at the kernel's FailEntry, run a program, dump the register-stack state at the fault stop — the crash-class root-cause instrument (the M4 trap/fault-path findings) |
| `sp_probe.py` | boot, set `spbreak` on a register stack, run, dump state when an SP crosses a threshold — the ring-drift / depth-budget instrument (N9, the tail-loop zero-drift claims) |
| `step_life.py` | type a program name, Return, then single-step the whole small client lifecycle logging pc/bank/stack-pointers — the lifecycle-wide SP trace |
| `step_probe.py` | boot, break at a client address, run, single-step the exit path dumping stack pointers — the SP-restored→print→KExit order evidence (K4) |
| `step_watch.py` | run a raw-asm NP (argv[1]) to its forever-loop, single-step while watching SPs/interrupts — the hand-written-asm companion stepping tool |
| `sysexit_probe.py` | run a built .bin NP (argv[1]), break at the kernel SysExit, dump the register banks (ring cells), step the exit sequence — the SYS/KExit contract instrument |
| `type_sp.py` | boot (with/without `-u`), answer the menu, type characters WITHOUT Return polling the FT stack pointer — the keystroke/lifecycle SP-interleaving probe |

Usage notes: each takes its program/addresses via argv or env (read the
docstring header); `NO_U=1` disables the `-u` UART host where the script
honours it. For anything reproducible prefer `tools/dbg_run.py` (top level:
build + stage + run + capture in one command, `ML8_BIN` selects the compiler
under test, `BREAK_AT`/`SP_POLL`/`KERNEL_SYMS` cover the breakpoint/polling
uses these scripts pioneered).

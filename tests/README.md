# ml8 tests & acceptance map (M6)

This directory holds the Rust test suite (`cargo test`) and `accept/`, the
brief §6 acceptance programs. `tools/harness.py` is the shared emulator
harness; `tools/smoke.py` is the M2–M5 witness battery; `tools/acceptance.py`
is the §6 acceptance battery plus the M6 task 6 carry-forward runtime
witnesses; `tools/dbg_run.py` is the single-program debug companion.
`tools/probes/` holds the investigation-only corpus (F-3 repro programs +
the M4 runner scripts — provenance in `tools/probes/README.md`); nothing
there is wired into a harness. This file is the live acceptance map — it maps
every DESIGN-BRIEF §6 criterion to the programs/tests/harness commands that
witness it, and records the measured behaviour the plan handed to M6.

## Running everything

```sh
cd ml8
cargo test                          # the full suite (unit + golden + negative + CLI)
python3 tools/smoke.py              # the 33-run M2–M5 witness battery
python3 tools/acceptance.py         # the 15-run acceptance battery (§6 + task 6)
```

Prerequisites (checked by both harnesses, reported, never silently skipped):
a built emulator (`emulator/_build/default/hc800emulator.exe`), firmware
`_image_/{boot,kernel}.bin`, `hc800/data/font.bin`, the disk template
`sdcc/support/regression/ports/rc8/disk-base.img.xz`, `mcopy`/`mdir`
(mtools), `motorrc8`, `xlink` (ASMotor installed), and the `ml8` binary
(`target/debug/ml8`).

Env overrides: `HC800_EMULATOR`, `HC800_FW`, `HC800_FONT`, `HC800_DISK`,
`ML8_BIN`; the tool paths `ML8_MOTOR` / `ML8_XLINK` are consumed by
`ml8 build` itself.

Both harnesses: one emulator instance per battery (headless + fast + debug
port + `-u <scratch>` UART file-host capture), the real kernel booted from
the FAT volume, every run verified by a FRESH `Ready.` below the echoed
command (SYS KExit worked) plus the run's exact expectations; exit 0 iff
every expectation matched; emulator processes always terminated and counted
via `ps -eo comm` — and a NON-ZERO stale count now FAILS the battery (the
assertion, M6 review). A boot timeout dumps the emulator's stderr tail.
Scratch lives under `~/.local/tmp`.

## The product CLI

```
ml8 <file.ml8>                        parse + typecheck; AST dump + inferred types
ml8 --ast <file.ml8>                  parse only (golden regeneration)
ml8 --emit-asm <file.ml8> [-o out] [--heap N]     monomorphic ASMotor source
ml8 build <file.ml8> [-o <out.np>] [--heap N] [--map <file>] [--keep-asm]
        [extra.asm|extra.obj ...]     the full chain to a linked program image
```

`ml8 build` compiles (stdlib automatic), assembles with `motorrc8` and links
with `xlink -chc8s -fhc800 -sEntry -m <map>` — all tools invoked with
`current_dir` + relative names inside a scratch directory (xlink 1.3.4
mishandles absolute-path positional arguments), guarding that the image
exists and is non-empty. Default output: `<stem>.np` in the current
directory; default heap 32768. Exit codes: 0 success, 1 positioned compile
diagnostic, 2 usage/IO/tool failure. Covered end-to-end by `tests/build.rs`
(NP exists, map `Entry` at `$0000`, extra `.asm`/`.obj` linking, `--heap`,
`--keep-asm`, error paths) — and both harnesses build exclusively through it.

## Acceptance map — brief §6 criteria → witnesses

| §6 | Criterion | Witness(s) | How it runs |
|---|---|---|---|
| 1 | Pure functional: sort/fold/print a small list | `tests/accept/pure_sort.ml8` → `SYSPORT.NP` | `tools/acceptance.py` run `pure_sort`; expects the exact line `sorted:-8 -3 0 5 7 7 12 sum=20 len=7 pos=4 ns=3` + fresh `Ready.`. Unannotated recursive sort (inference), list ADT/match, two closures (fold/filter), generics at two concrete types (`List.fold_left`/`filter`/`length` on `list i8`, `List.length` on `list string`), heap + scope-exit RC. Inference/ADT/match/closure *language* coverage: `tests/typecheck.rs`, `tests/frontend.rs`. |
| 2 | Systems: cmdline path → read/dir → print | `tests/accept/sys_file.ml8` + `tests/accept/sys_dir.ml8` | acceptance runs `sys_file` + `sys_dir`; `sys_file` (arg `123.456`, a staged 300-byte pattern file) expects `PATH=123.456 LEN=300 RAWOK WALK=300` — `File.open`/`File.read`→`bytes`, `raw.addr_of`/`raw.peek8` content checks, mutable-global walk counter, `File.close`; `sys_dir` (arg `./`) expects `DIR=./ N=<root count> DATA=Y` — `Dir.list`, tuple destructuring, string equality, count computed by the harness from the staged volume (`mdir` summary), never hardcoded. The data-file name is LETTER-FREE on purpose: typed command-line letters arrive lowercased through the kernel key mapping (`123.BIN` echoes as `123.bin`; the FAT lookup itself is case-insensitive), digits/dots round-trip exactly. **Two programs, not one** — see "The 16 KiB CODE window" below. Only the volume ROOT is listed: a staged real subdirectory would hit the kernel-side directory anomalies (SUBDIR skipped / attr `$10`), which are recorded firmware follow-ups outside ml8 (M5 record). |
| 3 | Type inference errors are static errors | negative fixtures + CLI sweep | `tests/fixtures/m2/neg/*.ml8` (30 fixtures) with pinned per-class diagnostics (`tests/typecheck.rs::NEG_EXPECTED`); `tests/build.rs::cli_negative_sweep_positioned_exit_1` binds the PRODUCT binary: every fixture exits 1 with a positioned `path:line:col:` diagnostic; `cli_negative_signatures_reach_the_product_binary` re-checks representative signatures (string ceiling 65,533, mixed widths, non-exhaustive match); the emit-stage `frame too large` DE-frame budget diagnostic: `tests/emit.rs::budget_*`, `k9_wide_tail_budget_near_and_over_limit` and `tests/build.rs::build_cli_frame_too_large_is_a_compile_diagnostic`. |
| 4 | `list i8` byte-packed + instance sharing | golden layout tests | `tests/emit.rs::golden_list_i8_block_layout` (cell = tag + unboxed head byte + tail pointer word), `golden_shared_string_instance`, `reachability_skips_unreachable_code` (unused instances not emitted); mono sharing/instance tests in `tests/core.rs`. |
| 5 | O(1) tail loop + RC reuse + 1000-element list | `tail_accept.ml8`, `heap_reuse.ml8`, `list1000.ml8`, `cycle.ml8` | acceptance runs all four (details below; `cycle.ml8` is the M6 task 6(c) single-run alloc/free cycling witness under `--heap 1024`). |
| 6 | Traps + kernel exit | `tools/smoke/trap_{div,sys,oom}.ml8` | acceptance runs `trap_div`/`trap_sys`/`trap_oom` (the last under `--heap 512`), asserting the EXACT UART bytes `ml8: division by zero\n` / `ml8: invalid syscall\n` / `ml8: out of memory\n` captured from emulator stdout under `-u` + fresh `Ready.`. The SP-restored→print→`KExit` order: `tests/emit.rs::golden_trap_order_and_exact_messages` + `k4_exit_and_trap_paths_restore_sp_hl_safely`; divisor pre-check before any hardware divide: `golden_operator_lowering_witnesses` + `k3_divzero_traps_are_conditional_at_every_width`. Recursion overflow: left to the kernel (documented, not tested — brief §3.4). |
| 7 | Assembles/links/runs; dirty-RAM startup | every acceptance build + `dirty_pat.ml8` → `POSTD.NP` | every §6 build goes through `ml8 build` (motorrc8 + xlink) — `tests/build.rs` pins the link surface (map `Entry@$0000`). Dirty-RAM: `dirty_pat` allocates 40 blocks, releases them, then scribbles `0xA5` over every freed block's full 26-byte span (`{rc,size,next}` header + payload) via `raw.poke8`; the NEXT program (`POSTD.NP` = the smoke battery's verified `compute.ml8`) must still print its exact `OK` (screen + UART) — startup explicitly initialises every control word because the kernel neither zeroes nor loads `BSS_S`. The two-run sequence is the plan's sanctioned pattern; the debug-`poke` pre-launch variant was NOT used: client-bank memory inspection is the documented tooling gap (no client-bank breakpoints, `mem` reads of client banks return FF — F-3 record), so a physical poke could neither be aimed nor verified. Board spot-check remains the M7 manual gate. |

### §6 item 5 in detail (the probes)

**Tail-loop O(1)** — `tail_accept.ml8` runs a self-tail loop over **20,000**
iterations (≫ the 256-cell DE ring) and expects the exact line
`TAIL=20000`. Two witnesses:
- *structural*: `tests/emit.rs::golden_accept_tail_loop_zero_sp_drift` pins
  the zero-drift shape on this very program — per iteration the HL-stack ops
  balance (one `push hl` prologue vs the tail path's one `pop hl`) and the
  tail path's `LCR` release equals the prologue's contiguous frame
  allocation (N × `push de` ↔ `add t,N`), with the direct `j` self-target
  and no `jal` to itself;
- *runtime*: completion itself — any per-iteration drift would trip the
  kernel stack-overflow fault long before iteration 20,000.

**Heap reuse + free-list integrity (F-2/F-3 handoffs)** — `heap_reuse.ml8`
runs under `--heap 2048` and expects the exact line `REUSE-OK` (any failed
check prints `REUSE-BAD <n>` instead; an exhaustion traps with the exact OOM
message). Four phases, all deterministic (the first allocations of a run
come off the bump pointer contiguously; startup explicitly initialises the
control words):
1. *F-2 splice witness*: A(300)/B(50)/C(400) bump-contiguous (the recorded
   addresses CHECK the 306/56 stepping), A then B freed (list B→A), then
   D(60) forces a NON-HEAD first-fit split of A. The pinned contract — the
   split remainder is spliced at the FOUND position — is read back through
   `raw.peek8` at computed addresses: B's next-free link must equal the
   remainder's exact address (pre-F-2 this reads 0 — the orphaning
   re-anchor), the size fields survive the free overlay, D's rc/size are
   right, the remainder's link/size are right.
2. *Head-split reuse*: C, D freed; E(100) must land on C's block (address
   equality) and its remainder inherits D's block pointer and takes the
   head; D's link to B is intact — a four-node walk over the computed
   addresses.
3. *Phase 2b — the explicit free-list LENGTH + integrity walk* (the M5.1
   F-2 handoff, plan M6): after E's release the list is exactly the five
   nodes E → rem(C) → D → B → rem(A) → nil (mixed sizes 102/296/62/52/236,
   two split remainders, non-head-split history). E's own header (link +
   size) is read back, and a counted walk (`fl_walk`, reads every link
   field) pins the LENGTH at 5 — an orphaned remainder (the pre-F-2
   unconditional re-anchor) or a mis-spliced node counts wrong even when
   every individual address check passed.
4. *Churn*: 100 iterations × ~600 bytes allocated and released (~60 KB
   cumulative, 30× the heap) complete ONLY through free-list reuse — the
   sentinel is the reuse evidence (brief §6 item 5); without reuse the run
   traps OOM. Fragmentation under churn: see the measurement below.

**1000-element list** — `list1000.ml8` builds the list with a tail-recursive
accumulator (no deep recursion), builds it twice, then expects the exact
line `LEN=1000 SUM=500500 EQ=Y`: runtime length (u16), fold into an i32
(500,500 — beyond i16), structural equality across two independent 1000-node
spines (the spine-iterating equality path), and the 2×1000-cell destructor
worklist drain at scope exit (release never recurses over structure depth).
This is also the runtime half of the M6 task 6(d) SpineLoop depth witness:
the spine-loop release/equality path over the full 1000 nodes completes at
runtime with the expected output. The completion IS the depth witness — a
per-node recursive release could not finish inside the 256-cell DE ring (the
kernel stack-overflow fault would fire long before node 1000, and no fresh
`Ready.` would appear); the structural companions pin the plans themselves
(`tests/core.rs` destructor-plan/equality-plan non-recursion tests, the
`src/rc.rs` single-spine-loop contract).

## M6 task 6 carry-forward runtime witnesses (M4 INFO items + M5.2 I2)

The M4-review carry-forwards (plan M6 task 6(a)–(e), folded in at M4/M5.2
acceptance) — one acceptance-battery run each, exact expected output + a
fresh `Ready.`; the structural halves pin the emitted shapes against the
very acceptance sources. All four programs live in `tests/accept/` and run
through `python3 tools/acceptance.py`:

| Task | Witness | NP / heap | Expected exact lines | What it proves |
|---|---|---|---|---|
| 6(a) closure alloc/call/release | `closure_rt.ml8` | `CLOSRT.NP`, default | `CLO=12 43 15` then `CLO-OK` | Three escaping closure shapes — a returned lambda (`mkadd`), a returned lambda capturing a HEAP block (`mkb`), and a partial application (`add 7`) — allocate closure RECORDS (code field + captures), are called THROUGH the records (indirect `jal (ft)`), and release through the universal-family drain mid-run (K7: guard-cmp → dtor → leave-chain); `mkb`'s record owns a captured bytes block, so the drain exercises the nested child-release worklist pass. The post-drain allocations + content round-trip exercise the allocator post-drain: a corruption-class failure (double-release / ring drift) fails the content check or never reaches the sentinel, while a plain leak from a skipped destructor is NOT observable in this program's output under the default heap — the chain's shape is the structural golden's witness. Structural: `tests/emit.rs::m6b_closure_rt_record_alloc_indirect_call_k7`. |
| 6(b) extern wrapper runtime | `xwrap.ml8` + hand-written `xwrap_stub.asm` (linked via `ml8 build … xwrap_stub.asm` — the extras surface) | `XWRAP.NP`, default | `XW=5031 CB=16778240 MIX=10000 LN=2088` | The pinned dual-ABI sequence at runtime, one extern per placement class: `spill3 : u8 -> i32 -> u16 -> u16` places the u8 in lane T, spills the wide i32 as TWO HL-stack words (high first, low last — N6) plus the trailing u16 word, and the stub consumes all three with the swap-pop idiom (N5), returning p0+p1-low+p2 = 7+1024+4000 = 5031; `combine : i32 -> i32 -> i32` keeps the wide FIRST param on the FT ladder, spills the second, and the stub returns it RECONSTRUCTED in the correct word order as the result ladder (low word via `stow ft,1` into the FT-ring cell, high word in FT) = 16778240 ($01000400 — high ≠ low, so a wrong-order stub prints a different value; a non-consuming stub leaves the wrapper popping a spilled word instead of the link — garbage return, no fresh Ready); **M6.1**: `mix : u16 -> u16 -> u16 -> u16 -> u16` is the DE-PAIR case in its recorded MAJOR-1 shape (FT/BC/DE + ONE spill word; the stub sums the four distinct operands 1000+2000+3000+4000 = 10000 — pre-fix the phase-B pick left DE holding p0's cell and the run printed exactly 8000, the recorded defect arithmetic), and `lanes : u8*5` is the D/E-LANE case (all five byte lanes; the stub computes an asymmetric weighted sum — weights 8/4/2/256/1 over operands 1/2/4/8/16 = 2088 — so any lane swap, clobber or misrestored byte changes the output). Structural halves: `tests/emit.rs::m61_*` (five witnesses) + the inverted `de < ft` justification in the m1 golden + the N6 word-order assertion in `golden_extern_wrapper_dual_abi`. See the M6.1 note below. |
| 6(c) alloc/free cycling | `cycle.ml8` | `CYCLE.NP`, `--heap 1024` | `CYCLE-OK` | One run cycling allocations through the free list: 100 iterations × 3 mixed-size blocks (200/100/40 payload — totals 206/106/46, ~358 B/iteration, ~35.8 KB ≈ 35× the heap) complete ONLY through reuse (else OOM trap). The sizes DECREASE in allocation order — the measured fixed-point requirement (a request never splits a larger free block when its own exact-size block is further down the list); stable through 1000 iterations (~350× the heap) in measurement. A reversed-size shape (200/40/100) was measured to GROW and OOM under the same heap — mid-list splitting is real no-coalescing v1 behaviour, recorded in the fragmentation section below. |
| 6(e) fresh-argument idiom | `fresharg.ml8` | `FRSARG.NP`, `--heap 512` | `FRESH-OK` | The M5.2 lifetime rule at runtime: `let p = raw.addr_of (Bytes.create 18) in` poke the pattern through `p` → allocate same-size churn (4 × `Bytes.create 18` — an exact fit for the buffer's block) → read every pattern byte back. If the temp were released right after the `addr_of` call (the shape M5.2 removed), the first churn allocation would land exactly on the buffer and its marker write would corrupt the pattern (`FRESH-BAD <n>`); under the shipped discipline the buffer stays live through the whole body and all 18 bytes + the churn blocks' lengths read back exact. Structural: `tests/emit.rs::m52_r4_fresh_arg_temp_outlives_the_body` pins the emitted order. |
| 6(d) SpineLoop depth | `list1000.ml8` (rides §6 item 5 above) | `LIST1K.NP`, default | `LEN=1000 SUM=500500 EQ=Y` | See the §6 item 5 detail — the spine-loop release/equality path over 1000 nodes completes at runtime; completion itself is the depth witness (recursive release cannot fit the 256-cell DE ring). |

**Extern-wrapper placement defect (MAJOR-1) — FIXED by the M6.1 hotfix
(2026-12-19).** The 6(b) witness's first run exposed a real
`emit_extern_wrapper` defect; the M6 acceptance confirmed it as MAJOR-1 (a
pre-existing M4 baseline defect — the wrapper corrupts a placement IFF ≥1
param is placed in the DE pair or the D/E lanes: every ring read hubs through
DE (`pick de,k` rewrites the whole pair), the phase-B FT-resident load is
always present, and reordering alone cannot break the constraint cycle — D/E
lane loads must precede phase B because their T hub clobbers FT, but
phase B's pick-de hub clobbers them). Measured pre-fix:
`mix : u16->u16->u16->u16->u16` returned 8000 (= the p0-clobber arithmetic)
instead of 10000. **The M6.1 fix (no placement-table change):** the DE-pair
load defers out of phase 0 to the LAST ring read before `jal` (nothing after
it writes DE; the standard callee preserves DE — callee-saved); the D/E-lane
bytes PARK in H/L (dead scratch inside the wrapper body — the internal link
rides the HL stack, and step 3's pushes already ran) instead of storing into
D/E, and restore after phase B through the exact sandwich
`exg ft,hl / [ld e,t] / ld t,f / ld d,t / exg ft,hl` — the double EXG
round-trips the FT-resident value through HL byte-exact (all three phase-B
shapes), E restores before T is reused, and NO stack cell, flag or ring SP is
written, so the jal-time HL-stack layout stays the exact standard-ABI one and
only wrappers that place a D/E lane pay the extra instructions. The two
fixes never meet in one wrapper (the DE pair claims lanes D+E — mutually
exclusive with D/E-lane placements). **Witnesses:** runtime — `mix` (DE
pair; expects `MIX=10000`, pre-fix 8000) and `lanes` (D/E lanes; asymmetric
weights 8/4/2/256/1 over operands 1/2/4/8/16, expects `LN=2088` — any lane
swap/clobber/misrestore changes it) ride the same `XWRAP.NP` acceptance run;
structural — `tests/emit.rs::m61_*` (five: DE-load-last, park/restore exact
sequence, D-only shape, no-cost-without-DE, six-shape combination sweep),
the m1 golden's INVERTED `de < ft` justification, and the N6 word-order
assertion in `golden_extern_wrapper_dual_abi`. Full record (root cause,
sequence, invariants, evidence, residual risks): `IMPLEMENTATION-PLAN.md`
M6.1. The original shipped spill3/combine witnesses are kept unchanged — they
exercise the rest of the pinned sequence (lanes, ladder, wide + single spills,
N5 consumption, N6 order, STOW result ladder).

## The 16 KiB CODE window (why two systems programs)

Under the pinned `-c hc8s` link the ASMotor small model gives CODE the home
pool ($0000 + $4000, 16 KiB) and DATA/BSS the separate shared pool ($4000 +
$C000, 48 KiB — `asmotor/xlink/group.c: group_SetupHC8XXSmall`). A single
program combining the File wrappers, the Dir wrappers AND the command-line
handling measurably exceeds the 16 KiB CODE window at EVERY `--heap` (link
fails: `No space for section "Bss"`, or the entry-placement error when the
Code section cannot be placed). Bisect evidence (all under default flags):

| variant | links? |
|---|---|
| `Print` only | yes |
| File half alone (open/read/close + Sys.args + List.nth + raw checks) | yes |
| Dir half alone (Dir.list + exists/find over entries) | yes |
| `File.read_all` + `Dir.list` counts only (no Sys.args/raw/find) | yes |
| …+ `Sys.args`/path handling (the minimal addition over the row above) | **no — every heap** |
| the full combined `systems_util` shape (also tried trimmed: hand-rolled find_name, no mutable-global walk) | **no — every heap 512..32768** |

Criterion 2 ("reads a file into a bytes buffer OR lists a directory", path
from the command line) is therefore witnessed by the two programs above —
each takes its path from the command line, together they exercise the whole
criterion. A Harvard link (`-c hc8sh`: separate 64 KiB text window) would
admit one combined image; that is a link-configuration change and stays a
Director decision.

## Fragmentation quantification under churn (M5.2/M5.1 handoff — measured 2026-12-18/19)

The v1 allocator is first-fit with splitting and NO coalescing (brief
§3.3/§7 — coalescing is a recorded v2 refinement): freed blocks are reused,
but adjacency is not merged. Recorded behaviour, three churn families:

- **Periodic bytes/cons churn** (`heap_reuse.ml8` phase 4's pattern —
  constant per-iteration sizes: 2×`Bytes.create 300` + a 3-cell `list i8`,
  ~603 B allocated and released per iteration — under `--heap 2048`):
  **stable through 12,800 iterations ≈ 7.7 MB cumulative allocation
  traffic ≈ 3,800× the heap**, every run completing with the exact
  `REUSE-OK` sentinel and an empty UART (fresh emulator instance per
  measurement; 100/200/400/800/1600/3200/6400/12800 all clean). For a
  constant-size periodic pattern the first-fit sequence is a fixed point:
  each iteration re-serves the blocks the previous one freed, and **no
  fragmentation growth was observed up to the measurement ceiling**. The
  shipped probe uses 100 iterations (~60 KB, 30× the heap) — completion is
  the reuse evidence; the boundary above is the quantification.
- **Mixed-size cycling churn** (`cycle.ml8`, M6 task 6(c) — 3×`Bytes.create`
  per iteration, released at the region end): the fixed point requires the
  sizes to DECREASE in allocation order (200/100/40 — totals 206/106/46):
  with that ordering every request finds its own exact-size block before any
  larger block can be split, and the run is stable through **1000 iterations
  (~358 KB ≈ 350× the `--heap 1024`)**. A reversed-order shape (200/40/100 —
  a 106-total block sitting ahead of a 46 request in the free list) was
  measured to GROW and OOM under the same heap within ~10 iterations: the
  mid-list split carves a scrap the next request cannot use. That growth is
  the documented no-coalescing behaviour (a v2 coalescing pass would retire
  it), not a harness artifact — recorded so the shipped decreasing-order
  shape is not "simplified" back into it.
- **Dir-shaped churn** (the M5.2 residual class — non-periodic sizes):
  gradual allocator-level growth; 20 listings @ `--heap 8192` OOM'd at
  count-46 while 10 passed, and a byte-identical scalar control reproduces
  it (M5.2 record). The post-M5.2 ownership fix is witnessed by the smoke
  probe `m52dirl` (ten listings under `--heap 8192`: exact total).

Reproduction recipes: for the periodic family, copy `tests/accept/heap_reuse.ml8`,
replace the `churn 100` literal with the iteration count, build with
`ml8 build … --heap 2048` and run on the emulator (one fresh instance per
count; `tools/dbg_run.py` works for single programs). For the mixed-size
family, the same trick on `tests/accept/cycle.ml8` (`cyc 100` → any count,
`--heap 1024`); keep the sizes decreasing in allocation order or you measure
the growth family instead.

**Harness discipline note — the NP stem rule (found while measuring):** NP
stems must stay ≤ 7 characters (8.3 names). **An 8-char stem already fails**
(M5.2 record residual 4: `PREDIRL3` drew the kernel's generic
`Error 03: Not available` under staging), and so does a 9-char one
(`FRAG12800` stages onto the volume but the kernel's FileOpen cannot resolve
it — `KExecute` fails with the same Error 03 and the program never runs:
empty UART, no sentinel). A stem over the bound is a staging artifact, never
a probe result. Both shipped batteries comply (every NP in
`tools/smoke.py`/`tools/acceptance.py` is ≤ 7 chars); the measurement script
that hit this was fixed. New witnesses must pick short stems up front.

## Test-suite organisation (`cargo test`)

| file | stage |
|---|---|
| `tests/frontend.rs` | M1 lexer/layout/parser (+ golden dumps of `tests/fixtures/pos`) |
| `tests/typecheck.rs` | M2 name resolution, HM inference, exhaustiveness, the 30 pinned negative fixtures (`NEG_EXPECTED`), CLI check/`--ast` modes |
| `tests/core.rs` | M3 monomorphization, closure conversion/arity, RC pass |
| `tests/emit.rs` | M4 emitter: API + CLI surfaces, toolchain smoke over every fixture, golden shapes (layout, allocator, traps, extern wrapper, dirty-RAM init, syscall table), DE-frame budget witnesses, the acceptance tail-loop golden, the M6b closure-record/indirect-call/K7 structural witness over `tests/accept/closure_rt.ml8`, the M6.1 extern-wrapper hotfix structural witnesses (`m61_*` — DE-load-last, D/E park/restore, D-only shape, no-cost-without-DE, combination sweep), determinism (fixtures AND the `tests/accept` sources) |
| `tests/stdlib.rs` | M5 stdlib sources compile under the compiler |
| `tests/build.rs` | M6 product CLI: `ml8 build` end-to-end (NP, map Entry@$0000, extras, heap, keep-asm, error paths) + the CLI-level negative sweep |

Determinism: `tests/emit.rs::determinism_every_fixture_twice` emits every
fixture twice and requires byte-identical output.

## M6b tidy-up record (2026-12-19)

- **Task 6 carry-forward witnesses LANDED** — see "M6 task 6 carry-forward
  runtime witnesses" above: `closure_rt.ml8` (a), `xwrap.ml8` +
  `xwrap_stub.asm` (b), `cycle.ml8` (c), `fresharg.ml8` (e), all wired into
  `tools/acceptance.py` (battery 11 → 15 runs); (d) rides `list1000.ml8`
  with the coverage made explicit in the §6 item 5 detail. Structural
  companion: `tests/emit.rs::m6b_closure_rt_record_alloc_indirect_call_k7`.
- **F-2 handoff closed**: `heap_reuse.ml8` gained phase 2b — the counted
  free-list walk pinning the LENGTH (5 nodes) + E's header fields on top of
  the per-node address/size checks (the M5.1 disposition assigned
  length/integrity to this probe; it previously pinned integrity only).
- **The extern-witness defect report**: the 6(b) first run exposed the
  DE/D/E-placement corruption in `emit_extern_wrapper` (full note in the
  task 6 section above) — CONFIRMED at M6 acceptance as **MAJOR-1**
  (pre-existing M4 baseline); a required hotfix before the M7 final report /
  any extern-dependent use, not an M6 acceptance blocker (M4 goldens pin the
  current sequence; changing it was not a Builder call). **FIXED by the M6.1
  hotfix (2026-12-19)** — record in `IMPLEMENTATION-PLAN.md` M6.1 and the
  task-6 section above.
- **Tools tidy-up**: `crash_probe.py`, `sp_probe.py`, `step_life.py`,
  `step_probe.py`, `step_watch.py`, `sysexit_probe.py`, `type_sp.py` moved
  from `tools/` top level to `tools/probes/` (provenance table in
  `tools/probes/README.md`); top level keeps exactly the shipped harness
  (`harness.py`, `acceptance.py`, `smoke.py`) + the `dbg_run.py` debug
  companion. The probes are standalone (absolute repo paths, no imports
  between them) — the move broke nothing; stale `tools/__pycache__` removed
  (`.gitignore` covers `__pycache__/`).
- **Deferred (not touched here)**: the stdlib `let … in` style rewrite
  (Director-deferred); board verification stays M7.

## M6 post-review repairs (2026-12-19 — applied before the acceptance commit)

Repairs per the independent review findings (no scope change):

1. `ml8 build` rejects unknown `-`-prefixed options with an "unknown option"
   diagnostic (exit 2 + usage) instead of misreading them as extra files
   (which surfaced later as a file-IO/extension error) — pinned by
   `tests/build.rs::build_cli_usage_errors_exit_2`.
2. Reserved extra-basename collision check: an extra whose basename equals a
   reserved build artifact (`{stem}.rc8`/`.o`/`.np`/`.map`) is rejected with
   a clear diagnostic (exit 2) instead of colliding with — or silently
   replacing — a main artifact in the build dir — same test.
3. `pure_sort.ml8` header comment corrected: `show_list` DOES carry explicit
   parameter annotations (the old comment claimed none).
4. `closure_rt.ml8` header comment corrected: a skipped destructor alone is
   a leak this program's output cannot observe under the default heap; the
   content check catches the double-release / ring-corruption class (F-1
   class), and the destructor chain's shape is the structural golden's job.
5. The emulator stderr tail dump on `wait_boot` timeout is restored
   (`harness.boot_failure_dump`, both batteries — the pre-M6 smoke.py
   behaviour).

Optional review items (listed 6–8 in the review; four items named) — all
applied cheaply, no regression risk:

- A clean named error line on debug-socket EOF (`harness.Dbg.cmd` raises a
  `RuntimeError`; both drivers report it as one "--- FAIL:" line instead of
  a JSON-decode traceback).
- smoke.py closes the debug socket in its finally block (acceptance.py
  already did).
- Stale-emulator assertion: a non-zero stale count now FAILS both batteries
  (previously printed only).
- Accept-source determinism: the determinism sweep
  (`tests/emit.rs::determinism_every_fixture_twice`) extended over
  `tests/accept/*.ml8` — byte-identical emission required for every shipped
  acceptance source.

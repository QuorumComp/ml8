# ml8 — M7 emulator evidence record (brief §6 acceptance)

**Status: COMPLETE for the emulator scope — 2026-12-19.** This is the durable
record for IMPLEMENTATION-PLAN.md **M7 task 1** (the full emulator evidence
pass): every DESIGN-BRIEF §6 acceptance criterion mapped to the concrete
commands run and the **exact observed outputs**. The board spot-check
(M7 task 2) is a **manual Director/user-operated gate** — package and
procedure in [`BOARD.md`](BOARD.md), marked **PENDING user/hardware
execution**; no emulator substitute is claimed for it. Reviewer sign-off on
this record is pending.

## How to reproduce

```sh
cd ml8
cargo test                        # 358 tests — suite + goldens + negatives + CLI
python3 tools/smoke.py            # 33-run M2–M5 witness battery
python3 tools/acceptance.py       # 15-run §6 acceptance battery
```

Prerequisites (checked by both harnesses, reported never silently skipped):
built emulator (`emulator/_build/default/hc800emulator.exe`), firmware
`_image_/{boot,kernel}.bin`, `hc800/data/font.bin`, disk template
`sdcc/support/regression/ports/rc8/disk-base.img.xz`, `mcopy`/`mdir`,
`motorrc8`, `xlink`, and the `ml8` binary (`target/debug/ml8`). Env overrides
`HC800_EMULATOR`/`HC800_FW`/`HC800_FONT`/`HC800_DISK`/`ML8_BIN`/`ML8_MOTOR`/
`ML8_XLINK` (see `tests/README.md`).

Every running program in both batteries is built through the **product CLI**
(`ml8 build` → `motorrc8` → `xlink -chc8s -fhc800 -sEntry -m <map>` inside a
scratch dir, relative-path discipline, image-exists-and-non-empty guard) —
which is itself the §6 item 7 assemble+link evidence, with the link surface
(map `Entry@$0000`) pinned by `tests/build.rs`.

## Run provenance (this record)

| Item | Value |
|---|---|
| Date | 2026-12-19 (runs 02:26:57–02:28:01 +01:00) |
| Tree | `ml8` @ `35ea2c9` (M6.1 accepted state), `git status` clean at run time |
| Compiler | `target/debug/ml8` built from that tree (cargo refreshed it in-suite) |
| Assembler/linker | `motorrc8` + `xlink (ASMotor v1.3.4)`, binaries dated 2026-12-15 (`~/.local/bin`) — unchanged since the M6.1 record |
| Emulator/kernel | repo-head `hc800emulator.exe`; `hc800/firmware/_image_/{boot,kernel}.bin`; font `hc800/data/font.bin`; disk template `disk-base.img.xz` (13 base files, FAT32, 100,000 × 512-byte sectors = 51.2 MB) |
| Logs (kept) | `~/.local/tmp/ml8-m7/{cargo-test,fresh-build,smoke,acceptance}.log` + `results.txt` (per-step exit codes + timestamps); driver script `~/.local/tmp/ml8-m7/run-verify.sh` |
| Batteries' scratch (kept) | smoke `~/.local/tmp/ml8-smoke-dv2jf_i2`, acceptance `~/.local/tmp/ml8-accept-7er6shnl` (built NPs under `build/`, staged volume `run.img`, UART captures) |
| Stale emulators | **0** before, during and after (harness assertion + `ps -eo comm` count; repo hygiene rule) |

## Battery results (exact)

| Command | Result |
|---|---|
| `cargo test` | **exit 0 — 358 tests, 0 failures**: 76 lib unit + 0 bin + 9 build + 96 core + 92 emit + 20 frontend + 7 stdlib + 58 typecheck + 0 doc |
| fresh-target LALRPOP regen (`CARGO_TARGET_DIR=~/.local/tmp/ml8-m7/target-fresh cargo build`) | **exit 0 — 47 crates compiled from scratch, `parser.rs` regenerated: ZERO conflicts**, exactly **one** warning (the known `unreachable expression` inside the generated `parser.rs`; hand-written sources build warning-free) |
| `python3 tools/smoke.py` | **exit 0 — SMOKE PASS: all 33 runs met their expectations**; 0 stale emulators |
| `python3 tools/acceptance.py` | **exit 0 — ACCEPTANCE PASS: all 15 runs met their exact expectations**; 0 stale emulators |

Determinism: `tests/emit.rs::determinism_every_fixture_twice` emits **every
fixture AND every `tests/accept/*.ml8` source twice, byte-identical** (green
in-suite), plus `determinism_same_core_twice` / `m3b_determinism_full_pipeline`.
Independently re-checked at M7: `XWRAP.NP` rebuilt twice through the product
CLI from the clean tree — byte-identical to each other and to the evidence-run
artifact (sha256 `590096b3…7e4`, see BOARD.md's table).

CLI modes exercised (all in-suite): check (default typecheck), `--ast`,
`--emit-asm`, `build` (`tests/typecheck.rs`, `tests/build.rs`: NP exists,
map `Entry@$0000`, extras `.asm`/`.obj` linking, `--heap`, `--keep-asm`,
error paths, exit codes 0/1/2).

## Brief §6 criteria → evidence

### Criterion 1 — Pure functional milestone (sort/fold/print)

**Run:** acceptance battery, `pure_sort` (`tests/accept/pure_sort.ml8` →
`SYSPORT.NP`, 9,358 bytes, default heap), typed at the `Ready.` prompt with no
arguments.

**Exact observed output** (screen, between the echoed command and the fresh
prompt; UART delta empty; fresh `Ready.` observed — `SYS KExit` worked):

```
sorted:-8 -3 0 5 7 7 12 sum=20 len=7 pos=4 ns=3
```

Harness line: `screen: 'sysport.np | sorted:-8 -3 0 5 7 7 12 sum=20 len=7 pos=4 ns=3 | Ready. [:v0/]'`
(the lowercase echo is the kernel key mapping, not a mismatch).

Coverage: unannotated recursive insertion sort (inference), list ADT +
patterns, two closures (fold/filter predicates), monomorphized generics at two
concrete types, heap allocation + scope-exit RC. Language-level inference/
ADT/match/closure coverage: `tests/typecheck.rs` (58) + `tests/frontend.rs`
(20), green.

### Criterion 2 — Systems milestone (cmdline path → read/dir → print)

**Runs:** acceptance battery, two programs (the split is a recorded deviation:
the 16 KiB CODE home pool under the pinned `-c hc8s` small model cannot hold
both wrapper families in one image — bisect table in `tests/README.md`; a
Harvard link would be a link-configuration change = Director decision).

`sys_file` (`tests/accept/sys_file.ml8` → `SYSFILE.NP`, 12,143 bytes) typed
as `SYSFILE.NP 123.456` — `123.456` is the harness-staged 300-byte pattern
file (byte *i* = (7*i+3) mod 256; first 3, last 48; name letter-free because
typed letters arrive lowercased through the kernel key mapping):

```
PATH=123.456 LEN=300 RAWOK WALK=300
```

Harness line: `screen: 'sysfile.np 123.456 | PATH=123.456 LEN=300 RAWOK WALK=300 | Ready. [:v0/]'`.
Exercises `Sys.args`, `File.open`/`File.read`→`bytes`, `raw.addr_of`/`raw.peek8`
content checks, the mutable-global walk counter (`seen <- seen + 1`, the §3.3
assignment order), `File.close`.

`sys_dir` (`tests/accept/sys_dir.ml8` → `SYSDIR.NP`, 12,816 bytes) typed as
`SYSDIR.NP ./`:

```
DIR=./ N=29 DATA=Y
```

Harness line: `screen: 'sysdir.np ./ | DIR=./ N=29 DATA=Y | Ready. [:v0/]'`.
**N=29 is computed, never hardcoded**: the harness counts the staged volume
root via `mdir` after staging (13 template files + 15 distinct NPs + the data
file `123.456` = 29); `DATA=Y` proves `Dir.list` returned the staged file and
the tuple destructuring/string-equality/`find_name` path works. Exercises
`Dir.list`, entry tuples `(string * u32 * bool)`, recursion over the entry
list. Only the volume ROOT is listed — a staged real subdirectory would hit
the kernel-side directory anomalies (SUBDIR skipped / attr `$10`), recorded
firmware follow-ups outside ml8 (M5 record).

Both runs: empty UART delta, fresh `Ready.` after each.

### Criterion 3 — Type inference / static errors

**Evidence class:** compile-time, no emulator run needed.

- `tests/typecheck.rs` — 58 tests green, including the **30 pinned negative
  fixtures** (`tests/fixtures/m2/neg/*.ml8`) with per-class diagnostics
  (`NEG_EXPECTED`): mixed widths without conversion, non-exhaustive match,
  function-containing equality, out-of-range literal, **over-limit string
  literal > 65,533 bytes** (`string_content_ceiling`), polymorphic recursion,
  missing/wrong `main`, assignment-LHS errors (local/non-mutable/expression/
  compound/qualified), `let mutable` missing annotation, forward reference,
  duplicate top-level name, non-scalar/polymorphic extern, ordering on
  `file`.
- **Product-binary binding** (the CLI sweep): `tests/build.rs::
  cli_negative_sweep_positioned_exit_1` — every fixture through the real
  `ml8 build` exits **1** with a positioned `path:line:col:` diagnostic;
  `cli_negative_signatures_reach_the_product_binary` re-checks representative
  signatures; `build_cli_frame_too_large_is_a_compile_diagnostic` binds the
  DE-frame budget diagnostic (*frame too large*, never a wrapped index);
  `build_cli_usage_errors_exit_2` binds the usage-error surface.
- Positive inference side: principal types, i8 defaulting, annotated widths,
  equality-safe/ordered constraint checking — `tests/typecheck.rs` (green).

### Criterion 4 — `list i8` byte-packed layout + instance sharing

**Evidence class:** structural goldens (in-suite, green):

- `tests/emit.rs::golden_list_i8_block_layout` — cell = tag byte + unboxed
  head byte + tail pointer word (byte-packed, no boxing of the `i8` field).
- `tests/emit.rs::golden_shared_string_instance` — one static `rc = 0`
  instance shared across call sites.
- `tests/emit.rs::reachability_skips_unreachable_code` — unused instances not
  emitted (closes brief §3.5 for the mono local-instance backstop).
- Mono sharing/instance-count tests: `tests/core.rs` (96 green), including
  one-shared-instance-per-concrete-type and unused-instance suppression.

### Criterion 5 — O(1) tail loop + RC reuse + 1000-element list

**Runs:** acceptance battery (all exact-output, all fresh `Ready.`):

| Program | NP / heap | Exact observed line | What it witnesses |
|---|---|---|---|
| `tail_accept.ml8` | `TAILACC.NP`, 4,056 B, default | `TAIL=20000` | self-tail loop over **20,000** iterations (≫ the 256-cell DE ring): zero-drift shape pinned structurally by `tests/emit.rs::golden_accept_tail_loop_zero_sp_drift` against this very program; completion itself is the runtime witness (any per-iteration drift trips the kernel stack-overflow fault long before 20,000) |
| `heap_reuse.ml8` | `HEAPREU.NP`, 7,686 B, `--heap 2048` | `REUSE-OK` | four phases: F-2 splice witness (non-head first-fit split, remainder spliced at the FOUND position — read back through `raw.peek8`), head-split reuse, **phase-2b free-list LENGTH+integrity walk (5 nodes** E → rem(C) → D → B → rem(A)), then 100 × ~600 B churn (~60 KB ≈ 30× the heap) that completes ONLY through free-list reuse |
| `list1000.ml8` | `LIST1K.NP`, 6,528 B, default | `LEN=1000 SUM=500500 EQ=Y` | 1000-element list built tail-recursively (no deep recursion), u16 length, i32 fold (500,500 — beyond i16), structural equality across two independent 1000-node spines (spine-iterating equality), 2×1000-cell destructor worklist drain at scope exit; also the task-6(d) SpineLoop depth witness — completion IS the depth witness |
| `cycle.ml8` | `CYCLE.NP`, 2,820 B, `--heap 1024` | `CYCLE-OK` | task-6(c): single-run alloc/free cycling, 100 × 3 mixed-size blocks (~35× the heap), sizes decreasing in allocation order (the measured first-fit fixed point) |
| `fresharg.ml8` | `FRSARG.NP`, 5,083 B, `--heap 512` | `FRESH-OK` | task-6(e)/M5.2: the fresh-argument temp outlives the body's uses under same-size churn |
| `closure_rt.ml8` | `CLOSRT.NP`, 5,973 B, default | `CLO=12 43 15` then `CLO-OK` | task-6(a): closure record alloc / indirect call through the record / universal-family drain (K7) |

Fragmentation quantification under churn (periodic family stable to 12,800
iterations ≈ 3,800× the heap; mixed-size decreasing-order stable to 1,000
iterations; the reversed-order growth family) is recorded in
`tests/README.md` — v1 has no coalescing (v2 refinement, brief §3.3/§7).

### Criterion 6 — Traps + kernel exit

**Runs:** acceptance battery traps (sources = the smoke battery's verified
probes, single source of truth). The trap message channel is the **debug
UART**, captured from emulator stdout under `-u <scratch>` (the screen is not
the UART channel; the headless debug protocol has no UART command):

| Run | NP / heap | Expected UART bytes (exact) | Observed | Screen |
|---|---|---|---|---|
| `trap_div` | `TRAPD.NP`, default | `ml8: division by zero\n` | **exact match** | echo only + fresh `Ready.` |
| `trap_sys` | `TRAPS.NP`, default | `ml8: invalid syscall\n` | **exact match** | echo only + fresh `Ready.` |
| `trap_oom` | `TRAPO.NP`, `--heap 512` | `ml8: out of memory\n` | **exact match** | echo only + fresh `Ready.` |

Each trapped program returned to a **fresh `Ready.` prompt** — the trap path
restored the entry SPs, printed via `KDebugCharacterOut`, then `SYS KExit`
(§3.4 order), and `KExit` demonstrably returned control to the kernel. The
OOM trap fired well below the 65,533-byte representable-content ceiling (a
100-cell live list exhausts the 512-byte heap) — the format ceiling is not an
allocatability guarantee, as specified.

**Order witnesses (structural, in-suite, green):**
`tests/emit.rs::golden_trap_order_and_exact_messages` — SPs restored **before**
the print loop and `SYS KExit`, and the three exact message strings;
`k4_exit_and_trap_paths_restore_sp_hl_safely`; divisor pre-check before any
hardware divide at every width: `golden_operator_lowering_witnesses` +
`k3_divzero_traps_are_conditional_at_every_width` (IO_MATH's never-completing
zero divide is never reached; v1 divides are shift-subtract software routines).
The smoke battery re-witnesses all three traps in-sequence (runs 3–5 above,
plus `m5oom`: `Bytes.create 65534` → the same exact OOM string).

**Recursion overflow:** left to the kernel's hard error — documented, not
tested (brief §3.4; deliberate scope decision recorded since M4).

### Criterion 7 — Assembles/links with existing tooling; runs on emulator + board

- **Assembles/links:** every battery program went through `ml8 build`
  (`motorrc8` + `xlink -chc8s -fhc800 -sEntry -m <map>`); `tests/build.rs`
  pins the link surface (NP exists non-empty, map `Entry@$0000`, extras
  `.asm`/`.obj`, `--heap`, `--keep-asm`, error paths); the in-suite
  assemble/link smoke covers **every fixture**. The extern witness builds
  through the extras surface (`xwrap_stub.asm`, `+1 extra`).
- **Runs on the emulator:** both batteries above (33 + 15 runs, exact
  expectations, fresh `Ready.` after every run).
- **Dirty-RAM startup (§3.5 guarantee):** the two-run sequence —
  `dirty_pat` (`DIRTYP.NP`) allocates 40 blocks, releases them, then scribbles
  `0xA5` over every freed block's full span via `raw.poke8` (screen `DIRTY`);
  the NEXT program (`POSTD.NP` = the verified `compute.ml8`) still prints its
  exact `OK` (screen **and** UART) — startup explicitly initialises every
  control word because the kernel neither zeroes nor loads `BSS_S`. The
  debug-`poke` pre-launch variant was NOT used: client-bank memory inspection
  is the documented tooling gap (no client-bank breakpoints; `mem` reads of
  client banks return FF — F-3 record).
- **Board:** **PENDING user/hardware execution** — package, procedure,
  expected outputs and the fill-in checklist in [`BOARD.md`](BOARD.md). No
  emulator substitute is claimed.

## Smoke battery (M2–M5 witnesses) — key observations

Full log: `~/.local/tmp/ml8-m7/smoke.log` (33 runs, per-run screen + UART
deltas repr'd). Highlights pinned here:

- COMPUTE `OK` on screen **and** UART; DIRTYA (release residue over the
  client pool); **COMPUTE re-run post-dirty still `OK`** (the dirty-RAM
  guarantee inside the smoke battery).
- Traps: the three exact UART strings (above).
- Stdlib batteries: `M5DEC -128--32768--2147483648-255-65535-4294967295`,
  `M5KVER 0.1.0`, `M5ARGS 2 | foo` (command line `FOO BAR` → tokens lowercased
  by the key mapping, args correct), `M5FRAL 166`, `M5F70K 5000 16777216`,
  `M5RC256 45-1 44-1` (rc ≥ 256 retain/release), `M5FRZ 0` (read-on-closed
  ruling), `M5CMP 1,-1,1,-1,0,-1,1,0`.
- Dir count auto-recomputation: every Dir expectation derives from the staged
  root count (47 = 13 base + 2 extra data files + 32 staged NPs): `M5DIR 47`,
  `M5DIRL 47 47 47`, `M52DIRL 470` (= 10 × 47 — the M5.2 leak-class A/B
  witness).
- F-3 regression witnesses at the recomputed count: `F3T1 47`, `F3T2 47 47`,
  `F3TQ 47 47`, `F3FC 47 47 94`, `F3T5 47 47 47 47 47` (under `--heap 8192`).

## Notes and provenance caveats

1. **Echo case:** the kernel's key mapping delivers typed letters lowercased —
   the harness types `SYSPORT.NP` and the screen echoes `sysport.np`. The FAT
   lookup is case-insensitive; this is expected on emulator and board alike
   (BOARD.md repeats the caveat for the operator).
2. **XWRAP.NP size vs the M6.1 record:** the M6.1 verification cited
   `XWRAP.NP` at 4,726 bytes; the committed tree deterministically produces
   **4,708 bytes** today (two independent product-CLI rebuilds byte-identical
   to the evidence-run artifact, sha256 below) with the **same exact screen
   line** `XW=5031 CB=16778240 MIX=10000 LN=2088`. The 18-byte delta reflects
   an intermediate witness state during the M6.1 session; the historical
   figure is not re-derived here (acceptance records are history), and every
   M6.1 acceptance claim (witness values, tests, battery results) reproduces
   exactly on the committed tree.
3. **Board-package artifacts** (copied from the evidence run's scratch, then
   each verified byte-identical against a fresh product-CLI rebuild):

   | File | Bytes | sha256 |
   |---|---|---|
   | `SYSPORT.NP` | 9,358 | `9d5e90e0bda2334fb1d906e9579054494f866bdc040a5a3d00a64eac5d09279a` |
   | `TAILACC.NP` | 4,056 | `1a222bd60f6e99a38038f6874ae49eaa55b54def6078f86145ce45c31790551a` |
   | `LIST1K.NP` | 6,528 | `5895be5e458443366b3937b5b3645e2d04d34653bd21211a653063f18c445475` |
   | `XWRAP.NP` | 4,708 | `590096b3511de0a2c8e54ff7e1449cb5a5902bdc2661668cc9bf8a9de18677e4` |
   | `SYSFILE.NP` | 12,143 | `de0091e53e3603ad7d1a1dc7aaa760ee1841605b723da2695524ee2dadcad514` |
   | `SYSDIR.NP` | 12,816 | `323c39699397c0e217c43d65c26d4ad25dd5d4b0904e304bc21554a66b3ab11b` |
   | `123.456` (data) | 300 | `04773f8726c81cafcfa1a09a82664b98b00d2021031a1715bca1154f2dad3472` |

   Staging copy: `~/.local/tmp/ml8-board/nps/` (scratch — not tracked; the
   rebuild commands in BOARD.md reproduce every artifact from the tree).
4. **What is NOT claimed:** no board execution (M7 task 2 gate); no physical
  -memory debug poke (documented tooling gap); recursion-overflow behaviour
   (left to the kernel); formatting/sorting/hash stdlib content (v1 scope,
   brief §5/§8).
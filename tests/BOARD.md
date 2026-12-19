# ml8 — Board spot-check package (M7 task 2)

**Status: PENDING USER/HARDWARE EXECUTION.** This is the manual
Director/user-operated board gate of IMPLEMENTATION-PLAN.md M7 task 2 — the
Builder never operates the board, and **no emulator substitute is claimed**.
The emulator evidence this package mirrors lives in [`EVIDENCE.md`](EVIDENCE.md)
and `tests/README.md`. **Any emulator↔board divergence is a P0 finding for
the Reviewer** (board timing/SD quirks are the slow path — budget accordingly;
`SDCARD.md` at the meta root if disk paths are involved).

## 1. The package

The **same NPs the acceptance battery built** (product CLI `ml8 build` →
`motorrc8` → `xlink -chc8s -fhc800`), copied from the evidence run's scratch
and each verified **byte-identical against a fresh product-CLI rebuild**
(2026-12-19, tree `35ea2c9`). Staging copy: `~/.local/tmp/ml8-board/nps/`
(scratch — not tracked; §3.3 reproduces every artifact from the tree).

| File | Bytes | sha256 | What it witnesses on hardware |
|---|---|---|---|
| `SYSPORT.NP` | 9,358 | `9d5e90e0bda2334fb1d906e9579054494f866bdc040a5a3d00a64eac5d09279a` | §6-1 pure functional: inference, ADT/match, closures, generics, heap+RC |
| `TAILACC.NP` | 4,056 | `1a222bd60f6e99a38038f6874ae49eaa55b54def6078f86145ce45c31790551a` | §6-5 O(1) tail loop: 20,000 iterations ≫ the 256-cell DE ring |
| `LIST1K.NP` | 6,528 | `5895be5e458443366b3937b5b3645e2d04d34653bd21211a653063f18c445475` | §6-5 1000-element list: spine equality, i32 fold, non-recursive release |
| `XWRAP.NP` | 4,708 | `590096b3511de0a2c8e54ff7e1449cb5a5902bdc2661668cc9bf8a9de18677e4` | **the M6.1 hardware gate**: extern wrapper at runtime — `MIX` is the **DE-pair** extern (pre-fix it printed exactly 8000, the recorded MAJOR-1 arithmetic), `LN` is the **D/E-lane** extern (asymmetric weights 8/4/2/256/1 — any lane swap, clobber or misrestored byte changes the result; even a pure D/E transposition gives 4128 ≠ 2088); `XW`/`CB` ride the rest of the pinned dual-ABI sequence (lane T, wide+single HL-stack spills, N5 swap-pop consumption, N6 word order, STOW result ladder). The hand-written stub is linked INTO the NP at build time — nothing else to stage |
| `SYSFILE.NP` | 12,143 | `de0091e53e3603ad7d1a1dc7aaa760ee1841605b723da2695524ee2dadcad514` | §6-2 systems, file half: cmdline path → `File.read`→`bytes`, `raw` boundary checks, mutable-global walk |
| `SYSDIR.NP` | 12,816 | `323c39699397c0e217c43d65c26d4ad25dd5d4b0904e304bc21554a66b3ab11b` | §6-2 systems, directory half: `Dir.list`, entry tuples, name search |
| `123.456` | 300 | `04773f8726c81cafcfa1a09a82664b98b00d2021031a1715bca1154f2dad3472` | the data file `SYSFILE` reads (byte *i* = (7*i+3) mod 256; first 3, last 48) and `SYSDIR` must find (`DATA=Y`). Name is LETTER-FREE on purpose: typed letters arrive lowercased through the kernel key mapping; digits/dots round-trip |

All six NP stems are ≤ 7 chars (8.3 rule — a longer stem draws the kernel's
generic `Error 03: Not available` at launch; that is a staging artifact, never
a program result).

## 2. Prerequisites

**Hardware**

- MEGA65 board with the HC800 core (R6 default; R3 constraints exist —
  `just rev=r3 bitstream`), keyboard and HDMI display attached.
- An SD card with a **FAT32** volume. Both slots work on R6 (internal +
  external — `SDCARD.md` Resolution); if one slot misbehaves, try the other
  before diagnosing software.
- Insert the card **before power-on** (if the kernel ever reports "No volumes
  present", press any key to retry the scan).

**Bitstream** (the kernel is embedded in it — the board build always rebuilds
the firmware first, so the loaded kernel matches `hc800/firmware/_image_`):

```sh
cd hc800
just blast          # firmware → RTL → Vivado → openFPGALoader over JTAG
                    # (default cable: digilent — the TE0790 FT2232 on the
                    #  12-pin header inside the case; just reblast for an
                    #  existing bitstream; just cable=... to override)
```

The load is **volatile SRAM**: the design runs until the next power cycle,
which restores the stock MEGA65 core — re-blast after every power cycle.
**Never write the config flash** (that would replace the MEGA65 core +
hypervisor; repo rule).

**Card / image** — pick one:

- **(a) An existing board-working FAT32 card** (already boots the kernel):
  just stage onto it (§3). Least invasive; recommended.
- **(b) From scratch with the repo recipe:**

  ```sh
  cd hc800/firmware
  just build        # release firmware into _image_
  just disk         # hd.img — FAT32 over the whole card (100,000 sectors =
                    #  51.2 MB), no volume label
  # then write it to the card (VERIFY THE DEVICE FIRST — lsblk):
  sudo dd if=hd.img of=/dev/sdX bs=4M conv=fsync status=progress
  ```

  The recipe builds the filesystem with `mkdosfs -F 32 -n ""` — **no volume
  label**. Do not let an OS formatter add one and do not "fix" the flags: a
  labeled image carries a non-zero RootEntCnt that shifts the data region and
  breaks the firmware's data-base calculation (AGENTS.md / firmware justfile).
  If you format manually, use exactly `mkdosfs -F 32 -n ""`.

**Host tools:** `mtools` (`mcopy`, `mdir`, `mdel`), `lsblk`; `sudo` where the
device nodes need it.

**Optional — trap text only:** trap messages go to the HC800 **debug UART**,
never the screen (same fact as the emulator). On this board the UART TX is the
FPGA pin `uart_txd_o` (L13, LVCMOS33 — `mega65r6.xdc`); capturing it needs the
bring-up UART wiring to a host serial adapter (the path `just uart-server`
uses). Without that wiring, a trapped program's only observable is "no program
output + a fresh `Ready.`". Traps are **not** part of the required spot-check
(§4's optional extension).

## 3. Staging

### 3.1 Verify the package (if using the pre-staged copy)

```sh
cd ~/.local/tmp/ml8-board/nps
sha256sum -c <<'EOF'
9d5e90e0bda2334fb1d906e9579054494f866bdc040a5a3d00a64eac5d09279a  SYSPORT.NP
1a222bd60f6e99a38038f6874ae49eaa55b54def6078f86145ce45c31790551a  TAILACC.NP
5895be5e458443366b3937b5b3645e2d04d34653bd21211a653063f18c445475  LIST1K.NP
590096b3511de0a2c8e54ff7e1449cb5a5902bdc2661668cc9bf8a9de18677e4  XWRAP.NP
de0091e53e3603ad7d1a1dc7aaa760ee1841605b723da2695524ee2dadcad514  SYSFILE.NP
323c39699397c0e217c43d65c26d4ad25dd5d4b0904e304bc21554a66b3ab11b  SYSDIR.NP
04773f8726c81cafcfa1a09a82664b98b00d2021031a1715bca1154f2dad3472  123.456
EOF
```

### 3.2 Copy onto the card/image

`IMG` is the card's FAT device node or image path — **verify it first**
(`lsblk`; a whole-card FAT32 like `hd.img` is `/dev/sdX`, a partitioned card
is the FAT partition `/dev/sdX1`). Wrong-device writes destroy data.

```sh
cd ~/.local/tmp/ml8-board/nps        # cwd = the files' directory ...
IMG=/dev/sdX1                        # ... or path to your .img
for f in SYSPORT.NP TAILACC.NP LIST1K.NP XWRAP.NP SYSFILE.NP SYSDIR.NP 123.456; do
    mcopy -s -o -i "$IMG" "$f" "::${f}"
done
mdir -i "$IMG" ::                    # record the root FILE COUNT → expected SYSDIR N
```

The relative-source-name discipline (`cwd` = the file's directory, bare
basename on the command line) is the one `tools/harness.py` pins for every
staging operation. `mdir`'s summary line ("N files, M bytes") gives the
expected `SYSDIR.NP` output's `N=` value — record it.

### 3.3 Rebuild from the tree instead (product CLI, no scratch needed)

```sh
cd ml8 && cargo build                # target/debug/ml8
OUT=~/.local/tmp/ml8-board/nps
target/debug/ml8 build tests/accept/pure_sort.ml8  -o "$OUT/SYSPORT.NP"
target/debug/ml8 build tests/accept/tail_accept.ml8 -o "$OUT/TAILACC.NP"
target/debug/ml8 build tests/accept/list1000.ml8   -o "$OUT/LIST1K.NP"
target/debug/ml8 build tests/accept/xwrap.ml8      -o "$OUT/XWRAP.NP" \
        tests/accept/xwrap_stub.asm                # the extern stub rides the extras surface
target/debug/ml8 build tests/accept/sys_file.ml8   -o "$OUT/SYSFILE.NP"
target/debug/ml8 build tests/accept/sys_dir.ml8    -o "$OUT/SYSDIR.NP"
python3 - <<'EOF'                         # the data file (same generator as tools/acceptance.py)
import os
path = os.path.expanduser('~/.local/tmp/ml8-board/nps/123.456')
with open(path, 'wb') as f:
    f.write(bytes((i * 7 + 3) % 256 for i in range(300)))
EOF
```

Rebuilds are byte-identical to §1's table (verified 2026-12-19); re-run the
§3.1 check to confirm. Requires `motorrc8` + `xlink` on PATH (ASMotor
installed — `cd asmotor && just install`).

## 4. Boot and run

1. Card in, board powered on.
2. **Boot ROM:** with a UART host attached you get the menu *"Press U to load
   kernel over UART / Press any other key to use kernel in memory"* — press
   **any key other than U** (the in-memory kernel). Without a UART host it
   proceeds automatically ("No UART host, starting kernel").
3. **Kernel:** banner (`/// Quorum Computing HC800 ///`), RAM size, then the
   `Ready. ` prompt. ("No volumes present" → card problem, §2.)
4. At the `Ready.` prompt, type each command below **and press Return**. The
   echo appears **lowercased** (the kernel key mapping) — expected, not a
   mismatch. After the program exits (`SYS KExit`) a **fresh `Ready. `**
   appears: that is the completion signal — photograph/transcribe it too.

| # | Type at the prompt | Exact expected screen line | Criterion / witness |
|---|---|---|---|
| 1 | `SYSPORT.NP` | `sorted:-8 -3 0 5 7 7 12 sum=20 len=7 pos=4 ns=3` | §6-1 pure functional |
| 2 | `TAILACC.NP` | `TAIL=20000` | §6-5 O(1) tail loop (completion is the witness) |
| 3 | `LIST1K.NP` | `LEN=1000 SUM=500500 EQ=Y` | §6-5 1000-element list |
| 4 | `XWRAP.NP` | `XW=5031 CB=16778240 MIX=10000 LN=2088` | M6.1 hardware gate: `MIX=10000` = DE-pair extern (pre-fix: 8000); `LN=2088` = D/E-lane extern (transposed lanes: 4128) |
| 5 | `SYSFILE.NP 123.456` | `PATH=123.456 LEN=300 RAWOK WALK=300` | §6-2 file half |
| 6 | `SYSDIR.NP ./` | `DIR=./ N=<root count> DATA=Y` | §6-2 directory half; `N=` must equal the `mdir` count recorded in §3.2; `DATA=Y` proves `123.456` was listed |

Every line is the emulator-evidence line verbatim (`EVIDENCE.md`, acceptance
battery 15/15) — a board run that prints anything else, hangs, or fails to
reach a fresh `Ready.` is a **divergence → P0 finding**.

**Optional extensions** (not required by the M7 minimum):

- *Traps (§6-6):* rebuild `tools/smoke/trap_div.ml8`, `trap_sys.ml8`,
  `trap_oom.ml8` (the last with `--heap 512`) into short-stem NPs
  (`TRAPD/TRAPS/TRAPO`), stage, run: observable = echo + **fresh `Ready.`
  with no program output**; with UART wiring capture the exact strings
  `ml8: division by zero\n` / `ml8: invalid syscall\n` /
  `ml8: out of memory\n` (`EVIDENCE.md` criterion 6).
- *Dirty-RAM (§3.5):* rebuild `tests/accept/dirty_pat.ml8` (`DIRTYP.NP`) and
  `tools/smoke/compute.ml8` (`POSTD.NP`), stage, run `DIRTYP.NP` (prints
  `DIRTY`) then `POSTD.NP` (must still print its exact `OK`) — the board's
  RAM residue is arbitrary; startup explicitly initialises every control word.

## 5. Evidence to record and return

Per row of §4: a **photo or transcription** of the screen showing the echoed
command, the output line and the fresh `Ready.`; for row 6 the actual `N=`
value; the `mdir` count from §3.2; board revision (R3/R6), SD slot used, and
how the bitstream got there (`just blast` when, or "already loaded"). Any
divergence: photograph the actual screen, note what was typed, and report it —
do not retry until it "passes" (a flaky-then-green run is still a divergence
worth recording; `SDCARD.md` notes one green boot is not proof of card margin).

Return the filled checklist to the Director; the M7 final report
(`IMPLEMENTATION-PLAN.md`) records the outcome against the emulator evidence.

## 6. Known board-vs-emulator divergences to watch (repo facts)

- **SD timing is the slow path.** The emulator's SD controller never reports
  busy and completes transfers instantly, so timing-dependent driver
  behaviour (busy waits, clock gating) is only meaningful on hardware. The
  board driver fixes are recorded in `SDCARD.md` (Resolution): fast-clock
  MISO sampled at the end of the high phase, select/power-enable pins held low
  from configuration, init commands at the slow clock, busy polled before
  every data-register access. A card has an intermittent history — suspect the
  SD path first around file I/O, try the other slot, reseat the card.
- **Typed letters arrive lowercased** (kernel key mapping): the echo differs
  from what you typed; FAT lookups are case-insensitive; the data-file name is
  letter-free for this reason.
- **NP stems > 7 chars fail staging** (`Error 03: Not available` at launch) —
  a staging artifact, never a program result.
- **Trap text is UART-only** — the screen is not the UART channel on board any
  more than on the emulator.
- **Volatile bitstream:** a power cycle restores the stock MEGA65 core —
  re-blast (`just reblast`) before any retry after a power event.
- **Dirty RAM:** board RAM holds arbitrary residue; every ml8 program
  explicitly initialises its control words at startup (the guarantee the
  emulator dirty-RAM pair witnesses). Residue-changing output would be P0.
- **FAT image rules:** no volume label (`mkdosfs -F 32 -n ""`); only the
  volume ROOT is listed by `SYSDIR.NP ./` — do not stage a real subdirectory
  for this check (the kernel-side directory anomalies — SUBDIR skipped /
  attr `$10` — are recorded firmware follow-ups outside ml8).

## 7. Cleanup

Nothing persists on the board: all program state is RAM and the bitstream is
volatile (the next power cycle restores the stock core). Optionally remove the
staged files (`mdel -i "$IMG" ::SYSPORT.NP` … or re-image the card); leave the
card as you found it otherwise. Never write the config flash.

## 8. Checklist (fill in during execution)

Operator: ______  Date: ______  Board: MEGA65 R__  SD slot: __ __
Bitstream: `just blast` at ________ / already loaded (when: ________)
Card/image device used: ________  `mdir` root count: ____

| # | Program | Typed | Expected line | Observed (photo/transcript ref) | PASS/FAIL | Notes |
|---|---|---|---|---|---|---|
| 1 | SYSPORT.NP | `SYSPORT.NP` | `sorted:-8 -3 0 5 7 7 12 sum=20 len=7 pos=4 ns=3` | | | |
| 2 | TAILACC.NP | `TAILACC.NP` | `TAIL=20000` | | | |
| 3 | LIST1K.NP | `LIST1K.NP` | `LEN=1000 SUM=500500 EQ=Y` | | | |
| 4 | XWRAP.NP | `XWRAP.NP` | `XW=5031 CB=16778240 MIX=10000 LN=2088` | | | |
| 5 | SYSFILE.NP | `SYSFILE.NP 123.456` | `PATH=123.456 LEN=300 RAWOK WALK=300` | | | |
| 6 | SYSDIR.NP | `SYSDIR.NP ./` | `DIR=./ N=____ DATA=Y` | | | |
| opt | traps (UART wiring: Y/N) | | fresh `Ready.`, no output (+ exact strings if captured) | | | |
| opt | dirty-RAM pair | `DIRTYP.NP` then `POSTD.NP` | `DIRTY` then `OK` | | | |

Fresh `Ready.` after every row (KExit worked): Y / N — ____
Overall verdict: **PASS / FAIL / PARTIAL** — divergences (P0): ____
#!/usr/bin/env python3
"""smoke.py — M2 execution-evidence battery for the ml8 backend (M4/M5),
now driving the shared harness (tools/harness.py, M6 task 3).

Builds every tools/smoke/*.ml8 witness with the PRODUCT CLI (`ml8 build` →
motorrc8 → xlink -chc8s -fhc800 -sEntry … -f hc800 inside the driver),
copies the NPs onto a FAT volume, boots the REAL kernel on the emulator
(--headless --fast --dbg-port, UART file-host `-u <scratch>` so every
KDebugCharacterOut character lands on the emulator's stdout) and drives the
runs through the debug protocol: type the program at the `Ready.` prompt,
run until a fresh `Ready.` appears below the echoed command (the program
exited through SYS KExit).

Run sequence (one emulator instance — later programs see earlier ones'
RAM residue):

  1. COMPUTE   baseline: the full compute/print witness must print O+K
               on the SCREEN and on the UART capture.
  2. DIRTYA    the dirty-RAM predecessor: ~200 cons cells + a tuple,
               allocated then released (destructor sweep + allocator
               leave rc/size/next residue over the client pool).
  3. COMPUTE   the post-dirty rerun must STILL print O+K — proof the
               startup explicitly initialises every control word
               (brief §3.5 dirty-RAM guarantee).
  4. TRAPD     division by zero → exact UART "ml8: division by zero\n"
               + fresh Ready.
  5. TRAPS     raw.syscall 99 → exact UART "ml8: invalid syscall\n"
               + fresh Ready.
  6. TRAPO     (--heap 512) a 100-cell live list exhausts the heap →
               exact UART "ml8: out of memory\n" + fresh Ready.
  7. M5/M5.1/M5.2/F-3 probes (see PROGRAMS below).

Exit 0 iff every expectation holds. All captured outputs (screen dumps
and UART deltas, repr'd) are printed for the report. The emulator
process is always terminated; the scratch directory is kept and its
path printed (under ~/.local/tmp per the repo hygiene rules).

Paths resolve from the meta root; overrides (as hc800-mf-demo/run.py):
HC800_EMULATOR, HC800_FW, HC800_FONT, HC800_DISK, ML8_BIN.

Usage: python3 ml8/tools/smoke.py
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import harness as H  # noqa: E402

SRC = os.path.join(H.HERE, "smoke")

# (source, NP name on the volume, heap flag[, pre-typed command text])
PROGRAMS = [
    ("compute.ml8",  "COMPUTE.NP", None),
    ("dirty_a.ml8",  "DIRTYA.NP",  None),
    ("compute.ml8",  "COMPUTE.NP", None),   # the post-dirty rerun
    ("trap_div.ml8", "TRAPD.NP",   None),
    ("trap_sys.ml8", "TRAPS.NP",   None),
    ("trap_oom.ml8", "TRAPO.NP",   "--heap 512"),
    # -- M5: stdlib acceptance probes. Every entry is a hardware-verified
    # shape (single-concern programs; the folded multi-closure battery shapes
    # trip an open M4 codegen defect — see the M5 record in
    # IMPLEMENTATION-PLAN.md). The optional 4th element is typed between the
    # program name and the newline (command arguments — the kernel tokenizes
    # the whole line; key codes mean ASCII-UPPER yields the lowercase char).
    ("m5dec.ml8",   "M5DEC.NP",  None),   # Print decimals, signed minima/maxima
    ("m5char.ml8",  "M5CHAR.NP", None),   # Char classification battery
    ("m5eq.ml8",    "M5EQ.NP",   None),   # structural-equality battery
    ("m5fop.ml8",   "M5FOP.NP",  None),   # File.open/close on the image's `ascii`
    ("m5frd3.ml8",  "M5FRD3.NP", None),   # File.read content check
    ("m5frd0.ml8",  "M5FRD0.NP", None),   # read f 0 → Ok(empty), offset kept
    ("m5fcl.ml8",   "M5FCL.NP",  None),   # closed handle → NotAvailable
    ("m5frbg.ml8",  "M5FRBG.NP", None),   # read f 65534 → TooLarge up front
    ("m5frall.ml8", "M5FRAL.NP", None),   # read_all → 166 bytes
    ("m5rlgb.ml8",  "M5RLGB.NP", None),   # read_all >65,533 → TooLarge (TB196.BIN)
    ("m5oom.ml8",   "M5OOM.NP",  None),   # Bytes.create 65534 → OOM trap
    ("m5kver.ml8",  "M5KVER.NP", None),   # Sys.kernel_version
    ("m5exit.ml8",  "M5EXIT.NP", None),   # Sys.exit back to the prompt
    ("m5args.ml8",  "M5ARGS.NP", None, "FOO BAR"),   # Sys.args/command_line
    ("m5dir.ml8",   "M5DIR.NP",  None),   # Dir.list "./"
    ("m5f70k.ml8",  "M5F70K.NP", None),   # File.read 5000 on a 70,000-byte file (mul32 high-word path)
    # -- M5 review fixes (C-1/C-2/C-3/M-1/m-2): before/after-verified probes --
    ("m5cl2.ml8",   "M5CL2.NP",  None),   # C-1: three closure codes + sentinels (defect-B shape)
    ("m5cmp.ml8",   "M5CMP.NP",  None),   # C-2: String.compare battery (prefix/equal/empty)
    ("m5dirl.ml8",  "M5DIRL.NP", None),   # C-3: repeated Dir.list — close fix must not disturb re-listing
    ("m5rc256.ml8", "M5RC256.NP", None),  # M-1: retain/release at rc >= 256 (poke-and-read rc field)
    ("m5frz.ml8",   "M5FRZ.NP",  None),   # m-2: read f 0 on a CLOSED handle -> Ok empty (ruling pin)
    # -- F-3 regression witnesses (tail-consumed Dir.list shapes). F-3 was the
    # OPEN critical-class defect at M5 acceptance: a tail-consumed Dir.list
    # result corrupted the heap (the tag-dispatch destructor's stale-T fall-
    # through — fixed as F-1 at M5.1 — phantom-released the retained list head
    # when the pre-jump release ran while the head's rc was still 2). Pre-fix
    # these shapes degraded to "<n> 65535" / crashed / hung; post-fix exact.
    ("f3t1.ml8",    "F3T1.NP",   None),   # F-3: tail x1
    ("f3t2.ml8",    "F3T2.NP",   None),   # F-3: tail x2 (the original repro shape)
    ("f3tq.ml8",    "F3TQ.NP",   None),   # F-3: tail x1 -> non-tail x1 (single-tail poison)
    ("f3fc.ml8",    "F3FC.NP",   None),   # F-3: folded multi-closure Dir consumers (the gated shape)
    ("f3t5.ml8",    "F3T5.NP",   "--heap 8192"),  # F-3: tail x5 under heap pressure (reuse mandatory)
    # -- M5.2 regression witness (the raw-builtin heap-ownership leak class,
    # the F-3 secondary finding): repeated Dir.list under heap pressure. Pre-
    # fix every call leaked its path buffer + dir struct + per-entry name
    # blocks (retain-orphan on the addr_of reads; move-evaporation in the
    # primitive wrappers) and this trapped OOM; post-fix the blocks return to
    # the free list and the exact total proves reuse. Verified A/B at exactly
    # this shape/count (see the M5.2 record in IMPLEMENTATION-PLAN.md).
    ("m52dirl.ml8", "M52DIRL.NP", "--heap 8192"),
]

# Files on disk-base.img.xz (update when the image changes) — the Dir probe's
# entry count is base + every staged NP + the extra staged data file.
BASE_IMG_FILES = 13
EXTRA_STAGED_FILES = 2  # TB196.BIN + TB070K.BIN
M5_DIR_COUNT = str(BASE_IMG_FILES + EXTRA_STAGED_FILES
                   + len(set(e[1] for e in PROGRAMS)))

# What each run must show on the UART capture (exact bytes; None = the
# delta must be empty) and the string the screen must carry after the echo
# (None = no screen expectation).
EXPECT = {
    0: ("OK", "OK"),
    1: (None, None),    # dirty_a: exits silently
    2: ("OK", "OK"),    # post-dirty rerun
    3: ("ml8: division by zero\n", None),
    4: ("ml8: invalid syscall\n", None),
    5: ("ml8: out of memory\n", None),
    # M5 probes (see PROGRAMS above).
    6: (None, "-128--32768--2147483648-255-65535-4294967295"),
    7: (None, " Y "),
    8: (None, "ABCDEFGHI"),
    9: (None, "OK"),
    10: (None, " Y "),
    11: (None, "0-Y"),
    12: (None, "NA"),
    13: (None, "TL"),
    14: (None, "166"),
    15: (None, "TL"),
    16: ("ml8: out of memory\n", None),
    17: (None, "0.1.0"),
    18: (None, "BE"),
    19: (None, "2 foo"),
    20: (None, M5_DIR_COUNT),
    21: (None, "5000 16777216"),
    # M5 review-fix probes (see PROGRAMS above).
    22: (None, "EF4:10"),                  # C-1: exists/for_all/length/fold all correct
    23: (None, "1,-1,1,-1,0,-1,1,0"),      # C-2: compare battery
    24: (None, f"{M5_DIR_COUNT} {M5_DIR_COUNT} {M5_DIR_COUNT}"),  # C-3: identical re-listings
    25: (None, "45-1 44-1"),               # M-1: rc 300 -> retain -> 301 -> release -> 300
    26: (None, "0"),                       # m-2: closed handle, read f 0 -> Ok empty
    # F-3 regression witnesses (see PROGRAMS above).
    27: (None, M5_DIR_COUNT),
    28: (None, f"{M5_DIR_COUNT} {M5_DIR_COUNT}"),
    29: (None, f"{M5_DIR_COUNT} {M5_DIR_COUNT}"),
    30: (None, f"{M5_DIR_COUNT} {M5_DIR_COUNT} {2 * int(M5_DIR_COUNT)}"),
    31: (None, " ".join([M5_DIR_COUNT] * 5)),
    # M5.2 witness (see PROGRAMS above): ten listings summed under --heap 8192.
    32: (None, str(10 * int(M5_DIR_COUNT))),
}


def check_prereqs():
    missing = H.check_prereqs()
    for f in os.listdir(SRC):
        if f.endswith(".ml8") and f not in [p[0] for p in PROGRAMS]:
            print("--- NOTE: unrun smoke source %s" % f)
    if missing:
        print("--- missing prerequisite(s): " + ", ".join(missing))
        return False
    return True


def build(td):
    """Build every program through the product CLI into td/build. Returns
    {np_name: image_path} (first build wins — repeats reuse the NP)."""
    bdir = os.path.join(td, "build")
    os.makedirs(bdir, exist_ok=True)
    out = {}
    for entry in PROGRAMS:
        src, np, heap = entry[0], entry[1], entry[2]
        if np in out:
            continue
        stem = src[:-4]
        image = os.path.join(bdir, stem + ".np")
        heap_arg = None
        if heap:
            heap_arg = int(heap.split()[1])
        try:
            H.build_with_cli(os.path.join(SRC, src), image, heap=heap_arg)
        except RuntimeError as e:
            print("--- %s" % e)
            return None
        out[np] = image
        print("--- built %s -> %s (%d bytes)" % (src, np, os.path.getsize(image)))
    return out


def run():
    td = H.make_scratch("ml8-smoke-")
    img = H.prepare_volume(td)

    built = build(td)
    if built is None:
        return 2
    # Copy the NPs onto the volume under their 8.3 names.
    for np, image in built.items():
        H.stage_file(img, image, np)

    # Data files for the File probes. TB196.BIN (196,606 bytes) is above the
    # 65,533-byte read_all ceiling → TooLarge (m5rlgb). TB070K.BIN (70,000
    # bytes) exercises the >64-KiB Length decode end-to-end (m5f70k): the
    # kernel's fat32 Length/Offset decode was verified correct on a clean
    # build for 166/65535/65536/65537/70000/131072/196606-byte files — the
    # earlier "kernel mis-stores Length above 64 KiB" finding was actually
    # ml8's own ml8_mul32 adding its cross terms at weight 1 instead of 2^16
    # (File._read32 decoded 70,000 as 4,465); fixed in the runtime, witness
    # m5_r7 + this probe. See the M5 record in IMPLEMENTATION-PLAN.md.
    big = os.path.join(td, "TB196.BIN")
    with open(big, "wb") as f:
        f.write(b"\0" * 196606)
    H.stage_file(img, big, "TB196.BIN")
    big70 = os.path.join(td, "TB070K.BIN")
    with open(big70, "wb") as f:
        f.write(b"\0" * 70000)
    H.stage_file(img, big70, "TB070K.BIN")

    # Launch: headless + fast + debug port; -u enables the UART file host
    # (KDebugCharacterOut characters → emulator stdout → uart_out).
    try:
        proc, d, uart_f, uart_out = H.launch(td, os.path.join(td, "uart"))
    except RuntimeError as e:
        print("--- FAIL: %s" % e)
        return 1

    failures = []
    try:
        if not H.wait_boot(d):
            print("--- FAIL: kernel never reached Ready.")
            H.boot_failure_dump(proc)
            return 1
        print("--- kernel booted to Ready.")

        for i, entry in enumerate(PROGRAMS):
            src, np, _heap = entry[0], entry[1], entry[2]
            _pre = entry[3] if len(entry) > 3 else ""
            want_uart, want_screen = EXPECT[i]
            before = os.path.getsize(uart_out)
            rr = H.run_program(d, np, _pre, uart_f, uart_out, before)
            print("--- run %d: %s" % (i, np))
            print("    screen after echo: %r" % (" | ".join(rr.lines),))
            print("    UART delta: %r" % (rr.delta,))
            if not rr.finished:
                failures.append("%s: no fresh Ready. observed (abnormal end)" % np)
                continue
            if want_uart is not None:
                if rr.delta != want_uart:
                    failures.append("%s: UART %r != expected %r" % (np, rr.delta, want_uart))
            elif rr.delta != "":
                failures.append("%s: unexpected UART output %r" % (np, rr.delta))
            if want_screen:
                joined = " ".join(rr.lines)
                if want_screen not in joined:
                    failures.append("%s: screen missing %r: %r" % (np, want_screen, joined))
    except RuntimeError as e:
        # M6 review (optional item): a lost debug connection (or any other
        # harness-level failure) reports one clean line, not a traceback.
        print("--- FAIL: %s" % e)
        failures.append(str(e))
    finally:
        H.terminate(proc)
        uart_f.close()
        d.f.close()
        d.sock.close()

    # Hygiene: no stale emulator instances may survive (AGENTS.md).
    stale = H.stale_emulator_count()
    print("--- emulator processes still running: %d" % stale)
    if stale:
        # M6 review (optional item): the assertion — a survivor fails the
        # battery even when every run passed.
        failures.append("%d stale emulator process(es) survived the battery "
                        "(repo hygiene: must be 0)" % stale)
    print("--- scratch kept at: %s" % td)

    if failures:
        print("--- SMOKE FAILURES:")
        for f in failures:
            print("    " + f)
        return 1
    print("--- SMOKE PASS: all %d runs met their expectations." % len(PROGRAMS))
    return 0


def main():
    if not check_prereqs():
        return 2
    return run()


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""smoke.py — M2 execution-evidence harness for the ml8 backend (M4 review).

Builds every tools/smoke/*.ml8 witness with the real toolchain (ml8
--emit-asm → motorrc8 → xlink -chc8s -fhc800 -sEntry … -f hc800), copies
the NPs onto a FAT volume, boots the REAL kernel on the emulator
(--headless --fast --dbg-port, UART file-host `-u <scratch>` so every
KDebugCharacterOut character lands on the emulator's stdout) and drives
the runs through the debug protocol: type the program at the `Ready.`
prompt, run until a fresh `Ready.` appears below the echoed command (the
program exited through SYS KExit).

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

Exit 0 iff every expectation holds. All captured outputs (screen dumps
and UART deltas, repr'd) are printed for the report. The emulator
process is always terminated; the scratch directory is kept and its
path printed (under ~/.local/tmp per the repo hygiene rules).

Paths resolve from the meta root; overrides (as hc800-mf-demo/run.py):
HC800_EMULATOR, HC800_FW, HC800_FONT, HC800_DISK, ML8_BIN.

Usage: python3 ml8/tools/smoke.py
"""
import json
import lzma
import os
import shutil
import socket
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))          # ml8/tools
ML8ROOT = os.path.dirname(HERE)                            # ml8/
ROOT = os.path.dirname(ML8ROOT)                            # meta root

EMU = os.environ.get("HC800_EMULATOR",
    os.path.join(ROOT, "emulator", "_build", "default", "hc800emulator.exe"))
FW = os.environ.get("HC800_FW", os.path.join(ROOT, "hc800", "firmware"))
BOOT = os.path.join(FW, "_image_", "boot.bin")
KERNEL = os.path.join(FW, "_image_", "kernel.bin")
FONT = os.environ.get("HC800_FONT", os.path.join(ROOT, "hc800", "data", "font.bin"))
DISK = os.environ.get("HC800_DISK",
    os.path.join(ROOT, "sdcc", "support", "regression", "ports", "rc8", "disk-base.img.xz"))
MCOPY = shutil.which("mcopy") or "mcopy"
ML8 = os.environ.get("ML8_BIN", os.path.join(ML8ROOT, "target", "debug", "ml8"))
MOTOR = shutil.which("motorrc8")
XLINK = shutil.which("xlink")

SRC = os.path.join(HERE, "smoke")

CHUNK = 2_000_000          # instructions per poll slice
BOOT_BUDGET = 120          # slices before the first Ready.
RUN_BUDGET = 600           # slices for a program itself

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


class Dbg:
    """The emulator's debug socket: JSON commands, one per line; `event`
    records are skipped (as in hc800-mf-demo/run.py)."""

    def __init__(self, sock):
        self.f = sock.makefile("rwb")

    def cmd(self, o):
        while True:
            self.f.write(json.dumps(o).encode() + b"\n")
            self.f.flush()
            while True:
                r = json.loads(self.f.readline())
                if "event" not in r:
                    return r

    def screen(self):
        return [ln.rstrip() for ln in self.cmd({"cmd": "screen"})["result"]["lines"] if ln.strip()]

    def type(self, text):
        for ch in text:
            while True:
                r = self.cmd({"cmd": "key", "code": ch})
                if r.get("result", {}).get("accepted"):
                    break
                self.cmd({"cmd": "cont", "max": CHUNK})
            self.cmd({"cmd": "cont", "max": 100_000})


def check_prereqs():
    missing = [p for p in (EMU, BOOT, KERNEL, FONT, DISK, ML8) if not os.path.exists(p)]
    for tool, name in ((MOTOR, "motorrc8"), (XLINK, "xlink")):
        if tool is None:
            missing.append(name + " (not on PATH)")
    if shutil.which(MCOPY) is None:
        missing.append("mcopy (mtools)")
    for f in os.listdir(SRC):
        if f.endswith(".ml8") and f not in [p[0] for p in PROGRAMS]:
            print("--- NOTE: unrun smoke source %s" % f)
    if missing:
        print("--- missing prerequisite(s): " + ", ".join(missing))
        return False
    return True


def materialise_disk(dst):
    with open(DISK, "rb") as fin:
        data = fin.read()
    if DISK.endswith(".xz"):
        data = lzma.decompress(data)
    with open(dst, "wb") as fout:
        fout.write(data)


def build(td):
    """Emit + assemble + link every program into td/build. Returns
    {np_name: bin_path} (first build wins — repeats reuse the NP)."""
    bdir = os.path.join(td, "build")
    os.makedirs(bdir, exist_ok=True)
    out = {}
    for entry in PROGRAMS:
        src, np, heap = entry[0], entry[1], entry[2]
        if np in out:
            continue
        stem = src[:-4]
        asm = os.path.join(bdir, stem + ".asm")
        obj = os.path.join(bdir, stem + ".o")
        binp = os.path.join(bdir, stem + ".bin")
        cmd = [ML8, "--emit-asm", os.path.join(SRC, src), "-o", asm]
        if heap:
            cmd += heap.split()
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=120)
        if r.returncode != 0:
            print("--- ml8 failed on %s: %s" % (src, r.stderr.strip()))
            return None
        r = subprocess.run([MOTOR, "-o", obj, asm], capture_output=True, text=True,
                           cwd=bdir, timeout=120)
        if r.returncode != 0:
            print("--- motorrc8 failed on %s: %s" % (src, r.stderr.strip()))
            return None
        r = subprocess.run([XLINK, "-chc8s", "-fhc800", "-sEntry",
                            "-m", stem + ".map", "-o", stem + ".bin", stem + ".o"],
                           capture_output=True, text=True, cwd=bdir, timeout=120)
        if r.returncode != 0 or not os.path.exists(binp):
            print("--- xlink failed on %s: %s" % (src, r.stderr.strip()))
            return None
        out[np] = binp
        print("--- built %s -> %s (%d bytes)" % (src, np, os.path.getsize(binp)))
    return out


def run():
    td = tempfile.mkdtemp(prefix="ml8-smoke-", dir=os.path.expanduser("~/.local/tmp"))
    uartdir = os.path.join(td, "uart")
    os.makedirs(uartdir, exist_ok=True)
    uart_out = os.path.join(td, "uart_out.txt")
    for src, dst in ((BOOT, "boot.bin"), (KERNEL, "kernel.bin"), (FONT, "font.bin")):
        shutil.copy(src, os.path.join(td, dst))
    materialise_disk(os.path.join(td, "run.img"))

    built = build(td)
    if built is None:
        return 2
    # Copy the NPs onto the volume under their 8.3 names.
    for np, binp in built.items():
        stage = os.path.join(td, np)
        shutil.copy(binp, stage)
        subprocess.run([MCOPY, "-s", "-o", "-i", os.path.join(td, "run.img"),
                        stage, "::" + np], check=True, cwd=td,
                       stdout=subprocess.DEVNULL, stderr=subprocess.STDOUT)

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
    subprocess.run([MCOPY, "-o", "-i", os.path.join(td, "run.img"),
                    big, "::TB196.BIN"], check=True, cwd=td,
                   stdout=subprocess.DEVNULL, stderr=subprocess.STDOUT)
    big70 = os.path.join(td, "TB070K.BIN")
    with open(big70, "wb") as f:
        f.write(b"\0" * 70000)
    subprocess.run([MCOPY, "-o", "-i", os.path.join(td, "run.img"),
                    big70, "::TB070K.BIN"], check=True, cwd=td,
                   stdout=subprocess.DEVNULL, stderr=subprocess.STDOUT)

    # Launch: headless + fast + debug port; -u enables the UART file host
    # (KDebugCharacterOut characters → emulator stdout → uart_out).
    sock = None
    proc = None
    uart_f = open(uart_out, "wb")
    for _ in range(6):
        probe = socket.socket()
        probe.bind(("127.0.0.1", 0))
        port = probe.getsockname()[1]
        probe.close()
        proc = subprocess.Popen(
            [EMU, "--headless", "--fast", "--dbg-port", str(port), "-u", uartdir,
             "boot.bin", "kernel.bin", "font.bin", "run.img"],
            cwd=td, stdout=uart_f, stderr=subprocess.PIPE)
        for _ in range(50):
            if proc.poll() is not None:
                break
            try:
                sock = socket.create_connection(("127.0.0.1", port), 0.2)
                break
            except OSError:
                time.sleep(0.1)
        if sock:
            break
        proc.terminate()
    if not sock:
        print("--- FAIL: emulator/debug socket did not come up")
        err = proc.stderr.read().decode(errors="replace") if proc.stderr else ""
        print(err[-2000:])
        return 1
    sock.settimeout(180)
    d = Dbg(sock)

    failures = []
    try:
        # Wait for the kernel's first Ready prompt. The boot ROM may stop
        # at its UART-host menu ("Kernel in memory OK, check UART host /
        # Press U to load kernel over UART / Press any other key to use
        # kernel in memory") — answer it with a plain keypress so the
        # in-memory kernel boots (the -u file host needs no U-load).
        booted = False
        answered = False
        for _ in range(BOOT_BUDGET):
            d.cmd({"cmd": "cont", "max": CHUNK})
            scr = d.screen()
            if any("Ready." in ln for ln in scr):
                booted = True
                break
            if not answered and any("Press" in ln for ln in scr):
                d.type(" ")
                answered = True
        if not booted:
            print("--- FAIL: kernel never reached Ready.")
            proc.terminate()
            try:
                proc.wait(timeout=5)
            except subprocess.TimeoutExpired:
                proc.kill()
            err = proc.stderr.read().decode(errors="replace")
            if err.strip():
                print(err[-1500:])
            return 1
        print("--- kernel booted to Ready.")

        for i, entry in enumerate(PROGRAMS):
            src, np, _heap = entry[0], entry[1], entry[2]
            _pre = entry[3] if len(entry) > 3 else ""
            want_uart, want_screen = EXPECT[i]
            before_uart = os.path.getsize(uart_out)
            d.type(np + ((" " + _pre) if _pre else "") + "\n")
            slice_max = CHUNK
            finished = False
            lines = []
            pinned = 0
            last_pc = None
            kern = 0
            for _ in range(RUN_BUDGET):
                d.cmd({"cmd": "cont", "max": slice_max})
                cur = d.screen()
                echo = next((j for j, ln in reversed(list(enumerate(cur)))
                             if ln.strip().upper().startswith(np.upper())), None)
                if echo is not None and any("Ready." in ln and np.upper() not in ln.upper()
                                            for ln in cur[echo + 1:]):
                    lines = cur[echo:]
                    finished = True
                    break
                where = d.cmd({"cmd": "where"})["result"]
                if echo is None and where.get("bank") == 0x01 and cur != lines \
                        and any("Ready." in ln for ln in cur[-6:]):
                    kern += 1
                    if kern >= (2 if slice_max == CHUNK else 6):
                        lines = cur
                        finished = True
                        break
                else:
                    kern = 0
                pc = where["pc"]
                pinned = pinned + 1 if pc == last_pc else 0
                last_pc = pc
                if pinned >= 8:
                    lines = cur
                    break
                lines = cur
                if slice_max == CHUNK and _ > 40:
                    slice_max = CHUNK // 20   # the rc8-emu.py race guard
            uart_f.flush()
            with open(uart_out, "rb") as f:
                f.seek(before_uart)
                delta = f.read().decode(errors="replace")
            print("--- run %d: %s" % (i, np))
            print("    screen after echo: %r" % (" | ".join(lines),))
            print("    UART delta: %r" % (delta,))
            if not finished:
                failures.append("%s: no fresh Ready. observed (abnormal end)" % np)
                continue
            if want_uart is not None:
                if delta != want_uart:
                    failures.append("%s: UART %r != expected %r" % (np, delta, want_uart))
            elif delta != "":
                failures.append("%s: unexpected UART output %r" % (np, delta))
            if want_screen:
                joined = " ".join(lines)
                if want_screen not in joined:
                    failures.append("%s: screen missing %r: %r" % (np, want_screen, joined))
    finally:
        proc.terminate()
        try:
            proc.wait(timeout=5)
        except subprocess.TimeoutExpired:
            proc.kill()
        uart_f.close()
        sock.close()

    # Hygiene: no stale emulator instances may survive (AGENTS.md).
    ps = subprocess.run(["ps", "-eo", "comm"], capture_output=True, text=True).stdout
    stale = sum(1 for ln in ps.splitlines() if ln.strip() == "hc800emulator.exe"
                or ln.strip() == "hc800emulator")
    print("--- emulator processes still running: %d" % stale)
    print("--- scratch kept at: %s" % td)

    if failures:
        print("--- SMOKE FAILURES:")
        for f in failures:
            print("    " + f)
        return 1
    print("--- SMOKE PASS: all %d runs met their expectations." % len(PROGRAMS))
    return 0


def main():
    os.makedirs(os.path.expanduser("~/.local/tmp"), exist_ok=True)
    if not check_prereqs():
        return 2
    return run()


if __name__ == "__main__":
    sys.exit(main())
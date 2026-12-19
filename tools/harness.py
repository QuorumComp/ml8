#!/usr/bin/env python3
"""harness.py — the reusable emulator acceptance harness for ml8 (M6 task 3).

The shared machinery behind BOTH battery drivers:

  - ``tools/smoke.py``      — the M2–M5 witness battery (33 runs);
  - ``tools/acceptance.py`` — the brief §6 acceptance battery.

Design (plan M6 task 3, formalising the hc800-mf-demo/run.py pattern that
smoke.py already proved out):

  * ONE emulator instance per battery: launched ``--headless --fast
    --dbg-port PORT -u <scratch-dir>`` — the UART file-host mode makes every
    ``KDebugCharacterOut`` character land on the emulator's STDOUT (the headless
    debug protocol has no UART command and the screen is not the UART
    channel), which is how trap messages are captured;
  * the FAT volume is materialised from the disk template and staged with
    ``mcopy`` (8.3 names; NP stems kept ≤ 7 chars);
  * programs are built with the PRODUCT CLI (``ml8 build``), which keeps the
    xlink relative-path discipline internally (xlink v1.3.4 mishandles
    absolute-path positional arguments — M4 disposition) and guards that the
    image exists and is non-empty;
  * runs are driven through the debug socket at the ``Ready.`` prompt and
    verified by (a) a FRESH ``Ready.`` below the echoed command (the program
    exited through SYS KExit) and (b) the caller's exact expectations —
    screen lines and/or exact UART bytes;
  * slice budgets guard against hangs; a flaky run is re-run, never silently
    skipped (the drivers decide);
  * hygiene: the emulator process is always terminated and no stale instance
    may survive (repo rule: count via ``ps -eo comm``).

Env overrides: HC800_EMULATOR, HC800_FW, HC800_FONT, HC800_DISK, ML8_BIN,
ML8_MOTOR, ML8_XLINK (the latter two are consumed by ``ml8 build`` itself).
"""
import json
import lzma
import os
import re
import shutil
import socket
import subprocess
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
MDIR = shutil.which("mdir") or "mdir"
ML8 = os.environ.get("ML8_BIN", os.path.join(ML8ROOT, "target", "debug", "ml8"))
MOTOR = shutil.which("motorrc8")
XLINK = shutil.which("xlink")

CHUNK = 2_000_000          # instructions per poll slice
BOOT_BUDGET = 120          # slices before the first Ready.
RUN_BUDGET = 600           # slices for a program itself


def check_prereqs(extra_paths=()):
    """Every path/tool a battery needs. Returns the list of missing items
    (empty = all present)."""
    missing = [p for p in (EMU, BOOT, KERNEL, FONT, DISK, ML8, *extra_paths)
               if not os.path.exists(p)]
    for tool, name in ((MOTOR, "motorrc8"), (XLINK, "xlink")):
        if tool is None:
            missing.append(name + " (not on PATH)")
    if shutil.which(MCOPY) is None:
        missing.append("mcopy (mtools)")
    if shutil.which(MDIR) is None:
        missing.append("mdir (mtools)")
    return missing


def materialise_disk(dst):
    """Copy the (optionally xz-compressed) disk template to dst."""
    with open(DISK, "rb") as fin:
        data = fin.read()
    if DISK.endswith(".xz"):
        data = lzma.decompress(data)
    with open(dst, "wb") as fout:
        fout.write(data)


def make_scratch(prefix):
    """A fresh scratch directory under ~/.local/tmp (repo hygiene: scratch
    never goes to /tmp)."""
    os.makedirs(os.path.expanduser("~/.local/tmp"), exist_ok=True)
    return tempfile.mkdtemp(prefix=prefix, dir=os.path.expanduser("~/.local/tmp"))


def stage_file(img, host_path, image_name):
    """mcopy one file onto the volume root (overwrite). Runs with the file's
    own directory as cwd and a relative source name (the discipline the
    M4 disposition pinned for the toolchain invocations)."""
    d = os.path.dirname(os.path.abspath(host_path)) or "."
    b = os.path.basename(host_path)
    subprocess.run([MCOPY, "-s", "-o", "-i", os.path.abspath(img), b, "::" + image_name],
                   check=True, cwd=d,
                   stdout=subprocess.DEVNULL, stderr=subprocess.STDOUT,
                   timeout=60)


def count_root(img):
    """The number of files on the volume root (via mtools' mdir summary —
    this mtools build has no `mls -1`) — the Dir.list expectation without
    hardcoding the template's contents."""
    out = subprocess.run([MDIR, "-i", img, "::"],
                         capture_output=True, text=True, timeout=60)
    if out.returncode != 0:
        raise RuntimeError("mdir failed: %s" % out.stderr.strip())
    m = re.search(r"(\d+) files", out.stdout)
    if m is None:
        raise RuntimeError("cannot parse the mdir summary:\n%s" % out.stdout)
    return int(m.group(1))


def build_with_cli(src, out_np, heap=None, extras=None, cwd=None):
    """Build one program through the PRODUCT CLI (``ml8 build``).

    Returns the delivered image path. Raises RuntimeError with the tool's
    output on any failure — the CLI keeps the xlink relative-path discipline
    and the usage-and-exit-0 guard internally.
    """
    cmd = [ML8, "build", src, "-o", out_np]
    if heap is not None:
        cmd += ["--heap", str(heap)]
    for e in (extras or []):
        cmd.append(e)
    r = subprocess.run(cmd, capture_output=True, text=True, timeout=300, cwd=cwd)
    if r.returncode != 0:
        raise RuntimeError("ml8 build failed on %s (exit %d):\n%s%s"
                           % (src, r.returncode, r.stdout, r.stderr))
    if not (os.path.exists(out_np) and os.path.getsize(out_np) > 0):
        raise RuntimeError("ml8 build delivered no image at %s" % out_np)
    return out_np


class Dbg:
    """The emulator's debug socket: JSON commands, one per line; `event`
    records are skipped (as in hc800-mf-demo/run.py)."""

    def __init__(self, sock):
        self.sock = sock
        self.f = sock.makefile("rwb")

    def cmd(self, o):
        while True:
            self.f.write(json.dumps(o).encode() + b"\n")
            self.f.flush()
            while True:
                line = self.f.readline()
                if not line:
                    # M6 review (optional item): a closed socket is a clean,
                    # named failure — never a bare JSON decode traceback.
                    raise RuntimeError(
                        "debug connection lost: the emulator closed the socket "
                        "(it may have crashed)")
                r = json.loads(line)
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


def launch(td, uartdir, extra_emu_args=()):
    """Start the emulator (headless + fast + debug port + `-u` UART file
    host) from td, retrying the socket bring-up. Returns (proc, sock,
    uart_f); raises RuntimeError when it never comes up. The caller owns
    uart_f (flush/close) and must terminate proc."""
    os.makedirs(uartdir, exist_ok=True)
    uart_out = os.path.join(td, "uart_out.txt")
    uart_f = open(uart_out, "wb")
    sock = None
    proc = None
    last_err = ""
    for _ in range(6):
        probe = socket.socket()
        probe.bind(("127.0.0.1", 0))
        port = probe.getsockname()[1]
        probe.close()
        proc = subprocess.Popen(
            [EMU, "--headless", "--fast", "--dbg-port", str(port), "-u", uartdir,
             *extra_emu_args, "boot.bin", "kernel.bin", "font.bin", "run.img"],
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
        try:
            last_err = proc.stderr.read().decode(errors="replace")
        except Exception:
            last_err = ""
    if not sock:
        uart_f.close()
        raise RuntimeError("emulator/debug socket did not come up:\n" + last_err[-2000:])
    sock.settimeout(180)
    return proc, Dbg(sock), uart_f, uart_out


def wait_boot(d):
    """Run until the kernel's first Ready prompt. The boot ROM may stop at
    its UART-host menu ("Kernel in memory OK, check UART host / Press U to
    load kernel over UART / Press any other key to use kernel in memory") —
    answer it with a plain keypress so the in-memory kernel boots (the -u
    file host needs no U-load)."""
    answered = False
    for _ in range(BOOT_BUDGET):
        d.cmd({"cmd": "cont", "max": CHUNK})
        scr = d.screen()
        if any("Ready." in ln for ln in scr):
            return True
        if not answered and any("Press" in ln for ln in scr):
            d.type(" ")
            answered = True
    return False


def boot_failure_dump(proc, n=1500):
    """M6 review minor 5 (the pre-M6 smoke.py behaviour, restored): on a
    ``wait_boot`` timeout the driver calls this to print the emulator's
    stderr tail — the one channel a boot failure speaks on. Terminates the
    instance first so the stderr pipe reaches EOF; the driver's finally
    block terminates again (idempotent)."""
    terminate(proc)
    err = ""
    try:
        if proc.stderr is not None:
            err = proc.stderr.read().decode(errors="replace")
    except Exception:
        err = ""
    if err.strip():
        print(err[-n:])


class RunResult:
    """One program run: whether a fresh Ready. appeared, the screen lines
    from the echo onward, and the exact UART bytes produced during the run."""

    def __init__(self, finished, lines, delta):
        self.finished = finished
        self.lines = lines
        self.delta = delta


def run_program(d, np, pre, uart_f, uart_out, before, run_budget=RUN_BUDGET):
    """Type the program at the prompt (optional pre-typed command text
    between the program name and the newline) and run until a fresh Ready.
    appears below the echoed command — or the budgets/hangs end the run.

    The loop mirrors the smoke.py original: screen polling for the echo +
    a fresh Ready., a kernel-bank fallback (the prompt may have been eaten
    while the kernel re-initialised), a pinned-PC hang guard and the
    rc8-emu.py race-guard slice shrink after 40 slices.
    """
    d.type(np + ((" " + pre) if pre else "") + "\n")
    slice_max = CHUNK
    finished = False
    lines = []
    pinned = 0
    last_pc = None
    kern = 0
    for i in range(run_budget):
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
        if slice_max == CHUNK and i > 40:
            slice_max = CHUNK // 20   # the rc8-emu.py race guard
    uart_f.flush()
    with open(uart_out, "rb") as f:
        f.seek(before)
        delta = f.read().decode(errors="replace")
    return RunResult(finished, lines, delta)


def terminate(proc):
    """Always terminate the emulator (kill on hang-up)."""
    proc.terminate()
    try:
        proc.wait(timeout=5)
    except subprocess.TimeoutExpired:
        proc.kill()


def stale_emulator_count():
    """Stale emulator instances (repo rule: count via `ps -eo comm`, not
    pgrep -f — the counting shell would match itself)."""
    ps = subprocess.run(["ps", "-eo", "comm"], capture_output=True, text=True).stdout
    return sum(1 for ln in ps.splitlines()
               if ln.strip() in ("hc800emulator.exe", "hc800emulator"))


def prepare_volume(td):
    """Copy boot/kernel/font into td and materialise run.img. Returns the
    image path."""
    for src, dst in ((BOOT, "boot.bin"), (KERNEL, "kernel.bin"), (FONT, "font.bin")):
        shutil.copy(src, os.path.join(td, dst))
    img = os.path.join(td, "run.img")
    materialise_disk(img)
    return img

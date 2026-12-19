#!/usr/bin/env python3
"""crash_probe.py — boot, break at the kernel's FailEntry, run a program,
and dump the register-stack state at the fault stop."""
import json, os, shutil, socket, subprocess, sys, tempfile, time, lzma

ROOT = "/home/ces/dev/hc800-meta"
EMU = f"{ROOT}/emulator/_build/default/hc800emulator.exe"
FW = f"{ROOT}/hc800/firmware"
SRC = sys.argv[1] if len(sys.argv) > 1 else os.path.expanduser("~/.local/tmp/ml8-m4/pA.ml8")

td = tempfile.mkdtemp(prefix="ml8-crash-", dir=os.path.expanduser("~/.local/tmp"))
shutil.copy(f"{FW}/_image_/boot.bin", td + "/boot.bin")
shutil.copy(f"{FW}/_image_/kernel.bin", td + "/kernel.bin")
shutil.copy(f"{FW}/kernel/kernel.sym", td + "/kernel.sym")
shutil.copy(f"{FW}/kernel/kernel.lst", td + "/kernel.lst")
shutil.copy(f"{ROOT}/hc800/data/font.bin", td + "/font.bin")
data = open(f"{ROOT}/sdcc/support/regression/ports/rc8/disk-base.img.xz", "rb").read()
open(td + "/run.img", "wb").write(lzma.decompress(data))
stem = os.path.basename(SRC)[:-4]
subprocess.run(["/home/ces/dev/hc800-meta/ml8/target/debug/ml8", "--emit-asm", SRC, "-o", f"{td}/{stem}.asm"], check=True)
for args in (["motorrc8", "-o", f"{stem}.o", f"{stem}.asm"],
             ["xlink", "-chc8s", "-fhc800", "-sEntry", "-m", f"{stem}.map", "-o", f"{stem}.bin", f"{stem}.o"]):
    subprocess.run(args, check=True, cwd=td)
np = stem.upper() + ".NP"
shutil.copy(f"{td}/{stem}.bin", f"{td}/{np}")
subprocess.run(["mcopy", "-s", "-o", "-i", f"{td}/run.img", f"{td}/{np}", "::" + np], check=True, cwd=td, stdout=subprocess.DEVNULL)

probe = socket.socket(); probe.bind(("127.0.0.1", 0)); port = probe.getsockname()[1]; probe.close()
uart = open(td + "/uart_out.txt", "wb")
proc = subprocess.Popen([EMU, "--headless", "--fast", "--dbg-port", str(port), "-k", "kernel",
                         "boot.bin", "kernel.bin", "font.bin", "run.img"],
                        cwd=td, stdout=uart, stderr=subprocess.DEVNULL)
sock = None
for _ in range(50):
    if proc.poll() is not None: break
    try: sock = socket.create_connection(("127.0.0.1", port), 0.2); break
    except OSError: time.sleep(0.1)
f = sock.makefile("rwb"); sock.settimeout(120)

def raw(o):
    f.write(json.dumps(o).encode() + b"\n"); f.flush()

def cmd(o):
    while True:
        raw(o)
        while True:
            r = json.loads(f.readline())
            if "event" not in r:
                return r

def wait_stop(budget_s=90):
    """Read lines until a `stopped` event (or timeout)."""
    deadline = time.time() + budget_s
    while time.time() < deadline:
        line = f.readline()
        if not line:
            return None
        r = json.loads(line)
        if r.get("event") == "stopped":
            return r
    return None

def screen(): return [l.rstrip() for l in cmd({"cmd": "screen"})["result"]["lines"] if l.strip()]
def type(t):
    for ch in t:
        while True:
            r = cmd({"cmd": "key", "code": ch})
            if r.get("result", {}).get("accepted"): break
            raw({"cmd": "cont", "max": 2_000_000})
            wait_stop(30)
        raw({"cmd": "cont", "max": 100_000})
        wait_stop(30)

answered = False
for _ in range(120):
    raw({"cmd": "cont", "max": 2_000_000})
    st = wait_stop(60)
    scr = screen()
    if any("Ready." in l for l in scr): break
    if not answered and any("Press" in l for l in scr):
        type(" "); answered = True
print("baseline stack_pointers:", cmd({"cmd": "regs"})["result"].get("stack_pointers"))
r = cmd({"cmd": "break", "symbol": "FailEntry"})
print("break FailEntry:", r)
type(np + "\n")
raw({"cmd": "cont", "max": 30_000_000})
ev = wait_stop(120)
print("stop event:", ev)
if ev and ev.get("reason") == "breakpoint":
    print("WHERE:", cmd({"cmd": "where"})["result"])
    regs = cmd({"cmd": "regs"})["result"]
    print("STACK_POINTERS:", regs.get("stack_pointers"))
    print("REGS:", {k: regs["registers"].get(k) for k in ("ft", "bc", "de", "hl")})
    w = cmd({"cmd": "where"})["result"]
    dis = cmd({"cmd": "disasm", "addr": w.get("address", 0), "count": 8})["result"]
    print("DISASM:", json.dumps(dis)[:600])
else:
    print("screen:", screen()[-6:])
uart.close()
proc.terminate()
try: proc.wait(timeout=5)
except subprocess.TimeoutExpired: proc.kill()
print("UART:", open(td + "/uart_out.txt", "rb").read().decode(errors="replace")[-200:])
print("scratch:", td)
#!/usr/bin/env python3
"""step_probe.py — boot, break at a client address, run a program, then
single-step through the exit path dumping stack pointers at each stop."""
import json, os, shutil, socket, subprocess, sys, tempfile, time, lzma

ROOT = "/home/ces/dev/hc800-meta"
EMU = f"{ROOT}/emulator/_build/default/hc800emulator.exe"
FW = f"{ROOT}/hc800/firmware"
SRC = sys.argv[1]
BIN = sys.argv[2]
BREAK_ADDR = int(sys.argv[3], 0)
STEPS = int(sys.argv[4]) if len(sys.argv) > 4 else 30

td = tempfile.mkdtemp(prefix="ml8-step-", dir=os.path.expanduser("~/.local/tmp"))
shutil.copy(f"{FW}/_image_/boot.bin", td + "/boot.bin")
shutil.copy(f"{FW}/_image_/kernel.bin", td + "/kernel.bin")
shutil.copy(f"{ROOT}/hc800/data/font.bin", td + "/font.bin")
data = open(f"{ROOT}/sdcc/support/regression/ports/rc8/disk-base.img.xz", "rb").read()
open(td + "/run.img", "wb").write(lzma.decompress(data))
stem = os.path.basename(SRC)[:-4]
shutil.copy(BIN, f"{td}/{stem}.bin")
np = stem.upper() + ".NP"
shutil.copy(f"{td}/{stem}.bin", f"{td}/{np}")
subprocess.run(["mcopy", "-s", "-o", "-i", f"{td}/run.img", f"{td}/{np}", "::" + np],
               check=True, cwd=td, stdout=subprocess.DEVNULL)

probe = socket.socket(); probe.bind(("127.0.0.1", 0)); port = probe.getsockname()[1]; probe.close()
uart = open(td + "/uart_out.txt", "wb")
proc = subprocess.Popen([EMU, "--headless", "--fast", "--dbg-port", str(port),
                         "boot.bin", "kernel.bin", "font.bin", "run.img"],
                        cwd=td, stdout=uart, stderr=subprocess.DEVNULL)
sock = None
for _ in range(50):
    if proc.poll() is not None: break
    try: sock = socket.create_connection(("127.0.0.1", port), 0.2); break
    except OSError: time.sleep(0.1)
f = sock.makefile("rwb"); sock.settimeout(180)

def cmd(o):
    while True:
        f.write(json.dumps(o).encode() + b"\n"); f.flush()
        while True:
            r = json.loads(f.readline())
            if "event" not in r: return r

def screen(): return [l.rstrip() for l in cmd({"cmd": "screen"})["result"]["lines"] if l.strip()]
def type(t):
    for ch in t:
        while True:
            r = cmd({"cmd": "key", "code": ch})
            if r.get("result", {}).get("accepted"): break
            cmd({"cmd": "cont", "max": 2_000_000})
        cmd({"cmd": "cont", "max": 100_000})

answered = False
for _ in range(120):
    cmd({"cmd": "cont", "max": 2_000_000})
    scr = screen()
    if any("Ready." in l for l in scr): break
    if not answered and any("Press" in l for l in scr):
        type(" "); answered = True
print("booted; baseline sp:", cmd({"cmd": "regs"})["result"].get("stack_pointers"))
print("break:", cmd({"cmd": "break", "addr": BREAK_ADDR}))
type(np + "\n")
stopped = False
for i in range(80):
    cmd({"cmd": "cont", "max": 2_000_000})
    st = cmd({"cmd": "status"})["result"]
    if not st.get("running", True):
        stopped = True
        print("STOPPED at iter", i, ":", st)
        break
if not stopped:
    print("never stopped; screen:", screen()[-4:])
else:
    regs = cmd({"cmd": "regs"})["result"]
    print("at break: where=", cmd({"cmd": "where"})["result"], "sp=", regs.get("stack_pointers"))
    # Snapshot cells (BSS): read via mem (code space as seen by the CPU).
    for a in (0xC01D, 0xC01E, 0xC01F, 0xC020):
        try:
            m = cmd({"cmd": "mem", "addr": a, "len": 1})["result"]
            print("mem %04X:" % a, m.get("hex"))
        except Exception as e:
            print("mem %04X err: %s" % (a, e))
    for j in range(STEPS):
        cmd({"cmd": "step"})
        st = cmd({"cmd": "status"})["result"]
        w = cmd({"cmd": "where"})["result"]
        regs = cmd({"cmd": "regs"})["result"]
        try:
            dis = cmd({"cmd": "disasm", "addr": w.get("address", 0), "count": 1})["result"]["instructions"]
            txt = dis[0]["text"] if dis else "?"
        except Exception:
            txt = "?"
        print("step %2d: pc=%s bank=%s %-22s sp=%s" % (j, w.get("pc"), w.get("bank"), txt.strip(), regs.get("stack_pointers")))
        if not st.get("running", True):
            pass  # step always stops
uart.close()
proc.terminate()
try: proc.wait(timeout=5)
except subprocess.TimeoutExpired: proc.kill()
print("UART:", open(td + "/uart_out.txt", "rb").read().decode(errors="replace")[-120:])
print("scratch:", td)
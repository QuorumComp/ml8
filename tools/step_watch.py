#!/usr/bin/env python3
"""step_watch.py — run a raw-asm NP to its forever-loop, then single-step
while watching stack pointers / interrupts."""
import json, os, shutil, socket, subprocess, sys, tempfile, time, lzma

ROOT = "/home/ces/dev/hc800-meta"
EMU = f"{ROOT}/emulator/_build/default/hc800emulator.exe"
FW = f"{ROOT}/hc800/firmware"
ASM = sys.argv[1]
NP = sys.argv[2]           # 8.3 name
STEPS = int(sys.argv[3]) if len(sys.argv) > 3 else 30

td = tempfile.mkdtemp(prefix="ml8-sw-", dir=os.path.expanduser("~/.local/tmp"))
shutil.copy(f"{FW}/_image_/boot.bin", td + "/boot.bin")
shutil.copy(f"{FW}/_image_/kernel.bin", td + "/kernel.bin")
shutil.copy(f"{ROOT}/hc800/data/font.bin", td + "/font.bin")
data = open(f"{ROOT}/sdcc/support/regression/ports/rc8/disk-base.img.xz", "rb").read()
open(td + "/run.img", "wb").write(lzma.decompress(data))
stem = os.path.splitext(os.path.basename(ASM))[0]
subprocess.run(["motorrc8", "-o", stem + ".o", stem + ".asm"], check=True,
               cwd=os.path.dirname(os.path.abspath(ASM)))
shutil.copy(os.path.join(os.path.dirname(os.path.abspath(ASM)), stem + ".o"), td + "/" + stem + ".o")
subprocess.run(["xlink", "-chc8s", "-fhc800", "-sEntry", "-m", stem + ".map", "-o", NP, stem + ".o"],
               check=True, cwd=td)
subprocess.run(["mcopy", "-s", "-o", "-i", f"{td}/run.img", f"{td}/{NP}", "::" + NP],
               check=True, cwd=td, stdout=subprocess.DEVNULL)
mp = open(td + "/" + stem + ".map").read()
print("MAP:", mp.replace("\n", " | "))

probe = socket.socket(); probe.bind(("127.0.0.1", 0)); port = probe.getsockname()[1]; probe.close()
uart = open(td + "/uart.txt", "wb")
proc = subprocess.Popen([EMU, "--headless", "--fast", "--dbg-port", str(port),
                         "boot.bin", "kernel.bin", "font.bin", "run.img"],
                        cwd=td, stdout=uart, stderr=subprocess.DEVNULL)
sock = None
for _ in range(50):
    try: sock = socket.create_connection(("127.0.0.1", port), 0.2); break
    except OSError: time.sleep(0.1)
f = sock.makefile("rwb"); sock.settimeout(120)
def cmd(o):
    while True:
        f.write(json.dumps(o).encode() + b"\n"); f.flush()
        while True:
            r = json.loads(f.readline())
            if "event" not in r: return r
def screen(): return [l.rstrip() for l in cmd({"cmd": "screen"})["result"]["lines"] if l.strip()]
answered = False
for i in range(120):
    cmd({"cmd": "cont", "max": 2_000_000})
    scr = screen()
    if any("Ready." in l for l in scr): break
    if not answered and any("Press" in l for l in scr):
        while True:
            r = cmd({"cmd": "key", "code": " "})
            if r.get("result", {}).get("accepted"): break
            cmd({"cmd": "cont", "max": 2_000_000})
        cmd({"cmd": "cont", "max": 100_000}); answered = True
print("booted")
break_at = os.environ.get("BREAK_AT", "")
if break_at:
    print("break:", cmd({"cmd": "break", "addr": int(break_at, 0)}))
for ch in NP + "\n":
    while True:
        r = cmd({"cmd": "key", "code": ch})
        if r.get("result", {}).get("accepted"): break
        cmd({"cmd": "cont", "max": 100_000})
    cmd({"cmd": "cont", "max": 50_000})
# let it reach the loop (or the breakpoint)
for i in range(6):
    cmd({"cmd": "cont", "max": 1_000_000})
    if break_at:
        st = cmd({"cmd": "status"})["result"]
        w2 = cmd({"cmd": "where"})["result"]
        if not st.get("running", True) and w2.get("pc") == int(break_at, 0):
            print("BREAK HIT at", w2)
            break
w = cmd({"cmd": "where"})["result"]
regs = cmd({"cmd": "regs"})["result"]
print("pre-step: where=", w, "sp=", regs.get("stack_pointers"), "ints=", regs.get("interrupts"))
import re
for name in ("c0", "c1", "c2", "c3"):
    m = re.search(r"\$([0-9A-Fa-f]+) \| " + name + r" ", mp)
    if m:
        a = int(m.group(1), 16)
        try:
            r = cmd({"cmd": "mem", "addr": a, "len": 1})["result"]
            print("cell %s @ $%04X (code): %s" % (name, a, r.get("hex")))
        except Exception as e:
            print("cell", name, "err", e)
for j in range(STEPS):
    cmd({"cmd": "step"})
    w = cmd({"cmd": "where"})["result"]
    regs = cmd({"cmd": "regs"})["result"]
    print("step %2d: pc=%s bank=%s sp=%s ints=%s" % (j, w.get("pc"), w.get("bank"),
          regs.get("stack_pointers"), regs.get("interrupts")))
proc.terminate()
try: proc.wait(timeout=5)
except subprocess.TimeoutExpired: proc.kill()
uart.close()
print("scratch:", td)
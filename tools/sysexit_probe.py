#!/usr/bin/env python3
"""sysexit_probe.py — run an NP (given as a built .bin), break at the kernel
SysExit, dump the register banks (ring cells) and step the exit sequence."""
import json, os, shutil, socket, subprocess, sys, tempfile, time, lzma

ROOT = "/home/ces/dev/hc800-meta"
EMU = f"{ROOT}/emulator/_build/default/hc800emulator.exe"
FW = f"{ROOT}/hc800/firmware"
NP = sys.argv[1]           # path to the linked NP bin
SYSEXT = int(sys.argv[2], 0) if len(sys.argv) > 2 else 0x27A
STEPS = int(sys.argv[3]) if len(sys.argv) > 3 else 12

td = tempfile.mkdtemp(prefix="ml8-sx-", dir=os.path.expanduser("~/.local/tmp"))
uartdir = os.path.join(td, "uart"); os.makedirs(uartdir)
shutil.copy(f"{FW}/_image_/boot.bin", td + "/boot.bin")
shutil.copy(f"{FW}/_image_/kernel.bin", td + "/kernel.bin")
shutil.copy(f"{ROOT}/hc800/data/font.bin", td + "/font.bin")
shutil.copy(f"{FW}/kernel/kernel.sym", td + "/kernel.sym")
shutil.copy(f"{FW}/kernel/kernel.lst", td + "/kernel.lst")
data = open(f"{ROOT}/sdcc/support/regression/ports/rc8/disk-base.img.xz", "rb").read()
open(td + "/run.img", "wb").write(lzma.decompress(data))
np = os.path.basename(NP).replace(".bin", "").upper() + ".NP"
shutil.copy(NP, td + "/" + np)
shutil.copy(NP, os.path.join(uartdir, np))
subprocess.run(["mcopy", "-s", "-o", "-i", td + "/run.img", td + "/" + np, "::" + np],
               check=True, cwd=td, stdout=subprocess.DEVNULL)
probe = socket.socket(); probe.bind(("127.0.0.1", 0)); port = probe.getsockname()[1]; probe.close()
uart = open(td + "/uart.txt", "wb")
args = [EMU, "--headless", "--fast", "--dbg-port", str(port), "-k", "kernel", "-u", uartdir,
        "boot.bin", "kernel.bin", "font.bin", "run.img"]
proc = subprocess.Popen(args, cwd=td, stdout=uart, stderr=subprocess.DEVNULL)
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
def cont_wait(n, budget=60):
    f.write(json.dumps({"cmd": "cont", "max": n}).encode() + b"\n"); f.flush()
    deadline = time.time() + budget
    while time.time() < deadline:
        line = f.readline()
        if not line: return None
        r = json.loads(line)
        if r.get("event") == "stopped": return r
    return None
def screen(): return [l.rstrip() for l in cmd({"cmd": "screen"})["result"]["lines"] if l.strip()]
answered = False
for i in range(120):
    cont_wait(2_000_000)
    scr = screen()
    if any("Ready." in l for l in scr): break
    if not answered and any("Press" in l for l in scr):
        while True:
            r = cmd({"cmd": "key", "code": " "})
            if r.get("result", {}).get("accepted"): break
            cont_wait(2_000_000)
        cont_wait(100_000); answered = True
print("booted")
print("break:", cmd({"cmd": "break", "addr": SYSEXT}))
for ch in np + "\n":
    while True:
        r = cmd({"cmd": "key", "code": ch})
        if r.get("result", {}).get("accepted"): break
        cont_wait(100_000)
    cont_wait(50_000)
hit = False
for i in range(40):
    ev = cont_wait(2_000_000)
    st = cmd({"cmd": "status"})["result"]
    w = cmd({"cmd": "where"})["result"]
    if not st.get("running", True) and w.get("pc") == SYSEXT:
        hit = True
        print("=== SysExit HIT at slice", i, w)
        regs = cmd({"cmd": "regs"})["result"]
        print("=== banks:", json.dumps(regs.get("registers")))
        print("=== sps:", regs.get("stack_pointers"))
        for j in range(STEPS):
            cmd({"cmd": "step"})
            w = cmd({"cmd": "where"})["result"]
            regs = cmd({"cmd": "regs"})["result"]
            try:
                d = cmd({"cmd": "disasm", "addr": w.get("address", 0), "count": 1})["result"]["instructions"]
                txt = d[0]["text"] if d else "?"
            except Exception:
                txt = "?"
            print("=== step %2d: pc=%s bank=%s %-18s sps=%s hl=%s" % (
                j, w.get("pc"), w.get("bank"), txt.strip(),
                regs.get("stack_pointers"), regs["registers"].get("hl")))
        break
if not hit:
    print("=== SysExit never hit; screen:", screen()[-3:])
    print("=== where:", cmd({"cmd": "where"})["result"])
uart.close()
proc.terminate()
try: proc.wait(timeout=5)
except subprocess.TimeoutExpired: proc.kill()
print("=== scratch:", td)
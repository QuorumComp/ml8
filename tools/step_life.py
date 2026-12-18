#!/usr/bin/env python3
"""step_life.py — type a program name, press Return, then single-step the
whole (small) client lifecycle logging pc/bank/stack-pointers per step."""
import json, os, shutil, socket, subprocess, sys, tempfile, time, lzma

ROOT = "/home/ces/dev/hc800-meta"
EMU = f"{ROOT}/emulator/_build/default/hc800emulator.exe"
FW = f"{ROOT}/hc800/firmware"
NP = sys.argv[1]
STEPS = int(sys.argv[2]) if len(sys.argv) > 2 else 700
NO_U = os.environ.get("NO_U", "") == "1"

td = tempfile.mkdtemp(prefix="ml8-sl-", dir=os.path.expanduser("~/.local/tmp"))
uartdir = os.path.join(td, "uart"); os.makedirs(uartdir)
shutil.copy(f"{FW}/_image_/boot.bin", td + "/boot.bin")
shutil.copy(f"{FW}/_image_/kernel.bin", td + "/kernel.bin")
shutil.copy(f"{ROOT}/hc800/data/font.bin", td + "/font.bin")
data = open(f"{ROOT}/sdcc/support/regression/ports/rc8/disk-base.img.xz", "rb").read()
open(td + "/run.img", "wb").write(lzma.decompress(data))
np = os.path.basename(NP).replace(".bin", "").upper() + ".NP"
shutil.copy(NP, td + "/" + np)
if not NO_U:
    shutil.copy(NP, os.path.join(uartdir, np))
subprocess.run(["mcopy", "-s", "-o", "-i", td + "/run.img", td + "/" + np, "::" + np],
               check=True, cwd=td, stdout=subprocess.DEVNULL)
probe = socket.socket(); probe.bind(("127.0.0.1", 0)); port = probe.getsockname()[1]; probe.close()
uart = open(td + "/uart.txt", "wb")
args = [EMU, "--headless", "--fast", "--dbg-port", str(port)]
if not NO_U: args += ["-u", uartdir]
args += ["boot.bin", "kernel.bin", "font.bin", "run.img"]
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
            r = cmd({"cmd": "key", "code": ch})
            if r.get("result", {}).get("accepted"): break
            cont_wait(2_000_000)
        cont_wait(100_000); answered = True
print("booted; pre-run sp:", cmd({"cmd": "regs"})["result"].get("stack_pointers"))
# Type the name WITHOUT Return, then step from the first instruction of the
# command processing... simpler: send Return via key, then step immediately.
for ch in np:
    while True:
        r = cmd({"cmd": "key", "code": ch})
        if r.get("result", {}).get("accepted"): break
        cont_wait(50_000)
cmd({"cmd": "key", "code": "\n"})
# small cont to let the kernel pick the line up and jump into the client
cont_wait(300_000)
rows = []
for j in range(STEPS):
    cmd({"cmd": "step"})
    w = cmd({"cmd": "where"})["result"]
    regs = cmd({"cmd": "regs"})["result"]
    sp = regs.get("stack_pointers")
    rows.append((j, w.get("pc"), w.get("bank"), sp.get("ft"), sp.get("bc"), sp.get("de"), sp.get("hl")))
    if j % 25 == 0:
        print("step %3d: pc=%s bank=%s ft=%s bc=%s de=%s hl=%s" % rows[-1])
print("screen:", screen()[-3:])
uart.close()
proc.terminate()
try: proc.wait(timeout=5)
except subprocess.TimeoutExpired: proc.kill()
# compact dump: transitions only
prev = None
for r in rows:
    key = (r[1], r[2])
    if key != prev:
        print("TRANS step %3d: pc=%s bank=%s sp=(%s,%s,%s,%s)" % (r[0], r[1], r[2], r[3], r[4], r[5], r[6]))
        prev = key
print("scratch:", td)
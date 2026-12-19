#!/usr/bin/env python3
"""type_sp.py — boot (with/without -u), answer the menu, then type characters
WITHOUT Return, polling the FT stack pointer after each keystroke."""
import json, os, shutil, socket, subprocess, sys, tempfile, time, lzma

ROOT = "/home/ces/dev/hc800-meta"
EMU = f"{ROOT}/emulator/_build/default/hc800emulator.exe"
FW = f"{ROOT}/hc800/firmware"
USE_U = os.environ.get("NO_U", "") == ""
TEXT = os.environ.get("TEXT", "PS.NP")

td = tempfile.mkdtemp(prefix="ml8-tsp-", dir=os.path.expanduser("~/.local/tmp"))
shutil.copy(f"{FW}/_image_/boot.bin", td + "/boot.bin")
shutil.copy(f"{FW}/_image_/kernel.bin", td + "/kernel.bin")
shutil.copy(f"{ROOT}/hc800/data/font.bin", td + "/font.bin")
data = open(f"{ROOT}/sdcc/support/regression/ports/rc8/disk-base.img.xz", "rb").read()
open(td + "/run.img", "wb").write(lzma.decompress(data))
probe = socket.socket(); probe.bind(("127.0.0.1", 0)); port = probe.getsockname()[1]; probe.close()
uart = open(td + "/uart.txt", "wb")
args = [EMU, "--headless", "--fast", "--dbg-port", str(port)]
if USE_U: args += ["-u", "."]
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
def sp(): return cmd({"cmd": "regs"})["result"].get("stack_pointers")

answered = False
saw_menu = False
for i in range(120):
    cont_wait(2_000_000)
    scr = screen()
    if any("Ready." in l for l in scr): break
    if any("Press" in l for l in scr): saw_menu = True
    if not answered and saw_menu:
        while True:
            r = cmd({"cmd": "key", "code": " "})
            if r.get("result", {}).get("accepted"): break
            cont_wait(2_000_000)
        cont_wait(100_000); answered = True
print("booted (menu seen: %s, -u: %s); sp: %s" % (saw_menu, USE_U, sp()))
for ch in TEXT:
    while True:
        r = cmd({"cmd": "key", "code": ch})
        if r.get("result", {}).get("accepted"): break
        cont_wait(100_000)
    cont_wait(50_000)
    print("typed %r: sp=%s scr=%r" % (ch, sp(), screen()[-1][:30]))
# a few more slices idle after typing
for i in range(4):
    cont_wait(500_000)
    print("idle %d: sp=%s" % (i, sp()))
proc.terminate()
try: proc.wait(timeout=5)
except subprocess.TimeoutExpired: proc.kill()
uart.close()
print("scratch:", td)
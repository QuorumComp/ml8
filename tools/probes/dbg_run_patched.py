#!/usr/bin/env python3
"""dbg_run_patched.py — dbg_run.py + an F-3-investigation asm patch.

After emitting the program's asm, rewrites the two walk-seed computations in
ml8_fn_f3probe so the free-list walk is seeded from ml8_free_head (the real
list head) instead of the marker-block addresses (pa-6 / pb-6). The markers
in the pure-source probe never reach the free list (a raw.addr_of read of a
heap binder retains-orphan or move-evaporates it — a separate leak-class
finding), so the source-level seeds only ever walk the leaked marker's rc
word. This patch is INVESTIGATION-ONLY tooling: it edits scratch asm text,
never the compiler or anything shipped.

Usage: identical to dbg_run.py (env knobs inherited).
"""
import json, os, shutil, socket, subprocess, sys, tempfile, time, lzma

# This file lives in ml8/tools/probes/ — one dirname deeper than tools/dbg_run.py,
# so the repo roots take TWO dirnames from HERE (reviewer LOW L1: the original
# copy resolved ML8ROOT to ml8/tools and ROOT to ml8).
HERE = os.path.dirname(os.path.abspath(__file__))
ML8ROOT = os.path.dirname(os.path.dirname(HERE))
ROOT = os.path.dirname(ML8ROOT)
EMU = os.environ.get("HC800_EMULATOR", os.path.join(ROOT, "emulator", "_build", "default", "hc800emulator.exe"))
FW = os.path.join(ROOT, "hc800", "firmware")
FONT = os.path.join(ROOT, "hc800", "data", "font.bin")
DISK = os.path.join(ROOT, "sdcc", "support", "regression", "ports", "rc8", "disk-base.img.xz")
ML8 = os.environ.get("ML8_BIN", os.path.join(ML8ROOT, "target", "debug", "ml8"))


def patch_seed(text):
    """Replace both walk seeds in f3probe with ml8_free_head."""
    a = ("\tpick\tde,3\n"
         "\tld\tft,de\n"
         "\tsub\tft,6\n"
         "\texg\tft,de\n"
         "\tstow\tde,4\n")
    # NB: `ld ft,label` loads the label ADDRESS (immediate); the word-load
    # idiom the emitter itself uses (ml8_alloc) is ld bc,label / ld ft,(bc).
    a2 = ("\tld\tbc,ml8_free_head\n"
          "\tld\tft,(bc)\n"
          "\texg\tft,de\n"
          "\tstow\tde,4\n")
    b = ("\tpick\tde,2\n"
         "\tld\tft,de\n"
         "\tsub\tft,6\n"
         "\texg\tft,de\n"
         "\tstow\tde,5\n")
    b2 = ("\tld\tbc,ml8_free_head\n"
          "\tld\tft,(bc)\n"
          "\texg\tft,de\n"
          "\tstow\tde,5\n")
    na = text.count(a)
    nb = text.count(b)
    if na != 1 or nb != 1:
        raise SystemExit("patch site counts wrong: a=%d b=%d" % (na, nb))
    return text.replace(a, a2).replace(b, b2)


def main():
    src = sys.argv[1]
    heap = []
    if "--heap" in sys.argv:
        heap = ["--heap", sys.argv[sys.argv.index("--heap") + 1]]
    td = tempfile.mkdtemp(prefix="ml8-dbgp-", dir=os.path.expanduser("~/.local/tmp"))
    uartdir = os.path.join(td, "uart"); os.makedirs(uartdir)
    shutil.copy(os.path.join(FW, "_image_", "boot.bin"), td + "/boot.bin")
    shutil.copy(os.path.join(FW, "_image_", "kernel.bin"), td + "/kernel.bin")
    shutil.copy(FONT, td + "/font.bin")
    data = open(DISK, "rb").read()
    if DISK.endswith(".xz"): data = lzma.decompress(data)
    open(td + "/run.img", "wb").write(data)
    stem = os.path.basename(src)[:-4]
    r = subprocess.run([ML8, "--emit-asm", src] + heap + ["-o", td + "/" + stem + ".asm"], capture_output=True, text=True)
    if r.returncode: print("EMIT FAIL:", r.stderr); return 2
    # --- the investigation patch ---
    path = td + "/" + stem + ".asm"
    text = open(path).read()
    open(path, "w").write(patch_seed(text))
    # -------------------------------
    for args in (["motorrc8", "-o", stem + ".o", stem + ".asm"],
                 ["xlink", "-chc8s", "-fhc800", "-sEntry", "-m", stem + ".map", "-o", stem + ".bin", stem + ".o"]):
        r = subprocess.run(args, capture_output=True, text=True, cwd=td)
        if r.returncode: print("TOOL FAIL:", r.stderr); return 2
    np = stem.upper() + ".NP"
    shutil.copy(td + "/" + stem + ".bin", td + "/" + np)
    subprocess.run(["mcopy", "-s", "-o", "-i", td + "/run.img", td + "/" + np, "::" + np], check=True, cwd=td, stdout=subprocess.DEVNULL)
    shutil.copy(td + "/" + stem + ".bin", os.path.join(uartdir, np))
    probe = socket.socket(); probe.bind(("127.0.0.1", 0)); port = probe.getsockname()[1]; probe.close()
    uart_f = open(td + "/uart_out.txt", "wb")
    emu_args = [EMU, "--headless", "--fast", "--dbg-port", str(port), "-u", uartdir,
                "boot.bin", "kernel.bin", "font.bin", "run.img"]
    proc = subprocess.Popen(emu_args, cwd=td, stdout=uart_f, stderr=subprocess.DEVNULL)
    sock = None
    for _ in range(50):
        if proc.poll() is not None: break
        try: sock = socket.create_connection(("127.0.0.1", port), 0.2); break
        except OSError: time.sleep(0.1)
    if not sock: print("NO SOCKET"); return 1
    sock.settimeout(120)
    f = sock.makefile("rwb")

    def cmd(o):
        while True:
            f.write(json.dumps(o).encode() + b"\n"); f.flush()
            while True:
                r = json.loads(f.readline())
                if "event" not in r: return r

    def screen():
        return [l.rstrip() for l in cmd({"cmd": "screen"})["result"]["lines"] if l.strip()]

    def cont_wait(slice_max, budget_s=180):
        f.write(json.dumps({"cmd": "cont", "max": slice_max}).encode() + b"\n")
        f.flush()
        deadline = time.time() + budget_s
        while time.time() < deadline:
            line = f.readline()
            if not line: return None
            r = json.loads(line)
            if r.get("event") == "stopped": return r
        return None

    def type(text):
        for ch in text:
            while True:
                r = cmd({"cmd": "key", "code": ch})
                if r.get("result", {}).get("accepted"): break
                cont_wait(100_000, 30)
            cont_wait(100_000, 30)

    booted = False
    answered = False
    for _ in range(120):
        cont_wait(2_000_000, 60)
        scr = screen()
        if any("Ready." in l for l in scr): booted = True; break
        if not answered and any("Press" in l for l in scr):
            type(" "); answered = True
    if not booted: print("NO BOOT"); proc.terminate(); return 1
    before = os.path.getsize(td + "/uart_out.txt")
    type(np + "\n")
    done = False
    lines = []
    for i in range(300):
        ev = cont_wait(2_000_000)
        cur = screen()
        if any("Stack Overflow" in l or "Illegal" in l or "NMI" in l for l in cur):
            lines = cur; break
        echo = next((j for j, l in reversed(list(enumerate(cur))) if l.strip().upper() == np), None)
        if echo is not None and any("Ready." in l and np not in l.upper() for l in cur[echo+1:]):
            lines = cur[echo:]; done = True; break
        lines = cur
        if i > 60: break
    if not done:
        try:
            print("=== FAIL regs:", json.dumps(cmd({"cmd": "regs"})["result"])[:600])
        except Exception as e:
            print("=== regs query failed:", e)
    uart_f.close()
    delta = open(td + "/uart_out.txt", "rb").read()[before:].decode(errors="replace")
    print("=== %s: finished=%s" % (src, done))
    print("=== screen: %r" % (" | ".join(lines),))
    print("=== UART: %r" % (delta,))
    proc.terminate()
    try: proc.wait(timeout=5)
    except subprocess.TimeoutExpired: proc.kill()
    # print the heap window for verdict interpretation
    for ln in open(td + "/" + stem + ".map"):
        if "ml8_heap " in ln or "ml8_heap|" in ln or "| ml8_heap" in ln:
            print("=== map:", ln.strip())
    print("=== scratch:", td)
    return 0 if done else 1


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""dbg_run.py — build one ml8 source and run it on the emulator, capturing
UART stdout + screen. Debug companion to tools/smoke.py.

Env knobs: NO_U=1 (no -u UART host), SLICE=<n> (cont slice), KERNEL_SYMS=1
(copy kernel.sym/lst + -k kernel), BREAK_AT=<addr> (+ BREAK_REPEAT=<n>,
STEPS=<n>: dump regs / single-step at the breakpoint), SP_POLL=<reg>:<below>.

Usage: python3 dbg_run.py <prog.ml8> [--heap N]
"""
import json, os, shutil, socket, subprocess, sys, tempfile, time, lzma

HERE = os.path.dirname(os.path.abspath(__file__))
ML8ROOT = os.path.dirname(HERE)
ROOT = os.path.dirname(ML8ROOT)
EMU = os.environ.get("HC800_EMULATOR", os.path.join(ROOT, "emulator", "_build", "default", "hc800emulator.exe"))
FW = os.path.join(ROOT, "hc800", "firmware")
FONT = os.path.join(ROOT, "hc800", "data", "font.bin")
DISK = os.path.join(ROOT, "sdcc", "support", "regression", "ports", "rc8", "disk-base.img.xz")
# ML8_BIN overrides the compiler binary (F-3 investigation: A/B against a
# pre-fix build); default is the repo's debug build.
ML8 = os.environ.get("ML8_BIN", os.path.join(ML8ROOT, "target", "debug", "ml8"))


def main():
    src = sys.argv[1]
    heap = []
    if "--heap" in sys.argv:
        heap = ["--heap", sys.argv[sys.argv.index("--heap") + 1]]
    td = tempfile.mkdtemp(prefix="ml8-dbg-", dir=os.path.expanduser("~/.local/tmp"))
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
    for args in (["motorrc8", "-o", stem + ".o", stem + ".asm"],
                 ["xlink", "-chc8s", "-fhc800", "-sEntry", "-m", stem + ".map", "-o", stem + ".bin", stem + ".o"]):
        r = subprocess.run(args, capture_output=True, text=True, cwd=td)
        if r.returncode: print("TOOL FAIL:", r.stderr); return 2
    np = stem.upper() + ".NP"
    shutil.copy(td + "/" + stem + ".bin", td + "/" + np)
    subprocess.run(["mcopy", "-s", "-o", "-i", td + "/run.img", td + "/" + np, "::" + np], check=True, cwd=td, stdout=subprocess.DEVNULL)
    # ML8_EXTRA_FILES="hostpath:IMAGENAME,..." — stage data files for File
    # probes (8.3 names on the image root).
    mcopy = shutil.which("mcopy") or "mcopy"
    extra = os.environ.get("ML8_EXTRA_FILES", "")
    for spec in filter(None, extra.split(",")):
        host, iname = spec.split(":")
        subprocess.run([mcopy, "-o", "-i", td + "/run.img", host, "::" + iname],
                       check=True, cwd=td, stdout=subprocess.DEVNULL)
    # With -u the kernel makes the UART file host's rootdir the DEFAULT search
    # path (:uart/) when the host answers IDENTIFY — stage the NP there too so
    # the kernel finds it whichever path is active.
    if not os.environ.get("NO_U"):
        shutil.copy(td + "/" + stem + ".bin", os.path.join(uartdir, np))
    probe = socket.socket(); probe.bind(("127.0.0.1", 0)); port = probe.getsockname()[1]; probe.close()
    uart_f = open(td + "/uart_out.txt", "wb")
    emu_args = [EMU, "--headless", "--fast", "--dbg-port", str(port)]
    if not os.environ.get("NO_U"):
        emu_args += ["-u", uartdir]
    if os.environ.get("KERNEL_SYMS"):
        shutil.copy(f"{ROOT}/hc800/firmware/kernel/kernel.sym", td + "/kernel.sym")
        shutil.copy(f"{ROOT}/hc800/firmware/kernel/kernel.lst", td + "/kernel.lst")
        emu_args += ["-k", "kernel"]
    emu_args += ["boot.bin", "kernel.bin", "font.bin", "run.img"]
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
        """Issue cont and wait for its `stopped` event (protocol: never issue
        the next run command before the stop event)."""
        f.write(json.dumps({"cmd": "cont", "max": slice_max}).encode() + b"\n")
        f.flush()
        deadline = time.time() + budget_s
        while time.time() < deadline:
            line = f.readline()
            if not line:
                return None
            r = json.loads(line)
            if r.get("event") == "stopped":
                return r
        return None

    def type(text):
        for ch in text:
            while True:
                r = cmd({"cmd": "key", "code": ch})
                if r.get("result", {}).get("accepted"): break
                cont_wait(100_000, 30)
            cont_wait(100_000, 30)

    answered = False
    booted = False
    for _ in range(120):
        cont_wait(2_000_000, 60)
        scr = screen()
        if any("Ready." in l for l in scr): booted = True; break
        if not answered and any("Press" in l for l in scr):
            type(" "); answered = True
    if not booted:
        print("NO BOOT"); proc.terminate(); return 1

    before = os.path.getsize(td + "/uart_out.txt")
    break_at = os.environ.get("BREAK_AT", "")
    if break_at:
        print("=== break:", cmd({"cmd": "break", "addr": int(break_at, 0)}))
    # ML8_TYPE_PRE: typed between the program name and the newline (command
    # arguments — the kernel tokenizes the whole line). ML8_TYPE_POST: typed
    # after the newline (keys consumed while the NP runs, e.g. read_char).
    pre = os.environ.get("ML8_TYPE_PRE", "")
    post = os.environ.get("ML8_TYPE_POST", "")
    type(np + ((" " + pre) if pre else "") + "\n" + post)
    done = False
    lines = []
    failed = False
    sp_poll = os.environ.get("SP_POLL", "")  # e.g. "ft:240"
    poll_reg, poll_below = (sp_poll.split(":") + ["0"])[:2] if sp_poll else (None, 0)
    poll_below = int(poll_below) if poll_below else 0
    caught = False
    hits = [0]
    slice_max = int(os.environ.get("SLICE", "2000000"))
    for i in range(300):
        ev = cont_wait(slice_max)
        if break_at and (not caught or os.environ.get("BREAK_REPEAT")):
            st = cmd({"cmd": "status"})["result"]
            w = cmd({"cmd": "where"})["result"]
            if not st.get("running", True) and w.get("pc") == int(break_at, 0):
                if os.environ.get("BREAK_REPEAT"):
                    regs = cmd({"cmd": "regs"})["result"]
                    print("=== HIT %d: reason=%s pc=%s bank=%s sp=%s" % (
                        hits[0], ev.get("reason") if ev else "?", w.get("pc"), w.get("bank"),
                        regs.get("stack_pointers")))
                    hits[0] += 1
                    if hits[0] > int(os.environ.get("BREAK_REPEAT")):
                        break
                    continue
                caught = True
                print("=== BREAK HIT at iter", i, w)
                regs = cmd({"cmd": "regs"})["result"]
                print("=== sp at break:", regs.get("stack_pointers"))
                for j in range(int(os.environ.get("STEPS", "26"))):
                    cmd({"cmd": "step"})
                    w = cmd({"cmd": "where"})["result"]
                    regs = cmd({"cmd": "regs"})["result"]
                    try:
                        dis = cmd({"cmd": "disasm", "addr": w.get("address", 0), "count": 1})["result"]["instructions"]
                        txt = dis[0]["text"] if dis else "?"
                    except Exception:
                        txt = "?"
                    print("=== step %2d: pc=%s bank=%s %-20s sp=%s" % (j, w.get("pc"), w.get("bank"), txt.strip(), regs.get("stack_pointers")))
                break
        if poll_reg and not caught:
            try:
                sp = cmd({"cmd": "regs"})["result"].get("stack_pointers", {})
                v = sp.get(poll_reg)
                if v is not None and v < poll_below:
                    caught = True
                    print("=== SP %s crossed below %d at iter %d: %r" % (poll_reg, poll_below, i, sp))
                    print("=== WHERE:", cmd({"cmd": "where"})["result"])
            except Exception:
                pass
        cur = screen()
        if any("Stack Overflow" in l or "Illegal" in l or "NMI" in l for l in cur):
            failed = True
            lines = cur
            break
        echo = next((j for j, l in reversed(list(enumerate(cur))) if l.strip().upper() == np), None)
        if echo is not None and any("Ready." in l and np not in l.upper() for l in cur[echo+1:]):
            lines = cur[echo:]; done = True; break
        lines = cur
        if i > 60: break
    if failed:
        try:
            regs = cmd({"cmd": "regs"})["result"]
            print("=== FAIL-SCREEN regs:", json.dumps(regs)[:900])
            print("=== WHERE:", cmd({"cmd": "where"})["result"])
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
    print("=== scratch:", td)
    return 0 if done else 1


if __name__ == "__main__":
    sys.exit(main())
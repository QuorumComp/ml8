#!/usr/bin/env python3
"""acceptance.py — the brief §6 acceptance battery (IMPLEMENTATION-PLAN M6
tasks 3–4), driving the shared harness (tools/harness.py).

One emulator instance, one FAT volume, the REAL kernel booted headless
(--headless --fast --dbg-port, `-u <scratch>` UART file-host capture). Every
program is built with the PRODUCT CLI (`ml8 build`), staged onto the volume
under an 8.3 name (NP stems ≤ 7 chars), typed at the `Ready.` prompt and
verified by:

  * a FRESH `Ready.` below the echoed command (SYS KExit worked), and
  * the EXACT expected console output lines (full-line matches between the
    echo and the fresh prompt), and
  * for the traps, the EXACT UART bytes captured from the emulator's stdout
    under `-u` (the screen is not the UART channel).

Exit 0 iff every expectation matched. The emulator process is always
terminated; no stale instance may survive (counted via `ps -eo comm`).

Coverage (brief §6 → run id; the full map lives in tests/README.md):
  1  pure functional sort/fold/print      → pure_sort
  2  systems: cmdline path → read/dir     → sys_file + sys_dir (two programs:
     the 16 KiB CODE window under -c hc8s cannot hold both wrapper families
     in one image — see tests/README.md)
  3  inference-error negatives            → compile-time (cargo test:
     tests/typecheck.rs NEG_EXPECTED + tests/build.rs CLI sweep)
  5  O(1) tail loop / RC reuse / 1000-el  → tail_loop (+ golden asm check in
     tests/emit.rs), heap_reuse (--heap 2048, F-2 splice witness + the
     phase-2b free-list LENGTH walk + churn), list1000 (the runtime half of
     the SpineLoop/equality/release depth witness)
  6  traps + kernel exit                  → trap_div / trap_sys / trap_oom
  7  assembles/links/runs + dirty-RAM     → every build here (ml8 build =
     motorrc8 + xlink), dirty_pat → post_dirty (the hardened scribble
     predecessor and its exact-output successor)

Plus the M4/M5.2 carry-forward runtime witnesses (plan M6 task 6):
  closure_rt  (a) first-class closure record alloc / call-through-record /
               universal-family drain release (K7) — structural half:
               tests/emit.rs::m6b_closure_rt_record_alloc_indirect_call_k7
  xwrap       (b) the extern wrapper at runtime: hand-written ASMotor stub
               linked via the `ml8 build` extras surface; HL-stack param
               spill + swap-pop consumption (N5) + wide-word order (N6) +
               the STOW result-ladder protocol; M6.1 (MAJOR-1): the deferred
               DE-pair load (`mix`) and the D/E-lane H/L park/restore
               (`lanes`) ride the same run
  cycle       (c) single-run alloc/free cycling under --heap 1024 (mixed
               sizes, decreasing allocation order — the measured fixed
               point; completion IS the reuse evidence)
  fresharg    (e) the fresh-argument idiom (M5.2 INFO I2) under --heap 512:
               same-size churn proves the temp outlives the body's uses
  (d) rides list1000 (above) — the acceptance map states the coverage.

Env overrides: HC800_EMULATOR, HC800_FW, HC800_FONT, HC800_DISK, ML8_BIN,
ML8_MOTOR, ML8_XLINK. Prereqs: built emulator, boot/kernel/font, disk
template, mcopy, motorrc8, xlink, the ml8 binary.

Usage: python3 ml8/tools/acceptance.py
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import harness as H  # noqa: E402

ACCEPT = os.path.join(H.ML8ROOT, "tests", "accept")
SMOKE = os.path.join(H.HERE, "smoke")

# (id, source, NP, heap, typed command-line args, expected console lines,
#  expected exact UART bytes or None (= must be empty)[, extra build files])
# Expected lines are matched as FULL stripped lines between the echo and the
# fresh prompt, in order. "{DIRCOUNT}" substitutes the staged volume root's
# file count (computed via mls after staging — never hardcoded). The optional
# 8th element lists extra files for `ml8 build` (hand-written .asm/.obj —
# the extern-witness stub).
RUNS = [
    ("pure_sort", "pure_sort.ml8", "SYSPORT.NP", None, "",
     ["sorted:-8 -3 0 5 7 7 12 sum=20 len=7 pos=4 ns=3"], None),
    ("sys_file", "sys_file.ml8", "SYSFILE.NP", None, "123.456",
     ["PATH=123.456 LEN=300 RAWOK WALK=300"], None),
    ("sys_dir", "sys_dir.ml8", "SYSDIR.NP", None, "./",
     ["DIR=./ N={DIRCOUNT} DATA=Y"], None),
    ("tail_loop", "tail_accept.ml8", "TAILACC.NP", None, "",
     ["TAIL=20000"], None),
    ("heap_reuse", "heap_reuse.ml8", "HEAPREU.NP", 2048, "",
     ["REUSE-OK"], None),
    ("list1000", "list1000.ml8", "LIST1K.NP", None, "",
     ["LEN=1000 SUM=500500 EQ=Y"], None),
    # M4/M5.2 carry-forward runtime witnesses (plan M6 task 6 — see the
    # module docstring; structural halves in tests/emit.rs).
    ("closure_rt", "closure_rt.ml8", "CLOSRT.NP", None, "",
     ["CLO=12 43 15", "CLO-OK"], None),
    ("xwrap", "xwrap.ml8", "XWRAP.NP", None, "",
     ["XW=5031 CB=16778240 MIX=10000 LN=2088"], None,
     [os.path.join(ACCEPT, "xwrap_stub.asm")]),
    ("cycle", "cycle.ml8", "CYCLE.NP", 1024, "",
     ["CYCLE-OK"], None),
    ("fresharg", "fresharg.ml8", "FRSARG.NP", 512, "",
     ["FRESH-OK"], None),
    # Dirty-RAM pair (brief §3.5/§6 item 7): the hardened scribble
    # predecessor, then the successor that must still print its exact output
    # (startup explicitly initialises every control word over 0xA5 residue).
    ("dirty_pat", "dirty_pat.ml8", "DIRTYP.NP", None, "",
     ["DIRTY"], None),
    ("post_dirty", os.path.join(SMOKE, "compute.ml8"), "POSTD.NP", None, "",
     ["OK"], "OK"),
    # Traps: exact UART messages + fresh Ready. (the sources are the smoke
    # battery's verified probes — single source of truth).
    ("trap_div", os.path.join(SMOKE, "trap_div.ml8"), "TRAPD.NP", None, "",
     [], "ml8: division by zero\n"),
    ("trap_sys", os.path.join(SMOKE, "trap_sys.ml8"), "TRAPS.NP", None, "",
     [], "ml8: invalid syscall\n"),
    ("trap_oom", os.path.join(SMOKE, "trap_oom.ml8"), "TRAPO.NP", 512, "",
     [], "ml8: out of memory\n"),
]

# The staged data file: 300 bytes, byte i = (i*7+3) mod 256 (first 3, last
# (299*7+3) mod 256 = 48). The name is LETTER-FREE on purpose: typed letters
# arrive LOWERCASED through the kernel key mapping ("123.BIN" comes through
# as "123.bin" — the kernel's FAT lookup is case-insensitive so the open
# still succeeds, but the echoed/printed token would not round-trip); digits
# and dots pass through unchanged.
DATA_NAME = "123.456"
DATA_LEN = 300


def data_bytes():
    return bytes((i * 7 + 3) % 256 for i in range(DATA_LEN))


def resolve_src(src):
    """Bare names live in tests/accept/; anything already a path is kept."""
    if os.path.isabs(src) or os.path.exists(src):
        return src
    return os.path.join(ACCEPT, os.path.basename(src))


def run_extras(entry):
    """The optional 8th RUNS element: extra files for `ml8 build`
    (hand-written .asm/.obj — the extern-witness stub)."""
    return list(entry[7]) if len(entry) > 7 else []


def check_sources():
    missing = []
    for entry in RUNS:
        for p in [resolve_src(entry[1]), *run_extras(entry)]:
            if not os.path.exists(p):
                missing.append(p)
    return missing


def run():
    td = H.make_scratch("ml8-accept-")
    img = H.prepare_volume(td)
    bdir = os.path.join(td, "build")
    os.makedirs(bdir, exist_ok=True)

    # Build every program through the product CLI (this IS the §6 item 7
    # assemble+link evidence: ml8 build → motorrc8 → xlink -chc8s -fhc800;
    # the extern witness's hand-written stub rides the extras surface).
    built = {}
    for entry in RUNS:
        _id, src, np, heap = entry[0], entry[1], entry[2], entry[3]
        extras = run_extras(entry)
        if np in built:
            continue
        image = os.path.join(bdir, np.replace(".NP", "") + ".np")
        try:
            H.build_with_cli(resolve_src(src), image, heap=heap, extras=extras)
        except RuntimeError as e:
            print("--- BUILD FAIL [%s]: %s" % (_id, e))
            return 2
        built[np] = image
        print("--- built %-14s -> %-10s (%d bytes%s%s)"
              % (src, np, os.path.getsize(image),
                 ", heap %d" % heap if heap else "",
                 ", +%d extra" % len(extras) if extras else ""))

    # Stage the NPs and the data file onto the volume.
    for np, image in built.items():
        H.stage_file(img, image, np)
    data = os.path.join(td, DATA_NAME)
    with open(data, "wb") as f:
        f.write(data_bytes())
    H.stage_file(img, data, DATA_NAME)

    # The Dir expectation is computed from the staged volume (via the mdir
    # summary), never hardcoded.
    dircount = H.count_root(img)
    print("--- staged volume root holds %d files (Dir.list expectation)" % dircount)

    try:
        proc, d, uart_f, uart_out = H.launch(td, os.path.join(td, "uart"))
    except RuntimeError as e:
        print("--- FAIL: %s" % e)
        return 1

    failures = []
    try:
        if not H.wait_boot(d):
            print("--- FAIL: kernel never reached Ready.")
            H.boot_failure_dump(proc)
            return 1
        print("--- kernel booted to Ready.")

        for entry in RUNS:
            _id, np, args = entry[0], entry[2], entry[4]
            want_lines, want_uart = entry[5], entry[6]
            lines_want = [ln.replace("{DIRCOUNT}", str(dircount)) for ln in want_lines]
            before = os.path.getsize(uart_out)
            rr = H.run_program(d, np, args, uart_f, uart_out, before)
            ok = True
            notes = []
            if not rr.finished:
                ok = False
                notes.append("no fresh Ready. observed (abnormal end)")
            # Exact console lines: full stripped lines after the echo, in order.
            body = [ln.strip() for ln in rr.lines[1:]]
            pos = 0
            for want in lines_want:
                while pos < len(body) and body[pos] != want:
                    pos += 1
                if pos >= len(body):
                    ok = False
                    notes.append("screen missing line %r (body: %r)" % (want, body))
                else:
                    pos += 1
            # Exact UART bytes.
            if want_uart is not None:
                if rr.delta != want_uart:
                    ok = False
                    notes.append("UART %r != expected %r" % (rr.delta, want_uart))
            elif rr.delta != "":
                ok = False
                notes.append("unexpected UART output %r" % (rr.delta,))
            print("--- [%s] %s%s: %s" % (_id, np, (" " + args) if args else "",
                                         "PASS" if ok else "FAIL"))
            print("    screen: %r" % (" | ".join(rr.lines),))
            print("    UART:   %r" % (rr.delta,))
            for n in notes:
                print("    !! %s" % n)
                failures.append("%s: %s" % (_id, n))
    except RuntimeError as e:
        # M6 review (optional item): a lost debug connection (or any other
        # harness-level failure) reports one clean line, not a traceback.
        print("--- FAIL: %s" % e)
        failures.append(str(e))
    finally:
        H.terminate(proc)
        uart_f.close()
        d.f.close()
        d.sock.close()

    stale = H.stale_emulator_count()
    print("--- emulator processes still running: %d" % stale)
    if stale:
        # M6 review (optional item): the assertion — a survivor fails the
        # battery even when every run passed.
        failures.append("%d stale emulator process(es) survived the battery "
                        "(repo hygiene: must be 0)" % stale)
    print("--- scratch kept at: %s" % td)

    if failures:
        print("--- ACCEPTANCE FAILURES:")
        for f in failures:
            print("    " + f)
        return 1
    print("--- ACCEPTANCE PASS: all %d runs met their exact expectations." % len(RUNS))
    return 0


def main():
    missing = H.check_prereqs() + check_sources()
    if missing:
        print("--- missing prerequisite(s): " + ", ".join(missing))
        return 2
    return run()


if __name__ == "__main__":
    sys.exit(main())

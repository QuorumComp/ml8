//! M4 acceptance tests (IMPLEMENTATION-PLAN M4 task 12): the backend/runtime
//! emitter (`src/emit/`) — monomorphic Core to self-contained ASMotor source.
//!
//! Coverage:
//! - the public API (`emit_program` / `compile_source` / `DEFAULT_HEAP_SIZE`)
//!   and the `--emit-asm` CLI surface (stdout, `-o`, two-positional form,
//!   `--heap`, positioned diagnostics);
//! - toolchain smoke: every fixture assembles (`motorrc8`) and links
//!   (`xlink -chc8s -fhc800 -sEntry`), with `Entry` at $0000 and the
//!   static data at/above $4000 (the map file is the authority);
//! - golden shapes: list-i8 block layout (static nil rc=0; cons tag/head/
//!   tail packing), the shared string instance, the O(1) tail-loop frame
//!   padding, the allocator structure (split boundary, first-fit chain, bump
//!   fallback, OOM checks), the trap order and the exact messages, the extern
//!   wrapper's pinned dual-ABI sequence (HL-stack params + preserved link),
//!   operator lowering witnesses (divisor pre-check, short-circuit skip),
//!   the dirty-RAM control-word init sequence, the syscall dispatch table;
//! - the DE frame budget: near-limit programs compile, over-limit programs
//!   produce the `frame too large` diagnostic (never a wrapped index, never
//!   a stack overflow);
//! - determinism, reachability skipping, deep-shape robustness.
//!
//! The runtime is *emitted* code, so the allocator/free-list "unit" tests pin
//! the algorithm structurally in the emitted source; executing it on the
//! emulator/ucsim harness is M6's job.

use std::path::{Path, PathBuf};
use std::process::Command;

use ml8::emit::{compile_source, emit_program, DEFAULT_HEAP_SIZE};

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

const FIXTURES: &[&str] = &[
    "adt.ml8",
    "arith.ml8",
    "closure.ml8",
    "extern_wide.ml8",
    "globals.ml8",
    "heap_loop.ml8",
    "let_release.ml8",
    "list_cells.ml8",
    "list_len.ml8",
    "raw_ops.ml8",
    "shared_str.ml8",
    "shortcircuit.ml8",
    "strings.ml8",
    "strings_cmp.ml8",
    "tail_loop.ml8",
    "trap_div.ml8",
    "tuple.ml8",
    "unreachable.ml8",
];

fn fixture_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("fixtures")
        .join("m4")
}

fn fixture_src(name: &str) -> String {
    std::fs::read_to_string(fixture_dir().join(name))
        .unwrap_or_else(|e| panic!("fixture {name}: {e}"))
}

fn emit_ok(src: &str) -> String {
    compile_source(src, DEFAULT_HEAP_SIZE)
        .unwrap_or_else(|e| panic!("emit failed: {}", e.msg))
}

fn emit_err_msg(src: &str) -> String {
    match compile_source(src, DEFAULT_HEAP_SIZE) {
        Ok(_) => panic!("expected an emit/type error"),
        Err(e) => e.msg,
    }
}

fn emit_fixture(name: &str) -> String {
    emit_ok(&fixture_src(name))
}

/// A per-test scratch directory under `target/emit_tests/`.
fn workdir(tag: &str) -> PathBuf {
    let d = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("target")
        .join("emit_tests")
        .join(tag);
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).expect("create workdir");
    d
}

fn require_tool(mut cmd: Command, name: &str) {
    // A cheap probe: if the binary is missing the io error names it.
    match cmd.output() {
        Ok(_) => {}
        Err(e) => panic!("{name} required for the M4 toolchain smoke tests: {e}"),
    }
}

fn write_asm(tag: &str, asm: &str) -> PathBuf {
    let wd = workdir(tag);
    let p = wd.join(format!("{tag}.asm"));
    std::fs::write(&p, asm).expect("write asm");
    p
}

/// Assemble inside the file's own directory. NOTE: the tools are invoked with
/// `current_dir` + relative names — xlink v1.3.4 mishandles absolute-path
/// positional arguments (it prints its usage and exits 0 without linking).
fn assemble(asm: &Path) -> PathBuf {
    let wd = asm.parent().expect("asm path has a parent").to_path_buf();
    let name = asm.file_name().expect("asm file name").to_string_lossy().into_owned();
    let obj = asm.with_extension("o");
    let obj_name = {
        let mut o = name.clone();
        if let Some(dot) = o.rfind('.') {
            o.truncate(dot);
        }
        o.push_str(".o");
        o
    };
    require_tool(Command::new("motorrc8"), "motorrc8");
    let out = Command::new("motorrc8")
        .current_dir(&wd)
        .arg("-o")
        .arg(&obj_name)
        .arg(&name)
        .output()
        .expect("run motorrc8");
    assert!(
        out.status.success(),
        "motorrc8 failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    // Guard against the usage-and-exit-0 quirk on the xlink side: the object
    // must exist and be non-empty.
    let meta = std::fs::metadata(&obj).unwrap_or_else(|e| panic!("no object produced: {e}"));
    assert!(meta.len() > 0, "empty object {obj:?}");
    obj
}

fn link(tag: &str, objs: &[PathBuf]) -> PathBuf {
    let wd = wd_path(tag);
    let bin = wd.join(format!("{tag}.bin"));
    let map = wd.join(format!("{tag}.map"));
    require_tool(Command::new("xlink"), "xlink");
    let mut cmd = Command::new("xlink");
    cmd.current_dir(&wd)
        .arg("-chc8s")
        .arg("-fhc800")
        .arg("-sEntry")
        .arg("-m")
        .arg(format!("{tag}.map"))
        .arg("-o")
        .arg(format!("{tag}.bin"));
    for o in objs {
        cmd.arg(
            o.file_name()
                .expect("object inside the workdir")
                .to_string_lossy()
                .as_ref(),
        );
    }
    let out = cmd.output().expect("run xlink");
    assert!(
        out.status.success(),
        "xlink failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    // The usage-and-exit-0 quirk guard: both artifacts must exist.
    assert!(bin.exists(), "xlink produced no binary");
    assert!(map.exists(), "xlink produced no map");
    bin
}

/// Non-destructive view of a test's directory.
fn wd_path(tag: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("target")
        .join("emit_tests")
        .join(tag)
}

/// Read the linker map and return (symbol → address) for every row.
fn map_symbols(tag: &str) -> Vec<(String, u32)> {
    let map = wd_path(tag).join(format!("{tag}.map"));
    let text = std::fs::read_to_string(&map).expect("read map");
    let mut out = vec![];
    for line in text.lines() {
        // `$0000 | Entry           |`
        let mut parts = line.split('|');
        let Some(addr) = parts.next().map(|s| s.trim()) else { continue };
        let Some(name) = parts.next().map(|s| s.trim()) else { continue };
        if !addr.starts_with('$') || name.is_empty() {
            continue;
        }
        out.push((name.to_string(), u32::from_str_radix(&addr[1..], 16).expect("map addr")));
    }
    out
}

/// The index of a data-section label line (`name:` or bare `name`).
fn label_idx(asm: &str, label: &str) -> usize {
    if let Some(i) = asm.find(&format!("{label}:")) {
        // A comment mentioning the name would match first — require the line
        // to start with the label.
        let line_start = asm[..i].rfind('\n').map(|n| n + 1).unwrap_or(0);
        if asm[line_start..i].trim().is_empty() || asm[line_start..i] == format!("\t{label}") {
            return i;
        }
    }
    for (n, line) in asm.lines().enumerate() {
        let t = line.trim_end_matches(':');
        if t == label {
            // Byte offset of this line.
            let mut off = 0;
            for (k, l) in asm.lines().enumerate() {
                if k == n {
                    return off;
                }
                off += l.len() + 1;
            }
        }
    }
    panic!("{label} not found");
}

/// Decode the `DB $xx,$yy,…` bytes of a data block (leading `DW` header
/// words and comments are skipped; the scan stops at the first other line).
fn decode_db(asm: &str, label: &str) -> Vec<u8> {
    let i = label_idx(asm, label);
    let mut bytes = vec![];
    for line in asm[i..].lines().skip(1) {
        let t = line.trim();
        if t.is_empty() || t.starts_with(';') || t.starts_with("DW") {
            continue;
        }
        if !t.starts_with("DB") {
            break;
        }
        for part in t[2..].split(',') {
            let p = part.trim();
            if p.is_empty() {
                continue;
            }
            bytes.push(u8::from_str_radix(p.trim_start_matches('$'), 16).expect("DB byte"));
        }
    }
    bytes
}

fn decode_dw(asm: &str, label: &str) -> Vec<u16> {
    let i = label_idx(asm, label);
    let mut words = vec![];
    for line in asm[i..].lines().skip(1) {
        let t = line.trim();
        if !t.starts_with("DW") {
            break;
        }
        for part in t[2..].split(',') {
            let p = part.trim();
            if p.is_empty() {
                continue;
            }
            words.push(u32::from_str_radix(p.trim_start_matches('$'), 16).expect("DW word") as u16);
        }
    }
    words
}

/// The index of `needle` after `from` (panics with context when absent).
fn idx_after(hay: &str, needle: &str, from: usize, what: &str) -> usize {
    hay[from..]
        .find(needle)
        .map(|i| from + i)
        .unwrap_or_else(|| panic!("{what} (`{needle}`) not found"))
}

fn ml8_bin() -> &'static str {
    env!("CARGO_BIN_EXE_ml8")
}

/// A program body of `n` nested `let` binders (budget stress shapes).
fn let_chain(n: usize) -> String {
    let mut s = String::from("let main = fun () ->\n");
    for i in 0..n {
        s.push_str(&format!("    let v{i} = {} in\n", i % 2));
    }
    s.push_str("    ()\n");
    s
}

fn list_literal(n: usize) -> String {
    let items: Vec<String> = (0..n).map(|i| (i % 127).to_string()).collect();
    format!(
        "let rec len l = match l with | [] -> 0 | _ :: t -> 1 + len t\n\
         let main = fun () -> let n = len [{}] in ()\n",
        items.join("; ")
    )
}

// ---------------------------------------------------------------------------
// API surface
// ---------------------------------------------------------------------------

#[test]
fn api_defaults_and_direct_call() {
    assert_eq!(DEFAULT_HEAP_SIZE, 32768);
    // The direct API path: parse → typecheck → Core → emit_program.
    let src = fixture_src("globals.ml8");
    let decls = ml8::parse_program(&src).expect("parse");
    let typed = ml8::infer::typecheck_program(&decls).expect("typecheck");
    let core = ml8::compile_to_core(&typed).expect("core");
    let asm = emit_program(&core, 8192).expect("emit");
    assert!(asm.contains("ML8_HEAP_SIZE\tEQU\t8192"), "heap EQU missing");
    assert!(asm.contains("SECTION\t\"Code\",CODE"));
    assert!(asm.contains("Entry::"));
}

#[test]
fn heap_size_flag_effect() {
    let src = "let main = fun () -> ()\n";
    let a = emit_ok(src);
    assert!(a.contains("ML8_HEAP_SIZE\tEQU\t32768"));
    // The limit arithmetic carries the configured size (add ft,#$1000 for 4096).
    let decls = ml8::parse_program(&src).unwrap();
    let typed = ml8::infer::typecheck_program(&decls).unwrap();
    let core = ml8::compile_to_core(&typed).unwrap();
    let b = emit_program(&core, 4096).unwrap();
    assert!(b.contains("ML8_HEAP_SIZE\tEQU\t4096"));
    assert!(b.contains("\tadd\tft,$1000"), "limit add missing: {b}");
}

#[test]
fn heap_over_the_16bit_window_is_a_diagnostic() {
    let src = fixture_src("globals.ml8");
    let decls = ml8::parse_program(&src).unwrap();
    let typed = ml8::infer::typecheck_program(&decls).unwrap();
    let core = ml8::compile_to_core(&typed).unwrap();
    let err = emit_program(&core, 65536).expect_err("65536 must be rejected");
    assert!(err.msg.contains("16-bit"), "{}", err.msg);
    // The boundary itself is legal.
    assert!(emit_program(&core, 65535).is_ok());
}

#[test]
fn determinism_every_fixture_twice() {
    for &name in FIXTURES {
        let a = emit_fixture(name);
        let b = emit_fixture(name);
        assert_eq!(a, b, "{name}: emission is not deterministic");
    }
    // M6 review (optional item): the shipped acceptance sources
    // (tests/accept/*.ml8 — what the batteries build through `ml8 build`)
    // must emit deterministically too.
    let accept = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("accept");
    let mut sources: Vec<PathBuf> = std::fs::read_dir(&accept)
        .unwrap_or_else(|e| panic!("missing {}: {e}", accept.display()))
        .map(|r| r.unwrap().path())
        .filter(|p| p.extension().map(|e| e == "ml8").unwrap_or(false))
        .collect();
    sources.sort();
    assert!(
        sources.len() >= 11,
        "expected the full acceptance source set, got {}",
        sources.len()
    );
    for p in &sources {
        let src = std::fs::read_to_string(p)
            .unwrap_or_else(|e| panic!("accept source {}: {e}", p.display()));
        let a = emit_ok(&src);
        let b = emit_ok(&src);
        assert_eq!(a, b, "{}: acceptance emission is not deterministic", p.display());
    }
}

// ---------------------------------------------------------------------------
// CLI surface
// ---------------------------------------------------------------------------

#[test]
fn cli_emit_asm_stdout_form() {
    let path = fixture_dir().join("globals.ml8");
    let out = Command::new(ml8_bin())
        .args(["--emit-asm"])
        .arg(&path)
        .output()
        .expect("run ml8");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(text.contains("SECTION\t\"Code\",CODE"));
    assert!(text.contains("Entry::"));
    assert!(text.contains("ml8_start"));
}

#[test]
fn cli_emit_asm_output_file_and_two_positional_forms_agree() {
    let src = fixture_dir().join("tail_loop.ml8");
    let wd = workdir("cli_forms");
    let via_o = wd.join("via_o.asm");
    let via_pos = wd.join("via_pos.asm");
    let s1 = Command::new(ml8_bin())
        .args(["--emit-asm"])
        .arg(&src)
        .arg("-o")
        .arg(&via_o)
        .output()
        .expect("run ml8 (-o)");
    assert!(s1.status.success(), "{}", String::from_utf8_lossy(&s1.stderr));
    let s2 = Command::new(ml8_bin())
        .args(["--emit-asm"])
        .arg(&via_pos)
        .arg(&src)
        .output()
        .expect("run ml8 (two positional)");
    assert!(s2.status.success(), "{}", String::from_utf8_lossy(&s2.stderr));
    let a = std::fs::read(&via_o).expect("read via_o");
    let b = std::fs::read(&via_pos).expect("read via_pos");
    assert_eq!(a, b, "the two output forms disagree");
}

#[test]
fn cli_emit_heap_flag_and_rejection() {
    let src = fixture_dir().join("globals.ml8");
    let wd = workdir("cli_heap");
    let out_file = wd.join("h.asm");
    let ok = Command::new(ml8_bin())
        .args(["--emit-asm"])
        .arg(&src)
        .args(["--heap", "4096"])
        .arg("-o")
        .arg(&out_file)
        .output()
        .expect("run ml8");
    assert!(ok.status.success());
    let text = std::fs::read_to_string(&out_file).unwrap();
    assert!(text.contains("ML8_HEAP_SIZE\tEQU\t4096"));

    let bad = Command::new(ml8_bin())
        .args(["--emit-asm"])
        .arg(&src)
        .args(["--heap", "65536"])
        .arg("-o")
        .arg(wd.join("bad.asm"))
        .output()
        .expect("run ml8");
    assert_eq!(bad.status.code(), Some(1));
    let err = String::from_utf8_lossy(&bad.stderr);
    assert!(err.contains("16-bit"), "{err}");
}

#[test]
fn cli_emit_type_error_exits_1_with_position() {
    // A program whose `main` does not return unit: the pipeline reports it
    // as a positioned diagnostic, exit 1.
    let wd = workdir("cli_bad");
    let bad_src = wd.join("bad.ml8");
    std::fs::write(&bad_src, "let main = fun () -> 42\n").unwrap();
    let out = Command::new(ml8_bin())
        .args(["--emit-asm"])
        .arg(&bad_src)
        .output()
        .expect("run ml8");
    assert_eq!(out.status.code(), Some(1));
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains("bad.ml8:1:"), "{err}");
}

// ---------------------------------------------------------------------------
// Toolchain smoke: assemble + link every fixture
// ---------------------------------------------------------------------------

#[test]
fn toolchain_smoke_all_fixtures() {
    for &name in FIXTURES {
        if name == "extern_wide.ml8" {
            continue; // needs the stub object — its own test below
        }
        let tag = name.trim_end_matches(".ml8");
        let asm_path = write_asm(tag, &emit_fixture(name));
        let obj = assemble(&asm_path);
        link(tag, &[obj]);
        let syms = map_symbols(tag);
        // Entry must be the first location of the image ($0000).
        let entry = syms
            .iter()
            .find(|(n, _)| n == "Entry")
            .unwrap_or_else(|| panic!("{name}: no Entry in the map"));
        assert_eq!(entry.1, 0x0000, "{name}: Entry not at $0000");
        // Static data lives at/above $4000 (the shared RAM pool).
        for (sym, addr) in &syms {
            if sym.starts_with("ml8_str_") || sym.starts_with("ml8_msg_") || sym.starts_with("ml8_static_")
            {
                assert!(
                    *addr >= 0x4000,
                    "{name}: data symbol {sym} at ${addr:04X} < $4000"
                );
            }
        }
    }
}

#[test]
fn toolchain_extern_links_with_a_separate_stub_object() {
    // The wrapper IMPORTs `combine`; an extra object defining it links in.
    let asm_path = write_asm("extern_wide", &emit_fixture("extern_wide.ml8"));
    let obj = assemble(&asm_path);
    let stub_src = std::fs::read_to_string(fixture_dir().join("extern_stub.asm")).unwrap();
    let stub_asm = wd_path("extern_wide").join("stub.asm");
    std::fs::write(&stub_asm, stub_src).unwrap();
    let stub_obj = assemble(&stub_asm);
    let _bin = link("extern_wide", &[obj, stub_obj]);
    let syms = map_symbols("extern_wide");
    assert!(syms.iter().any(|(n, _)| n == "combine"), "combine missing");
    assert!(
        syms.iter().any(|(n, _)| n == "ml8_extern_combine"),
        "wrapper missing"
    );
}

// ---------------------------------------------------------------------------
// Regression: the non-exit heap-let release shape (M4 escalation)
// ---------------------------------------------------------------------------

#[test]
fn let_release_repro_cli_emit_assembles_and_links() {
    // M4 escalation regression (src/rc.rs Let non-exit release path): mono
    // lifts `classify 3` into an evaluation-order temp inside the `=`
    // operand, so the heap binder dies at a NON-exit position. The pass used
    // to replace the whole `Let{binder, value}` with the temp/release wrap —
    // dropping the binding and its value (zero App nodes; the emitter refused
    // the dangling Var with an internal diagnostic). The repro must lower
    // through mono→closure→rc→emit and then assemble (motorrc8) and link
    // (xlink). The fixture also rides the smoke/determinism sweeps.
    let wd = workdir("let_release_repro");
    let asm_path = wd.join("let_release.asm");
    let out = Command::new(ml8_bin())
        .args(["--emit-asm"])
        .arg(fixture_dir().join("let_release.ml8"))
        .arg("-o")
        .arg(&asm_path)
        .output()
        .expect("run ml8 --emit-asm");
    assert!(
        out.status.success(),
        "the repro must emit (no dangling-Var diagnostic): {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let asm = std::fs::read_to_string(&asm_path).expect("read emitted asm");
    // No missing App: the call is emitted…
    assert!(asm.contains("jal\tml8_fn_classify"), "the classify call vanished");
    // …and the binder's release follows it (the owned value is produced
    // before the release runs).
    let main_i = idx_after(&asm, "ml8_fn_main:", 0, "main");
    let call_i = idx_after(&asm, "jal\tml8_fn_classify", main_i, "classify call");
    let rel_i = idx_after(&asm, "jal\tml8_release_seq", main_i, "release");
    assert!(call_i < rel_i, "the release must follow the call that produces the owned value");
    // emit → assemble → link.
    let obj = assemble(&asm_path);
    let bin = link("let_release_repro", &[obj]);
    assert!(bin.exists(), "xlink produced no binary");
    let syms = map_symbols("let_release_repro");
    let entry = syms.iter().find(|(n, _)| n == "Entry").expect("Entry in the map");
    assert_eq!(entry.1, 0x0000, "Entry not at $0000");
}

// ---------------------------------------------------------------------------
// Golden shapes
// ---------------------------------------------------------------------------

#[test]
fn golden_list_i8_block_layout() {
    let asm = emit_fixture("list_cells.ml8");
    // The static nil singleton: rc=0 (immortal), size=1 (tag only), tag=0.
    let nil_dw = decode_dw(&asm, "ml8_static_nil_list_i8");
    assert_eq!(nil_dw, vec![0x0000, 0x0001], "nil header words");
    let nil_db = decode_db(&asm, "ml8_static_nil_list_i8");
    assert_eq!(nil_db, vec![0x00], "nil tag byte");
    // The cons construction: alloc → p in a slot → rc=1, size=4 (payload
    // tag+head+tail), tag=1 at +4, head byte at +5, tail word at +6.
    assert!(asm.contains("\tjal\tml8_alloc"), "no allocation");
    let header = [
        "\tld\tt,$01",
        "\tld\t(de+),t",
        "\tld\tt,$00",
        "\tld\t(de+),t",
    ];
    for h in header {
        assert!(asm.contains(h), "rc=1 header store missing: {h}");
    }
    // size word = 4 written as two bytes, then the tag byte at +4.
    let i = idx_after(&asm, "ld\t(de+),t", 0, "header");
    let after = &asm[i..];
    assert!(after.contains("ld\tt,$0004"), "size=4 store missing");
    assert!(after.contains("add\tft,$0005"), "head position (+5) missing");
    assert!(after.contains("add\tft,$0006"), "tail position (+6) missing");
    // The tail link: the static nil label loaded and stored as a word.
    assert!(
        after.contains("ld\tft,ml8_static_nil_list_i8"),
        "nil tail load missing"
    );
}

#[test]
fn golden_shared_string_instance() {
    let asm = emit_fixture("shared_str.ml8");
    // Both "abc" occurrences share ONE static block: exactly one definition.
    let defs: Vec<_> = asm
        .lines()
        .filter(|l| l.starts_with("ml8_str_") && !l.contains('\t'))
        .collect();
    assert_eq!(defs.len(), 1, "expected one shared string static: {defs:?}");
    // Layout: rc=0, size=5 (len+bytes), length=3, bytes "abc".
    let label = defs[0].trim_end_matches(':');
    let words = decode_dw(&asm, label);
    assert_eq!(words, vec![0x0000, 0x0005, 0x0003], "string header");
    assert_eq!(decode_db(&asm, label), b"abc");
    // Both occurrences reference the same label (one definition + two uses).
    let refs = asm.matches(label).count();
    assert!(refs >= 3, "expected one definition + two references to {label}, found {refs}");
}

#[test]
fn golden_tail_loop_frame_padding() {
    let asm = emit_fixture("tail_loop.ml8");
    // ml8_fn_loop ends each iteration with the O(1) tail sequence: the args
    // STOWed into the param cells in place, the saved HL popped, the DE SP
    // advanced by exactly the local-cell count, then a direct jump. No
    // dynamic copying, no jal to itself.
    let f = idx_after(&asm, "ml8_fn_loop:", 0, "loop fn");
    let g = idx_after(&asm, "\nml8_", f + 1, "next fn");
    let body = &asm[f..g];
    let stow_i = idx_after(body, "stow\tde,6", 0, "param STOW");
    assert!(body.contains("pop\thl"), "saved link not popped");
    let lcr_i = idx_after(body, "lcr\tt,(c)", stow_i, "SP read");
    assert!(body.contains("add\tt,5"), "SP += L missing");
    let jump_i = idx_after(body, "j\tml8_fn_loop", lcr_i, "direct tail jump");
    assert!(!body[..jump_i].contains("jal\tml8_fn_loop"), "tail loop must not jal itself");
    assert!(body.contains("push\thl"), "prologue saves HL for the tail");
    // The other call (go → loop) is also a tail; main's call is not.
    assert!(body.contains("\tstow\tde,7"), "second param cell STOW missing");
}

#[test]
fn golden_accept_tail_loop_zero_sp_drift() {
    // M6 acceptance (brief §6 item 5): tests/accept/tail_accept.ml8 — the
    // 20,000-iteration self-tail probe that rides the harness. This is the
    // structural half of its witness ("no DE/HL SP change across the self-
    // tail loop"): per iteration the HL-stack ops balance (the prologue's
    // single `push hl` against the tail path's single `pop hl`; the second
    // `pop hl` is the non-tail return path) and the tail path's LCR release
    // is exactly the prologue's frame allocation (N × `push de` ↔ `add
    // t,N`), so both stacks return to their entry values every iteration —
    // zero drift over the whole loop. The runtime half is the harness run:
    // any drift would trip the kernel stack-overflow fault long before
    // iteration 20,000 of the 256-cell DE ring.
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests").join("accept");
    let src = std::fs::read_to_string(dir.join("tail_accept.ml8"))
        .expect("read the acceptance tail-loop program");
    let asm = emit_ok(&src);
    let f = idx_after(&asm, "ml8_fn_walk:", 0, "walk fn");
    let g = idx_after(&asm, "\nml8_", f + 1, "next fn");
    let body = &asm[f..g];
    // HL stack: the prologue saves the link exactly once; the tail path
    // restores it exactly once (plus the return path's restore).
    assert_eq!(body.matches("push\thl").count(), 1, "prologue saves HL once");
    assert_eq!(body.matches("pop\thl").count(), 2, "tail + return paths restore HL");
    // DE ring: the prologue allocates N frame cells — the CONTIGUOUS
    // `push de` run right after the saved link (any later `push de` are
    // outgoing call args: transient, popped by the callee's epilogue, never
    // part of the loop-carried frame) ...
    let lines: Vec<&str> = body.lines().collect();
    assert!(lines[0].trim_end() == "ml8_fn_walk:", "the region must start at the label");
    let mut li = 1;
    while li < lines.len() && !lines[li].contains("push\thl") {
        li += 1;
    }
    assert!(li < lines.len(), "prologue must save the link");
    li += 1;
    let mut prologue_allocs = 0;
    while li < lines.len() && lines[li].trim() == "push\tde" {
        prologue_allocs += 1;
        li += 1;
    }
    assert!(prologue_allocs >= 2, "frame allocation missing");
    // ... and the tail path releases exactly N before the direct jump.
    let tail_i = idx_after(body, ".Le3:", 0, "tail path");
    let jump_i = idx_after(body, "j\tml8_fn_walk", tail_i, "direct self-jump");
    assert!(
        !body[..jump_i].contains("jal\tml8_fn_walk"),
        "tail loop must not jal itself"
    );
    let tail = &body[tail_i..jump_i];
    assert_eq!(tail.matches("pop\thl").count(), 1, "tail path restores the link once");
    assert!(tail.contains("lcr\tt,(c)"), "SP read missing");
    assert!(tail.contains("lcr\t(c),t"), "SP write-back missing");
    let add_at = tail.find("add\tt,").expect("the LCR adjust carries an add");
    let digits: String = tail[add_at + 6..]
        .chars()
        .take_while(|c| c.is_ascii_digit())
        .collect();
    let released: usize = digits.parse().expect("numeric SP delta");
    assert_eq!(
        released, prologue_allocs,
        "per-iteration drift: the prologue allocates {prologue_allocs} DE cells but the tail releases {released}"
    );
}

#[test]
fn golden_allocator_structure() {
    let asm = emit_fixture("heap_loop.ml8");
    // ml8_free overlays the rc field with the free-head and threads the list.
    let fr = idx_after(&asm, "\nml8_free:", 0, "ml8_free") + 1;
    let fr_end = match asm[fr..].find("\nml8_") {
        Some(k) => fr + k,
        None => asm.len(),
    };
    let fr_body = &asm[fr..fr_end];
    assert!(fr_body.contains("ld\tbc,ml8_free_head"), "free-head load");
    assert!(fr_body.contains("exg\tft,de"), "free threading exg");
    // ml8_alloc: first-fit walk, split boundary ≥ 5, bump fallback with the
    // wrap and limit checks, the oversize ceiling.
    let al = idx_after(&asm, "\nml8_alloc:", 0, "ml8_alloc") + 1;
    let al_body = &asm[al..];
    assert!(al_body.contains("ld\tbc,ml8_free_head"), "walk head");
    assert!(al_body.contains("ld\tbc,$0005"), "split boundary (≥5) missing");
    assert!(al_body.contains("j/ltu"), "split decision missing");
    assert!(al_body.contains("ml8_heap_bump"), "bump fallback missing");
    assert!(al_body.contains("ml8_heap_limit"), "limit check missing");
    assert!(al_body.contains("$fffb"), "oversize ceiling missing");
    assert!(al_body.contains("ml8_trap_oom"), "OOM trap target missing");
    // The free-list link field overlays rc (offset +0 of a free block) and
    // its word read goes through the general-pair borrow (K5): the broken
    // `ld t,(ft)` / `ld f,(ft)` idiom writes the pointer's low half with the
    // first byte — it must not appear as a word-load pair anymore.
    let borrow_i = idx_after(al_body, "exg\tft,bc", 0, "K5 borrow");
    assert!(
        al_body[borrow_i..].contains("ld\tt,(bc+)"),
        "next-free read must step through the borrowed pair"
    );
    assert!(
        !al_body.contains("ld\tf,(ft)"),
        "the corrupting `ld f,(ft)` second-half load is back"
    );
}

#[test]
fn golden_trap_order_and_exact_messages() {
    let asm = emit_fixture("trap_div.ml8");
    // Trap order: restore SPs → print the message → KExit.
    let t = idx_after(&asm, "ml8_trap_div:", 0, "trap_div");
    let r = idx_after(&asm, "jal\tml8_restore_sps", t, "restore");
    let m = idx_after(&asm, "ld\tde,ml8_msg_div", r, "message load");
    let e = idx_after(&asm, "sys\tML8_SYS_EXIT", m, "KExit");
    assert!(t < r && r < m && m < e, "trap order violated");
    // The exact fixed strings (brief §3.4) — byte-for-byte.
    assert_eq!(decode_db(&asm, "ml8_msg_div"), b"ml8: division by zero\n");
    assert_eq!(decode_db(&asm, "ml8_msg_oom"), b"ml8: out of memory\n");
    let asm2 = emit_fixture("raw_ops.ml8");
    assert_eq!(decode_db(&asm2, "ml8_msg_sys"), b"ml8: invalid syscall\n");
}

#[test]
fn golden_extern_wrapper_dual_abi() {
    let asm = emit_fixture("extern_wide.ml8");
    // combine : i32 -> i32 -> i32 — the first wide param keeps the FT ladder,
    // the second cannot be placed → the HL-stack phase (D2).
    let w = idx_after(&asm, "\nml8_extern_combine:", 0, "wrapper") + 1;
    let j = idx_after(&asm, "jal\tcombine", w, "standard call");
    let body = &asm[w..j];
    // (1) the internal link is saved first…
    assert!(body.starts_with("ml8_extern_combine:\n\tpush\thl"), "push hl first");
    // (2) two HL-stack words pushed (the second i32: high word first)…
    assert_eq!(body.matches("\tld\thl,ft").count(), 2, "stack param words");
    assert_eq!(body.matches("\tpush\thl").count(), 3, "push hl ×3 (link + 2 words)");
    // (2b) N6 word order (the structural half): the wide spill pushes its
    // HIGH word first and its LOW word last, so the low word ends up on top,
    // closest to the return address — the callee's swap-pop consumes
    // low-then-high (the runtime half rides the xwrap `combine` witness).
    // p1 (i32) sits at cells 2..4: high word slot 3, low word slot 4.
    let hi = idx_after(body, "pick\tde,3", 0, "spill high word");
    let lo = idx_after(body, "pick\tde,4", hi, "spill low word");
    assert!(hi < lo, "N6: the wide spill must push the high word first, the low word last");
    // (3) the ladder: LSW onto the FT stack, then the MSW into FT…
    let lsw = idx_after(body, "push\tft", 0, "ladder LSW");
    let msw = body[..lsw].contains("pick\tde,2");
    assert!(msw, "ladder LSW source missing");
    // (4) after the call: link restored, internal DE args popped, return.
    let tail = &asm[j..];
    let p1 = idx_after(tail, "pop\thl", 0, "link restore");
    let p2 = idx_after(tail, "pop\tde", p1 + 1, "arg pop");
    let p3 = idx_after(tail, "pop\tde", p2 + 1, "arg pop 2");
    let p4 = idx_after(tail, "pop\tde", p3 + 1, "arg pop 3");
    let p5 = idx_after(tail, "pop\tde", p4 + 1, "arg pop 4");
    let r = idx_after(tail, "j\t(hl)", p5, "return");
    assert!(p1 < p2 && p5 < r, "post-call sequence order");
    // The import is declared, not defined.
    assert!(asm.contains("\tIMPORT\tcombine"), "IMPORT missing");
    assert!(!asm.contains("\ncombine:"), "the extern itself must not be defined here");
}

#[test]
fn golden_syscall_dispatch_table() {
    let asm = emit_fixture("raw_ops.ml8");
    // The 19-entry table: entry n = the stub executing SYS (8+n).
    let t = idx_after(&asm, "ml8_systab:", 0, "systab");
    let entries: Vec<&str> = asm[t..]
        .lines()
        .skip(1)
        .take_while(|l| l.trim().starts_with("DW"))
        .map(|l| l.trim())
        .collect();
    assert_eq!(entries.len(), 19, "systab entries");
    for (i, e) in entries.iter().enumerate() {
        assert_eq!(e.trim(), format!("DW\tml8_sys_stub_{i}"), "entry {i}");
    }
    // Each stub exists and executes its SYS immediate (8+i).
    for i in 0..19u16 {
        let s = idx_after(&asm, &format!("ml8_sys_stub_{i}:"), 0, &format!("stub {i}"));
        let sys = idx_after(&asm, "\tsys\t", s, &format!("stub {i} sys"));
        let line = asm[sys..].lines().next().unwrap();
        let imm: u32 = line
            .split('\t')
            .nth(2)
            .unwrap_or("")
            .trim()
            .parse()
            .unwrap_or_else(|_| panic!("stub {i}: non-numeric sys immediate: {line:?}"));
        assert_eq!(imm, 8 + i as u32, "stub {i} immediate");
    }
    // The dispatch range check: unsigned above 18 traps BEFORE the table read.
    let d = idx_after(&asm, "ml8_ns_raw_syscall:", 0, "dispatch");
    let chk = idx_after(&asm, "cmp\te,18", d, "range cmp");
    let trap_near = asm[chk..(chk + 200).min(asm.len())]
        .find("ml8_trap_sys")
        .expect("no trap target near the range check");
    assert!(trap_near < 200, "trap target too far from the check");
    let tab = idx_after(&asm, "ld\tft,ml8_systab", d, "table load");
    assert!(chk < tab, "range check must precede the table read");
}

#[test]
fn golden_dirty_ram_control_word_init() {
    // Every control word is explicitly initialised before any allocation or
    // release can run: SP snapshots, heap words, worklist heads, drain flags.
    let asm = emit_fixture("tuple.ml8"); // tuples → fixpoint-discovered families
    let s = idx_after(&asm, "ml8_start:", 0, "startup");
    let e = idx_after(&asm, "jal\tml8_init_run", s, "init call");
    let init = &asm[s..e];
    for cell in [
        "ml8_sp_ft",
        "ml8_sp_bc",
        "ml8_sp_de",
        "ml8_sp_hl",
        "ml8_heap_base",
        "ml8_heap_limit",
        "ml8_heap_bump",
        "ml8_free_head",
        "ml8_draining",
        "ml8_drain_any",
        // both tuple families — including the INNER one discovered by the
        // destructor fixpoint (its head must still be zeroed):
        "ml8_wl_tuple_i8_i8",
        "ml8_wl_tuple_tuple_i8_i8_i8",
    ] {
        assert!(init.contains(cell), "startup does not initialise {cell}");
    }
    // `init` spans startup up to (not including) the first call of user code
    // — every cell above is initialised inside it, i.e. before any release
    // or allocation can run. BSS declares the cells too (the hardware does
    // NOT zero them — this is the dirty-RAM guarantee).

    assert!(asm.contains("ml8_free_head:\tDS\t2"));
    assert!(asm.contains("ml8_wl_tuple_i8_i8:\tDS\t2"));
}

#[test]
fn golden_operator_lowering_witnesses() {
    let asm = emit_fixture("arith.ml8");
    // i32 arithmetic drags the wide helpers in (mul32 composes mul16w+mul16;
    // the div family brings the 32-bit long division).
    for label in ["ml8_mul16w:", "ml8_mul32:", "ml8_udiv32:", "ml8_umod32:", "ml8_shl32:"] {
        assert!(asm.contains(label), "{label} missing");
    }
    // The signed helpers exist too (a / b and a mod b on i32 are signed).
    for label in ["ml8_sdiv32:", "ml8_smod32:"] {
        assert!(asm.contains(label), "{label} missing");
    }
    // A divisor zero-check sits between the function entry and the div helper
    // call: cmp → trap jump → jal.
    let f = idx_after(&asm, "ml8_fn_main:", 0, "main");
    let body = &asm[f..idx_after(&asm, "\nml8_", f + 1, "next")];
    let div_call = idx_after(body, "jal\tml8_sdiv32", 0, "sdiv call");
    let before = &body[..div_call];
    assert!(before.contains("cmp\tt,$00") || before.contains("cmp\tft,bc") || before.contains("tst\tft"), "no zero-check staging before the divide");
    assert!(
        before.rfind("ml8_trap_div").is_some(),
        "the trap target is not referenced before the divide"
    );
    let trap_check = before.rfind("ml8_trap_div").unwrap();
    assert!(trap_check < div_call, "trap check must precede the call");
}

#[test]
fn golden_short_circuit_skips_the_rhs() {
    // `false && (1 / 0 = 0)` — the division lives behind a branch that a
    // constant-false left operand never takes.
    let asm = emit_fixture("shortcircuit.ml8");
    let f = idx_after(&asm, "ml8_fn_main:", 0, "main");
    let g = idx_after(&asm, "\nml8_", f + 1, "end of main region");
    let body = &asm[f..g];
    // The RHS trap reference exists in main (the code is emitted)…
    assert!(body.contains("ml8_trap_div"), "RHS divide missing");
    // …but a conditional branch precedes it (the skip over the RHS).
    let trap = idx_after(body, "ml8_trap_div", 0, "trap ref");
    let cond = body[..trap]
        .rfind("j/eq")
        .or_else(|| body[..trap].rfind("j/ne"))
        .expect("no conditional skip before the RHS");
    assert!(cond < trap, "branch must precede the RHS trap");
    // safe x = x <> 0 && 100 / x > 1 — the same shape inside the function.
    let s = idx_after(&asm, "ml8_fn_safe:", 0, "safe");
    let send = match asm[s + 1..].find("\nml8_") {
        Some(k) => s + 1 + k,
        None => asm.len(),
    };
    let sbody = &asm[s..send];
    let strap = idx_after(sbody, "ml8_trap_div", 0, "safe trap");
    let scnd = sbody[..strap].rfind("j/eq").expect("safe: no skip branch");
    assert!(scnd < strap);
}

#[test]
fn golden_self_contained_file_shape() {
    for &name in FIXTURES {
        let asm = emit_fixture(name);
        // No firmware INCLUDE directives: every constant is defined in-file…
        for l in asm.lines() {
            let t = l.trim();
            assert!(
                !t.starts_with("INCLUDE"),
                "{name}: INCLUDE directive found: {l:?}"
            );
        }
        assert!(asm.contains("RC8_SP_FT\tEQU\t$00"), "{name}: LCR index EQUs missing");
        assert!(asm.contains("ML8_SYS_EXIT\tEQU\t13"), "{name}: syscall EQU missing");
        // …and the only IMPORTs are the M5 handoff labels / extern targets.
        for line in asm.lines() {
            if line.trim_start().starts_with("IMPORT") {
                let sym = line.split_whitespace().nth(1).unwrap();
                assert!(
                    sym == "combine" || sym.starts_with("ml8_ns_"),
                    "{name}: unexpected import {sym}"
                );
            }
        }
    }
}

#[test]
fn golden_entry_block_at_zero() {
    let asm = emit_fixture("globals.ml8");
    // Entry:: is the first label of the first CODE section: di → jal
    // ml8_start → the reserved vector page.
    let sec = idx_after(&asm, "SECTION\t\"Code\",CODE", 0, "code section");
    let e = idx_after(&asm, "Entry::", sec, "entry");
    let di = idx_after(&asm, "\tdi", e, "di");
    let j = idx_after(&asm, "jal\tml8_start", di, "start jump");
    let ds = idx_after(&asm, "DS\t58", j, "pad");
    let page = idx_after(&asm, "DS\t192", ds, "vector page");
    assert!(sec < e && e < di && di < j && j < ds && ds < page);
    // Entry:: is the FIRST label of the Code section (nothing else between).
    let between = &asm[e..sec + 4096.min(asm.len())];
    let _ = between;
    let code_head = &asm[sec..];
    let first_label = code_head
        .lines()
        .skip(1)
        .find(|l| !l.trim().is_empty() && !l.trim_start().starts_with(';'))
        .expect("code section content");
    assert_eq!(first_label.trim(), "Entry::", "Entry must lead the Code section");
}

// ---------------------------------------------------------------------------
// Budget, reachability, deep shapes
// ---------------------------------------------------------------------------

#[test]
fn budget_near_limit_compiles() {
    // 120 binder cells stay inside the 0..127 DE budget.
    let asm = emit_ok(&let_chain(120));
    assert!(asm.contains("ml8_fn_main"));
}

#[test]
fn budget_over_limit_is_a_diagnostic_not_a_wrap() {
    let msg = emit_err_msg(&let_chain(130));
    assert!(msg.contains("frame too large"), "{msg}");
    assert!(msg.contains("0..127"), "{msg}");
    // A long list literal overflows the per-level staging the same honest way.
    let msg = emit_err_msg(&list_literal(100));
    assert!(msg.contains("frame too large"), "{msg}");
}

#[test]
fn deep_shapes_within_budget_robust() {
    // 50-element literal: the iterative chain walker handles it (no Rust-stack
    // recursion per level) and links.
    let src = list_literal(50);
    let asm = emit_ok(&src);
    let tag = "deep50";
    let p = write_asm(tag, &asm);
    let o = assemble(&p);
    link(tag, &[o]);
    // 200 nested lets exceed the budget — again a diagnostic, never a panic
    // or a wrapped index (the test reaching the assert IS the no-panic proof).
    let msg = emit_err_msg(&let_chain(200));
    assert!(msg.contains("frame too large"), "{msg}");
}

#[test]
fn reachability_skips_unreachable_code() {
    let asm = emit_fixture("unreachable.ml8");
    assert!(!asm.contains("ml8_fn_dead_code"), "unreachable function emitted");
    assert!(asm.contains("ml8_fn_used"), "reachable function missing");
    assert!(asm.contains("ml8_fn_main"));
}

#[test]
fn startup_runs_inits_before_main_and_exits_via_kexit() {
    let asm = emit_fixture("globals.ml8");
    let s = idx_after(&asm, "ml8_start:", 0, "startup");
    let i = idx_after(&asm, "jal\tml8_init_run", s, "init call");
    let m = idx_after(&asm, "jal\tml8_fn_main", i, "main call");
    let x = idx_after(&asm, "ml8_exit:", m, "exit label");
    let k = idx_after(&asm, "sys\tML8_SYS_EXIT", x, "KExit");
    assert!(s < i && i < m && m < x && x < k, "startup order violated");
    // The exit path restores the entry SPs first.
    let r = idx_after(&asm, "jal\tml8_restore_sps", m, "restore");
    assert!(m < r && r < k);
}

#[test]
fn emit_error_display_and_span() {
    // EmitError carries a positioned message (the frame diagnostic points at
    // the offending function).
    let msg = emit_err_msg(&let_chain(130));
    assert!(msg.contains("ml8_fn_main"), "{msg}");
}
// ---------------------------------------------------------------------------
// M4 review regressions (K1–K14, M1, N-series) — one witness per finding:
// the fixed emitted shape (or the compile diagnostic), reproducible from the
// fixture/probe sources without the emulator. Runtime witnesses ride
// tools/smoke.py (M2 evidence).
// ---------------------------------------------------------------------------

/// The index of the first non-blank, non-comment line AFTER the line
/// containing `from` (callers pass an offset inside the check line).
fn next_line(asm: &str, from: usize) -> usize {
    let bytes = asm.as_bytes();
    // Advance past the end of the line containing `from`.
    let mut i = from.min(bytes.len());
    while i < bytes.len() && bytes[i] != b'\n' {
        i += 1;
    }
    i = (i + 1).min(bytes.len());
    while i < bytes.len() {
        let mut j = i;
        while j < bytes.len() && bytes[j] != b'\n' {
            j += 1;
        }
        let text = asm[i..j].trim();
        if !text.is_empty() && !text.starts_with(';') {
            return i;
        }
        i = j + 1;
    }
    asm.len()
}

/// The text of the line starting at `idx`, trimmed.
fn line_at(asm: &str, idx: usize) -> String {
    let end = asm[idx..].find('\n').map(|k| idx + k).unwrap_or(asm.len());
    asm[idx..end].trim().to_string()
}

/// The function/routine region: from `label:` up to the next column-0
/// `ml8_*` label or a SECTION directive.
fn routine_region<'a>(asm: &'a str, label: &str) -> &'a str {
    // Start at the line AFTER the label definition line.
    let li = idx_after(asm, &format!("\n{label}:"), 0, label);
    let s = match asm[li + 1..].find('\n') {
        Some(k) => li + 1 + k + 1,
        None => asm.len(),
    };
    // Walk EVERY line from `s` to the next `ml8_` label or SECTION line
    // (exclusive). (M5 note: the original walk re-found the newline from
    // `search` and then started the line AFTER it — examining every OTHER
    // line. It happened to terminate on the right label by line-count
    // parity; any emission-length change flipped the parity and silently
    // widened the region — witnessed when the udiv32 borrow-fold fix moved
    // `ml8_umod32:` to an unexamined line and r2_udiv32_q_pair_shift_carries
    // counted both routines' patterns.)
    let mut e = asm.len();
    let mut search = s;
    while search < asm.len() {
        let nl = match asm[search..].find('\n') {
            Some(k) => search + k,
            None => break,
        };
        let line = asm[search..nl].trim_end();
        if line.contains("SECTION") || (line.starts_with("ml8_") && !line.starts_with(label)) {
            e = search;
            break;
        }
        search = nl + 1;
    }
    &asm[s..e]
}

/// Every `stow de,#k` / `pick de,#k` index in a region.
fn frame_indices(region: &str) -> Vec<u16> {
    let mut out = vec![];
    for line in region.lines() {
        let t = line.trim();
        for prefix in ["stow\tde,", "pick\tde,"] {
            if let Some(rest) = t.strip_prefix(prefix) {
                if let Ok(k) = rest.trim().parse::<u16>() {
                    out.push(k);
                }
            }
        }
    }
    out
}

/// The `stow de,#k` target slot on the line following the one at `imm_idx`.
fn stow_target_after(body: &str, imm_idx: usize) -> u16 {
    let start = match body[imm_idx..].find('\n') {
        Some(k) => imm_idx + k + 1,
        None => panic!("no line after immediate"),
    };
    let end = body[start..].find('\n').map(|k| start + k).unwrap_or(body.len());
    let t = body[start..end].trim();
    let rest = t
        .strip_prefix("stow\tde,")
        .unwrap_or_else(|| panic!("expected a stow after the immediate, got {t:?}"));
    rest.trim().parse().expect("stow slot")
}

// -- K1: the startup heap-wrap check traps only on a wrapped limit ----------

#[test]
fn k1_startup_heap_wrap_check_is_conditional() {
    let asm = emit_fixture("globals.ml8");
    let s = idx_after(&asm, "ml8_start:", 0, "startup");
    let e = idx_after(&asm, "jal\tml8_init_run", s, "init call");
    let start = &asm[s..e];
    let add = idx_after(start, "add\tft,", 0, "heap-size add");
    let cmp = idx_after(start, "cmp\tft,bc", add, "wrap cmp");
    // The instruction right after the compare must be CONDITIONAL (a native
    // j/cc or a far-trampoline's inverted skip). The old shape jumped to the
    // OOM trap unconditionally — every run trapped at startup.
    let after = line_at(start, next_line(start, cmp + 1));
    assert!(
        after.starts_with("j/"),
        "the startup wrap trap must be conditional, got {after:?}"
    );
    // And the trap target is referenced (the check still exists).
    let window = &start[cmp..(cmp + 200).min(start.len())];
    assert!(window.contains("ml8_trap_oom"), "wrap check lost its trap target");
}

// -- K2: the allocator oversize check traps only an oversize request --------

#[test]
fn k2_alloc_oversize_check_is_conditional() {
    let asm = emit_fixture("heap_loop.ml8");
    let a = idx_after(&asm, "\nml8_alloc:", 0, "alloc") + 1;
    // The FIRST test in the routine is the size-MSW check.
    let tst = idx_after(&asm, "tst\tft", a, "msw tst");
    let after = line_at(&asm, next_line(&asm, tst + 1));
    assert!(
        after.starts_with("j/"),
        "the oversize trap must be conditional (j/ne shape), got {after:?}"
    );
    let window = &asm[tst..(tst + 200).min(asm.len())];
    assert!(window.contains("ml8_trap_oom"), "oversize check lost its trap target");
    // The whole-allocation path survives: a small program's alloc body still
    // carries the ceiling compare.
    assert!(asm[a..].contains("ld\tbc,$fffb"), "ceiling compare missing");
}

// -- K3: div/mod zero checks are conditional at every width ------------------

#[test]
fn k3_divzero_traps_are_conditional_at_every_width() {
    // 8-bit: `cmp t,$00` + conditional; 16-bit: `tst ft` + conditional.
    let src8 = "let main = fun () -> let x : i8 = 7 in let y : i8 = 5 in let z = x / y in let w = x mod y in ()\n";
    let src16 = "let main = fun () -> let x : i16 = 7 in let y : i16 = 5 in let z = x / y in let w = x mod y in ()\n";
    let asm8 = emit_ok(src8);
    let asm16 = emit_ok(src16);
    let f8 = routine_region(&asm8, "ml8_fn_main");
    let f16 = routine_region(&asm16, "ml8_fn_main");
    for (body, pat, what) in [
        (f8, "cmp\tt,$00", "8-bit"),
        (f16, "tst\tft", "16-bit"),
    ] {
        let mut found = 0;
        let mut from = 0;
        while let Some(i) = body[from..].find(pat) {
            let i = from + i;
            let after = line_at(body, next_line(body, i + pat.len()));
            assert!(
                after.starts_with("j/"),
                "{what} zero-check must be conditional, got {after:?}"
            );
            // ...and it guards a real trap reference.
            let window = &body[i..(i + 240).min(body.len())];
            assert!(window.contains("ml8_trap_div"), "{what} check lost its trap");
            found += 1;
            from = i + pat.len();
        }
        assert!(found >= 2, "{what}: expected a check per div/mod site, found {found}");
    }
    // Negative witness: the trap fixture's constant-zero divisor still takes
    // the trap path (the check exists and targets ml8_trap_div).
    let asm = emit_fixture("trap_div.ml8");
    assert!(asm.contains("ml8_trap_div"), "trap fixture lost the trap target");
}

// -- K4: exit/trap paths restore SP_HL without eating the return link --------

#[test]
fn k4_exit_and_trap_paths_restore_sp_hl_safely() {
    let asm = emit_fixture("trap_div.ml8");
    // restore_sps covers FT/BC/DE only — the SP_HL write reloads HL from the
    // new top, and HL carries the JAL link the routine returns through.
    let r = routine_region(&asm, "ml8_restore_sps");
    assert!(r.contains("ml8_sp_ft") && r.contains("ml8_sp_bc") && r.contains("ml8_sp_de"),
        "restore_sps lost an SP snapshot");
    assert!(!r.contains("ml8_sp_hl"), "restore_sps must NOT write SP_HL (it eats the link)");
    assert!(r.contains("j\t(hl)"), "restore_sps returns through the intact link");
    // Every trap: jal restore → inline SP_HL → message load → KExit, in order.
    for (lbl, msg) in [("ml8_trap_div", "ml8_msg_div"), ("ml8_trap_oom", "ml8_msg_oom")] {
        let t = idx_after(&asm, &format!("\n{lbl}:"), 0, lbl);
        let jal = idx_after(&asm, "jal\tml8_restore_sps", t, "restore call");
        let hl = idx_after(&asm, "ld\tde,ml8_sp_hl", jal, "inline SP_HL");
        let m = idx_after(&asm, &format!("ld\tde,{msg}"), hl, "message load");
        let e = idx_after(&asm, "sys\tML8_SYS_EXIT", m, "KExit");
        assert!(t < jal && jal < hl && hl < m && m < e, "{lbl} order violated");
    }
    // The invalid-syscall trap has the same shape.
    let asm2 = emit_fixture("raw_ops.ml8");
    let t = idx_after(&asm2, "\nml8_trap_sys:", 0, "trap_sys");
    let jal = idx_after(&asm2, "jal\tml8_restore_sps", t, "restore call");
    let hl = idx_after(&asm2, "ld\tde,ml8_sp_hl", jal, "inline SP_HL");
    let m = idx_after(&asm2, "ld\tde,ml8_msg_sys", hl, "message load");
    let e = idx_after(&asm2, "sys\tML8_SYS_EXIT", m, "KExit");
    assert!(t < jal && jal < hl && hl < m && m < e, "trap_sys order violated");
    // The normal exit path: restore → inline SP_HL → KExit.
    let x = idx_after(&asm, "\nml8_exit:", 0, "exit");
    let jal = idx_after(&asm, "jal\tml8_restore_sps", x, "restore call");
    let hl = idx_after(&asm, "ld\tde,ml8_sp_hl", jal, "inline SP_HL");
    let e = idx_after(&asm, "sys\tML8_SYS_EXIT", hl, "KExit");
    assert!(x < jal && jal < hl && hl < e, "exit order violated");
}

// -- K5: the corrupting FT word-load pair is gone everywhere -----------------

#[test]
fn k5_no_corrupting_ft_word_load_pair_in_any_fixture() {
    // `ld t,(ft)` writes T — the LOW half of the pointer being read — so the
    // old `ld t,(ft)` / `ld f,(ft)` pair read the second byte through a
    // corrupted address. No fixture may contain the pair anymore (the single
    // byte-class `ld t,(ft)` stays: FT dies with it).
    for &name in FIXTURES {
        let asm = emit_fixture(name);
        assert!(
            !asm.contains("ld\tf,(ft)"),
            "{name}: the corrupting `ld f,(ft)` second-half load is back"
        );
    }
    // Positive witnesses: the general-pair borrow idiom carries the heap
    // word reads in the routines that do them.
    let heap = emit_fixture("heap_loop.ml8");
    for pat in ["exg\tft,bc", "ld\tt,(bc+)", "ld\tf,(bc+)"] {
        assert!(heap.contains(pat), "allocator borrow-load {pat:?} missing");
    }
    let closure = emit_fixture("closure.ml8");
    let drain = routine_region(&closure, "ml8_drain");
    assert!(drain.contains("exg\tft,bc"), "drain code-word borrow-load missing");
    let raw = emit_fixture("raw_ops.ml8");
    let d = idx_after(&raw, "ml8_ns_raw_syscall:", 0, "syscall dispatch");
    let window = &raw[d..(d + 600).min(raw.len())];
    assert!(window.contains("exg\tft,bc"), "syscall-table borrow-load missing");
}

// -- K6: binder slots come from the VALUE type --------------------------------

#[test]
fn k6_i32_let_binders_get_disjoint_two_cell_slots() {
    let src = "let main = fun () ->\n    let a : i32 = 70000 in\n    let b : i32 = 13 in\n    let m = a * b in\n    ()\n";
    let asm = emit_ok(src);
    let body = routine_region(&asm, "ml8_fn_main");
    // a's LSW store follows `ld de,$1170`; b's follows `ld de,$000D`.
    let la = idx_after(body, "ld\tde,$1170", 0, "a lsw imm");
    let sa = stow_target_after(body, la);
    let lb = idx_after(body, "ld\tde,$000D", 0, "b lsw imm");
    let sb = stow_target_after(body, lb);
    assert!(
        sb == sa + 2,
        "the i32 binders must occupy disjoint two-cell slots: a@{sa} b@{sb}"
    );
    // The MSW stores land one slot BELOW each LSW (MSW at the lower index).
    let hia = stow_target_after(body, idx_after(body, "ld\tde,$0001", la, "a msw imm"));
    let hib = stow_target_after(body, idx_after(body, "ld\tde,$0000", lb, "b msw imm"));
    assert_eq!(hia, sa - 1, "a's MSW slot");
    assert_eq!(hib, sb - 1, "b's MSW slot");
    // No b-store may target a's cells.
    assert!(![sa, sa - 1].contains(&hib), "b's MSW store clobbers a");
}

#[test]
fn k6_let_bound_tuple_match_emits_and_links() {
    // Pre-fix: `internal: tuple field projection on a non-tuple value` —
    // collect_binders recorded the LET's body type as the binder type.
    let src = "let main = fun () ->\n    let p = (1, 2) in\n    let s = (match p with | (a, b) -> a + b) in\n    ()\n";
    let asm = emit_ok(src);
    let tag = "k6_tuple_link";
    let p = write_asm(tag, &asm);
    let o = assemble(&p);
    link(tag, &[o]);
}

// -- K7: the closure dispatch runs exactly one destructor per record ----------

#[test]
fn k7_closure_dispatch_skip_target_is_after_the_destructor() {
    let asm = emit_fixture("closure.ml8");
    let drain = routine_region(&asm, "ml8_drain");
    let mut dtors = 0;
    let mut from = 0;
    while let Some(k) = drain[from..].find("jal\tml8_dtor_cl") {
        let k = from + k;
        // The guard compare precedes the destructor…
        let cmp = drain[..k].rfind("cmp\tft,bc").expect("dispatch cmp");
        let window = &drain[cmp..k];
        // …with NO label definition between them (the old shape labelled the
        // destructor's fallthrough as the hit target — every record ran every
        // destructor) and at least one conditional jump.
        assert!(
            !window.lines().any(|l| l.trim_end().ends_with(':') && !l.trim_start().starts_with(';')),
            "a label sits between the guard cmp and the dtor jal: {window:?}"
        );
        assert!(
            window.lines().any(|l| l.trim().starts_with("j/")),
            "no conditional guard before the dtor jal: {window:?}"
        );
        // A match runs the destructor and LEAVES the chain.
        let after = &drain[k..];
        let next2 = &after[..(after.find('\n').map(|x| after[x + 1..].find('\n').map(|y| x + 1 + y).unwrap_or(after.len())).unwrap_or(after.len()))];
        assert!(
            next2.lines().skip(1).any(|l| l.trim().starts_with("j\t")),
            "the matched destructor must jump out of the chain: {next2:?}"
        );
        dtors += 1;
        from = k + 5;
    }
    assert!(dtors >= 2, "expected the two closure destructors in the drain, found {dtors}");
}

// -- K8: the split remainder stores PAYLOAD size ------------------------------

#[test]
fn k8_split_remainder_stores_payload_size() {
    let asm = emit_fixture("heap_loop.ml8");
    let al = idx_after(&asm, "\nml8_alloc:", 0, "alloc") + 1;
    let body = &asm[al..];
    // The split decision (remainder total ≥ 5) precedes the correction.
    let split = idx_after(body, "ld\tbc,$0005", 0, "split bound");
    // K8: the remainder's size field stores srem − 4 (payload semantics —
    // the free block keeps its 4-byte header).
    let sub = idx_after(body, "sub\tft,4", split, "srem-4");
    let store = idx_after(body, "ld\t(de),ft", sub, "remainder size store");
    assert!(split < sub && sub < store, "remainder payload correction order violated");
    // Both 16-bit subs of the srem computation are still there (total bytes).
    assert!(body[..split].contains("sub\tft,bc"), "srem computation missing");
}

// -- K9: tail geometry — in-frame STOWs, balanced adjust, budget -------------

#[test]
fn k9_tail_stows_stay_inside_the_frame() {
    let asm = emit_fixture("tail_loop.ml8");
    let body = routine_region(&asm, "ml8_fn_go");
    // go: A=1 (x), tail list A'=2 cells, M=2 → pad=1; temps h=2 → L'=3.
    // Prologue pushes (L' cells, no HL save in go):
    let pushes = body
        .lines()
        .take_while(|l| l.trim() == "push\tde")
        .count();
    assert_eq!(pushes, 3, "go's padded prologue must push L'=3 cells");
    // Every frame index stays inside the frame (≤ L'+A = 4) — the old shape
    // STOWed slot 4 = stack[E+2], one cell into the CALLER's territory.
    let idxs = frame_indices(body);
    assert!(!idxs.is_empty(), "no frame accesses found");
    for k in &idxs {
        assert!(*k >= 1 && *k <= 4, "frame index {k} outside go's frame (1..=4)");
    }
    assert!(idxs.contains(&4), "the tail area must reach the frame top");
    // The SP adjust is L' + A − A' = 2 (NOT just L').
    assert!(body.contains("add\tt,2"), "tail adjust must be L+A−A' = 2");
    // loop (equal arity) keeps the classic shape: adjust = L = 5.
    let loop_body = routine_region(&asm, "ml8_fn_loop");
    assert!(loop_body.contains("add\tt,5"), "loop's equal-arity adjust changed");
}

#[test]
fn k9_wide_tail_budget_near_and_over_limit() {
    // A tail call WIDER than the function's own params forces the reserved
    // padding; filler lets walk the frame toward the 127-cell budget.
    let prog = |n: usize| {
        let mut s = String::from("let w (a : i8) (b : i8) (c : i8) (d : i8) = a + b + c + d\n");
        s.push_str("let rec f x =\n");
        for i in 0..n {
            s.push_str(&format!("    let d{i} = x in\n"));
        }
        s.push_str("    if x = 0 then 0 else w x x x x\n");
        s.push_str("let main = fun () -> let r = f 1 in ()\n");
        s
    };
    // Near limit: compiles, and EVERY emitted index stays ≤ 127 (never a
    // wrapped PICK/STOW).
    let asm = emit_ok(&prog(100));
    let body = routine_region(&asm, "ml8_fn_f");
    let idxs = frame_indices(body);
    assert!(!idxs.is_empty());
    for k in &idxs {
        assert!(*k <= 127, "wrapped/over-budget frame index {k}");
    }
    // Over limit: the honest *frame too large* diagnostic.
    let msg = emit_err_msg(&prog(200));
    assert!(msg.contains("frame too large"), "{msg}");
    assert!(msg.contains("ml8_fn_f"), "{msg}");
}

// -- K10: 32-bit equality shapes ----------------------------------------------

#[test]
fn k10_32bit_scalar_eq_has_one_false_path_and_full_param_area() {
    let src = "let main = fun () ->\n    let p : i32 = 5 in\n    let q : i32 = 9 in\n    let s = p = q in\n    ()\n";
    let asm = emit_ok(src);
    let body = routine_region(&asm, "ml8_eqcmp_0");
    // Two word compares…
    let cmps: Vec<usize> = body
        .match_indices("cmp\tft,bc")
        .map(|(i, _)| i)
        .collect();
    assert_eq!(cmps.len(), 2, "expected both word compares");
    // …both mismatch jumps target the SAME false label (the old LSW-mismatch
    // target sat past `ld t,$00` and left T garbage-truthy)…
    let mut targets: Vec<String> = vec![];
    for c in &cmps {
        let after = &body[*c..];
        let nl = after.find('\n').unwrap();
        let jline = after[nl + 1..after[nl + 1..].find('\n').map(|k| nl + 1 + k).unwrap_or(after.len())]
            .lines()
            .next()
            .unwrap_or("")
            .trim()
            .to_string();
        assert!(jline.starts_with("j/ne") || jline.starts_with("j/NE"), "mismatch guard: {jline:?}");
        targets.push(jline.split_whitespace().nth(1).unwrap().to_string());
    }
    assert_eq!(targets[0], targets[1], "both word mismatches must share one false path");
    // …and that label sets T=0; the equal path sets T=1 before the label
    // DEFINITION.
    let fl_def = body
        .find(&format!("\n{}:", targets[0]))
        .expect("false label definition");
    let fl_body = &body[fl_def..(fl_def + 60).min(body.len())];
    assert!(fl_body.contains("ld\tt,$00"), "the shared false path must set T=0");
    assert!(body[..fl_def].contains("ld\tt,$01"), "equal path sets T=1");
    // The param area is 4 cells for a 32-bit compare (16 locals + 4): the
    // epilogue advances SP by 20 — the old n_params=2 read the wrong cells.
    assert!(body.contains("add\tt,20"), "32-bit eq param area must be 4 cells");
    assert!(body.contains("pick\tde,19") && body.contains("pick\tde,20"),
        "the b-side pair (slots 19/20) must be read");
}

#[test]
fn k10_32bit_call_result_and_list_equality_emit_and_link() {
    // A 32-bit CALL RESULT compared (the ladder parks as a pair — the call
    // site must push TWO cells per 32-bit argument).
    let src = "let g (a : i32) (b : i32) = a + b\n\
               let main = fun () ->\n    let p : i32 = 5 in\n    let q : i32 = 9 in\n    let r = g p q in\n    let s = r = 14 in\n    ()\n";
    let asm = emit_ok(src);
    // g's call pushes the two i32 args as 2+2 cells: four `push de` before
    // the jal (the old under-push moved two cells).
    let f = routine_region(&asm, "ml8_fn_main");
    let jal = idx_after(f, "jal\tml8_fn_g", 0, "g call");
    // The prologue's pushes sit at the top; the call's own pushes are the
    // ones between the last prologue push and the jal.
    let prologue_end = f
        .lines()
        .enumerate()
        .take_while(|(_, l)| l.trim() == "push\thl" || l.trim() == "push\tde")
        .count();
    let prologue_bytes: usize = f.lines().take(prologue_end).map(|l| l.len() + 1).sum();
    let pushes = f[prologue_bytes..jal].matches("push\tde").count();
    assert_eq!(pushes, 4, "a 32-bit call must push two cells per i32 argument");
    // The eq node for `r = 14` exists and its routine has the 4-cell area.
    assert!(asm.contains("ml8_eqcmp_"), "eq node routine missing");
    // List/tuple element compares: the instance routine emits and links.
    let src2 = "let main = fun () -> let l = [1; 2] = [1; 2] in let t = (1, 2) = (1, 2) in ()\n";
    let asm2 = emit_ok(src2);
    assert!(asm2.contains("ml8_eq_list_i8"), "list equality instance missing");
    let tag = "k10_eq_link";
    let p = write_asm(tag, &asm2);
    let o = assemble(&p);
    link(tag, &[o]);
}

// -- K11: the 32-bit shift count parks as a pair and passes the LSW ----------

#[test]
fn k11_32bit_shift_count_pair_parking_and_lsw_arg() {
    let src = "let main = fun () -> let a : i32 = 65536 in let s = a lsl 3 in ()\n";
    let asm = emit_ok(src);
    let body = routine_region(&asm, "ml8_fn_main");
    // The count immediate (3) parks as TWO cells: lo at s+1, hi(=0) at s.
    let lo = idx_after(body, "ld\tde,$0003", 0, "count lo");
    let slo = stow_target_after(body, lo);
    let hi = idx_after(body, "ld\tde,$0000", lo, "count hi");
    let shi = stow_target_after(body, hi);
    assert_eq!(shi + 1, slo, "the count must park as a pair (MSW at s, LSW at s+1)");
    // The helper's count ARGUMENT is staged from the LSW cell — the old code
    // passed the MSW slot (= 0), so every constant count shifted by zero.
    let jal = idx_after(body, "jal\tml8_shl32", slo as usize, "shl32 call");
    let window = &body[slo as usize..jal];
    assert!(window.contains(&format!("pick\tde,{}", slo)),
        "the count temp must be copied from the LSW slot {slo}");
    // The neighbour slot above the pair must not be the parking target.
    // (Imm32 to_slot writes dst/dst+1 only — a 1-cell allocation would have
    // stomped dst+1's neighbour.)
    assert!(slo + 1 <= 127);
}

// -- K12: udiv32 propagates the LSW borrow into the MSW subtract -------------

#[test]
fn k12_udiv32_propagates_the_lsw_borrow() {
    let asm = emit_fixture("arith.ml8");
    let body = routine_region(&asm, "ml8_udiv32");
    // The word-wise r -= b absorbs the LSW borrow: a borrow bit (0/1) is
    // computed BEFORE r_l is overwritten, stashed, and subtracted from the
    // MSW result behind a zero test (`sub ft,1` guarded by `cmp t,$00`).
    assert!(body.contains("sub\tft,1"), "borrow absorption missing from udiv32");
    let borrow_cmp = idx_after(body, "cmp\tft,bc", 0, "borrow cmp");
    let stash = idx_after(body, "stow\tde,6", borrow_cmp, "borrow stash");
    let lsub = idx_after(body, "sub\tft,bc", stash + "stow\tde,6".len(), "lsw subtract");
    let msub = idx_after(body, "sub\tft,bc", lsub + "sub\tft,bc".len(), "msw subtract");
    let absorb = idx_after(body, "sub\tft,1", msub + "sub\tft,bc".len(), "borrow absorb");
    assert!(borrow_cmp < stash && stash < lsub && lsub < msub && msub < absorb,
        "borrow sequence order violated");
    // umod32 shares the core — same witness.
    let body2 = routine_region(&asm, "ml8_umod32");
    assert!(body2.contains("sub\tft,1"), "borrow absorption missing from umod32");
}

// -- K13: the indirect tail re-derives the code word after the SP adjust -----

#[test]
fn k13_indirect_tail_rederives_code_word_after_adjust() {
    let asm = emit_fixture("closure.ml8");
    let body = routine_region(&asm, "ml8_fn_twice_i8");
    // The code word must NOT ride DE through the clobbering LCR SP write.
    assert!(!body.contains("j\t(de)"), "the code word still rides DE through the adjust");
    let adj = idx_after(body, "lcr\t(c),t", 0, "sp adjust");
    let rec = idx_after(body, "pick\tde,1", adj, "record re-derive (slot 1)");
    let payload = idx_after(body, "add\tft,4", rec, "payload start");
    let bor = idx_after(body, "exg\tft,bc", payload, "borrow load");
    let jmp = idx_after(body, "j\t(ft)", bor, "code jump");
    assert!(adj < rec && rec < payload && payload < bor && bor < jmp,
        "code-word re-derivation order violated");
}

// -- K14 + N1: seq-eq passes block pointers; literal patterns check length ---

#[test]
fn k14_seq_eq_passes_block_pointers_and_eqseq_owns_the_header_offset() {
    let src = "let main = fun () -> let a = \"abc\" = \"abd\" in let b = \"ab\" = \"abc\" in ()\n";
    let asm = emit_ok(src);
    // The node routine passes BLOCK pointers — no +6 pre-add anywhere…
    for i in 0..2 {
        let body = routine_region(&asm, &format!("ml8_eqcmp_{i}"));
        assert!(!body.contains("add\tft,$0006"), "eqcmp_{i} still pre-adds the header offset");
    }
    // …and eqseq owns it (two `add ft,6` in the byte loop).
    let q = routine_region(&asm, "ml8_eqseq");
    assert_eq!(q.matches("add\tft,6").count(), 2, "eqseq must add the header offset itself");
    // The length fields load through the K5 borrow (no broken pair).
    assert!(!asm.contains("ld\tf,(ft)"), "K5 pair back in the eq path");
}

#[test]
fn n1_string_literal_pattern_checks_the_length_field_first() {
    let src = "let pick3 (s : string) = match s with | \"abc\" -> 1 | _ -> 0\n\
               let main = fun () -> let r = pick3 \"abc\" in ()\n";
    let asm = emit_ok(src);
    let body = routine_region(&asm, "ml8_fn_pick3");
    // The step loads the value's LENGTH field ([ptr+4]) before the content
    // call, compares it with the literal's length, and branches conditionally.
    let len = idx_after(body, "add\tft,4", 0, "length field");
    let bor = idx_after(body, "exg\tft,bc", len, "length borrow load");
    let cmp = idx_after(body, "cmp\tft,bc", bor, "length cmp");
    let guard = line_at(body, next_line(body, cmp + 1));
    assert!(guard.starts_with("j/"), "length mismatch must branch conditionally: {guard:?}");
    let eqseq = idx_after(body, "jal\tml8_eqseq", cmp, "content call");
    assert!(len < bor && bor < cmp && cmp < eqseq, "length check must precede the content loop");
}

// -- M1: the extern wrapper loads FT-resident params last --------------------

#[test]
fn m1_extern_wrapper_loads_ft_resident_params_last() {
    let src = "extern combine : u16 -> u16 -> u16 -> u16\nlet main = fun () -> let c = combine 1 2 3 in ()\n";
    let asm = emit_ok(src);
    let w = idx_after(&asm, "\nml8_extern_combine:", 0, "wrapper") + 1;
    let j = idx_after(&asm, "jal\tcombine", w, "standard call");
    let body = &asm[w..j];
    // Placement: p0 → FT (resident), p1 → BC (transfer THROUGH FT), p2 → DE.
    // The FT-resident load (pick de,#1 / ld ft,de) must come AFTER the BC
    // transfer — the old declaration-order loop lost p0.
    let bc = idx_after(body, "ld\tbc,ft", 0, "p1 BC transfer");
    let ft = idx_after(body, "pick\tde,1", 0, "p0 FT-resident load");
    let de = idx_after(body, "pick\tde,3", ft, "p2 DE load");
    // M1 ordering kept: the BC transfer (which hubs through FT) precedes the
    // resident load.
    assert!(bc < ft, "the FT transfer must precede the resident load");
    // M6.1 (MAJOR-1) — this assertion is INVERTED from the M1 version's
    // `de < ft`: every `pick de,k` rewrites the WHOLE DE pair, so the DE-pair
    // load must be the LAST ring read before `jal` — nothing after it writes
    // DE, and the standard callee preserves DE (callee-saved), so the value
    // survives the call. Pre-hotfix the DE load sat in phase 0 and the
    // phase-B FT-resident pick clobbered it — the recorded 8000-vs-10000
    // defect (MAJOR-1).
    assert!(ft < de, "the DE-pair load must follow the FT-resident load (M6.1 deferral)");
    let de_line_end = de + body[de..].find('\n').expect("DE load line");
    assert!(
        !body[de_line_end..].contains("pick\tde"),
        "the deferred DE-pair load must be the last ring read before the call"
    );
    // The spilled/wide golden keeps its shape (extern_wide fixture).
    let asm2 = emit_fixture("extern_wide.ml8");
    let w2 = idx_after(&asm2, "\nml8_extern_combine:", 0, "wrapper");
    let w2 = w2 + 1 + asm2[w2 + 1..].find('\n').expect("label line");
    let j2 = idx_after(&asm2, "jal\tcombine", w2, "call");
    let body2 = &asm2[w2..j2];
    assert!(body2.trim_start().starts_with("push\thl"), "link save first");
    assert_eq!(body2.matches("push\thl").count(), 3, "link + 2 spilled words");
}

// -- M6.1 (MAJOR-1): the extern-wrapper DE/D/E placement hotfix ---------------
//
// Root cause (MAJOR-1 record): every ring read (`pick de,k`) rewrites the
// WHOLE DE pair, and the FT-resident load must stay last (M1: its T/FT writes
// clobber any later lane load) — so a DE-pair load in phase 0 and D/E-lane
// stores in phase 0 were both destroyed by the phase-B pick. The fix: the
// DE-pair load defers to the last ring read before `jal` (the standard callee
// preserves DE — callee-saved), and the D/E-lane bytes PARK in H/L (dead
// scratch inside the wrapper body) across the ring reads, restored by an
// `exg ft,hl` sandwich after phase B — the double EXG round-trips the
// FT-resident value through HL byte-exact, so no live value is ever in T/F
// while the restore's T writes run. No stack cell, flag or ring SP is
// written: the jal-time HL-stack layout stays the exact standard-ABI one.
// The runtime halves ride the xwrap witness (`mix` = the DE-pair case,
// `lanes` = the D/E-lane case).

/// The wrapper body between its label and the `jal`, for a source that
/// declares+calls exactly one extern.
fn extern_wrapper_body(asm: &str, name: &str) -> String {
    let w = idx_after(asm, &format!("\nml8_extern_{name}:"), 0, "wrapper") + 1;
    let j = idx_after(asm, &format!("jal\t{name}"), w, "standard call");
    asm[w..j].to_string()
}

#[test]
fn m61_extern_wrapper_de_pair_load_is_the_last_ring_read() {
    // mix : u16*4 + u16 result → FT / BC / DE pairs + ONE spilled word —
    // the runtime witness's DE-pair case in its recorded MAJOR-1 shape
    // (pre-fix: the phase-B pick left DE holding p0's cell — the
    // 8000-vs-10000 defect, reproduced to the digit by the xwrap run).
    let src = "extern mix : u16 -> u16 -> u16 -> u16 -> u16\n\
               let main = fun () -> let m = mix 1 2 3 4 in ()\n";
    let asm = emit_ok(src);
    let body = extern_wrapper_body(&asm, "mix");
    // The spill word pushes first (step 2 — before every phase; p3 slot 4).
    let s3 = idx_after(&body, "pick\tde,4", 0, "p3 spill read");
    // The BC transfer (phase 0, hubs through FT) still precedes the
    // FT-resident load (the M1 invariant).
    let bc = idx_after(&body, "ld\tbc,ft", s3, "p1 BC transfer");
    let ft = idx_after(&body, "pick\tde,1", bc, "p0 FT-resident load");
    // The deferred DE-pair load (slot 3) comes after phase B…
    let de = idx_after(&body, "pick\tde,3", ft, "deferred DE-pair load");
    let de_line_end = de + body[de..].find('\n').expect("DE load line");
    // …and is the LAST ring read: nothing between it and `jal`.
    assert!(s3 < bc && bc < ft && ft < de, "spill/BC/FT/DE ordering");
    assert!(
        !body[de_line_end..].contains("pick\tde"),
        "the deferred DE-pair load must be the last ring read before the call"
    );
    assert!(
        !body.contains("exg\tft,hl"),
        "a DE-pair placement excludes D/E lanes — no restore block may appear"
    );
    assert_eq!(body.matches("\tpush\thl").count(), 2, "link + 1 spill word only");
}

#[test]
fn m61_extern_wrapper_de_lanes_park_in_hl_and_restore_after_phase_b() {
    // lanes : u8*5 → all five byte lanes (T, B, C, D, E) — the runtime
    // witness's D/E-lane case.
    let src = "extern lanes : u8 -> u8 -> u8 -> u8 -> u8 -> u16\n\
               let main = fun () -> let l = lanes 1 2 3 4 5 in ()\n";
    let asm = emit_ok(src);
    let body = extern_wrapper_body(&asm, "lanes");
    // The D/E bytes PARK in H/L, each right after its own frame read — the
    // stores into D/E that phase 0 used to emit are gone (the next ring read
    // would rewrite them anyway).
    let pd = idx_after(&body, "pick\tde,4", 0, "D-lane frame read");
    let hd = idx_after(&body, "ld\th,t", pd, "D-lane park (H)");
    let pe = idx_after(&body, "pick\tde,5", hd, "E-lane frame read");
    let le = idx_after(&body, "ld\tl,t", pe, "E-lane park (L)");
    // Phase B (lane T — the only FT-resident placement here) follows the
    // parks, then the restore sandwich.
    let ft = idx_after(&body, "pick\tde,1", le, "phase-B lane-T load");
    let r1 = idx_after(&body, "exg\tft,hl", ft, "restore exg #1");
    let re = idx_after(&body, "ld\te,t", r1, "E restore — BEFORE T is reused");
    let tf = idx_after(&body, "ld\tt,f", re, "T <- the parked D byte");
    let rd = idx_after(&body, "ld\td,t", tf, "D restore");
    let r2 = idx_after(&body, "exg\tft,hl", rd, "restore exg #2");
    // Ordering: parks < phase B < restore; the D/E stores exist ONLY inside
    // the restore (after phase B — the FT-resident value is safe in the
    // sandwich's HL detour); no ring read runs inside the sandwich; and
    // `jal` follows exg #2 immediately.
    assert!(hd < le && le < ft && ft < r1, "park / phase-B / restore ordering");
    assert!(!body[pd..r1].contains("ld\td,t"), "no D store before the restore");
    assert!(!body[pd..r1].contains("ld\te,t"), "no E store before the restore");
    assert!(!body[r1..r2].contains("pick\tde"), "the restore must not ring-read");
    assert_eq!(body[r2..].trim(), "exg\tft,hl", "the call must follow the restore");
    // The park route costs NO stack ops: the HL stack carries the link only
    // (the jal-time layout stays the exact standard-ABI one).
    assert_eq!(body.matches("\tpush\thl").count(), 1, "link save only — parks ride registers");
    assert_eq!(body.matches("\texg\tft,hl").count(), 2, "exactly the restore sandwich");
}

#[test]
fn m61_extern_wrapper_d_lane_only_parks_and_restores_without_e() {
    // u8*4 → T, B, C, D — the D-lane-only shape (E is never claimed: the
    // lane claim ascends). The restore skips the E store.
    let src = "extern f4 : u8 -> u8 -> u8 -> u8 -> u16\n\
               let main = fun () -> let x = f4 1 2 3 4 in ()\n";
    let asm = emit_ok(src);
    let body = extern_wrapper_body(&asm, "f4");
    let hd = idx_after(&body, "ld\th,t", 0, "D-lane park (H)");
    let ft = idx_after(&body, "pick\tde,1", hd, "phase-B lane-T load");
    let r1 = idx_after(&body, "exg\tft,hl", ft, "restore exg #1");
    let tf = idx_after(&body, "ld\tt,f", r1, "T <- the parked D byte");
    let rd = idx_after(&body, "ld\td,t", tf, "D restore");
    let r2 = idx_after(&body, "exg\tft,hl", rd, "restore exg #2");
    assert!(hd < ft && ft < r1, "park / phase-B / restore ordering");
    assert!(
        !body.contains("ld\te,t"),
        "a D-only placement must not write E (the lane was never claimed)"
    );
    assert!(!body.contains("ld\tl,t"), "no E park without an E lane");
    assert_eq!(body[r2..].trim(), "exg\tft,hl", "the call must follow the restore");
    assert_eq!(body.matches("\tpush\thl").count(), 1, "link save only");
}

#[test]
fn m61_extern_wrapper_no_parking_or_deferral_without_de_placement() {
    // Wrappers that place nothing in DE/D/E keep the exact M4 shape — the
    // hotfix costs them nothing (the task's "only pay extra instructions for
    // wrappers needing it"): no exg sandwich, no H/L parks, no D/E stores.
    let asm = emit_fixture("extern_wide.ml8"); // combine : i32->i32->i32 — ladder + spills
    let body = extern_wrapper_body(&asm, "combine");
    assert!(!body.contains("exg"), "no restore block without D/E lanes");
    assert!(!body.contains("ld\th,t") && !body.contains("ld\tl,t"), "no parks");
    assert!(!body.contains("ld\td,t") && !body.contains("ld\te,t"), "no lane stores");
    // The plain FT+BC pair shape (no DE, no lanes) likewise.
    let src = "extern f2 : u16 -> u16 -> u16\n\
               let main = fun () -> let x = f2 1 2 in ()\n";
    let asm2 = emit_ok(src);
    let body2 = extern_wrapper_body(&asm2, "f2");
    assert!(!body2.contains("exg") && !body2.contains("ld\th,t") && !body2.contains("ld\tl,t"));
    assert!(idx_after(&body2, "ld\tbc,ft", 0, "BC transfer")
        < idx_after(&body2, "pick\tde,1", 0, "FT-resident load"),
        "the M1 ordering is untouched for the simple shape");
}

#[test]
fn m61_extern_wrapper_placement_combination_sweep() {
    // The combination audit over the placement classes the standard table can
    // produce around the hotfixed shapes: ladder+DE-pair (s1), FT-pair+D/E
    // lanes (s2), lane-T+BC-pair+D/E lanes+spill (s3), all-five-lanes+spill
    // (s4), unit+FT/BC/DE (s5), ladder+D/E lanes (s6 — the INFO-polish
    // addition: a wide FIRST param takes the FT ladder, the four u8s fill
    // B/C/D/E). Universal invariants per shape:
    //   * a D/E store (`ld d,t`/`ld e,t`) appears ONLY inside the restore
    //     sandwich — never in phase 0;
    //   * the sandwich is exactly two `exg ft,hl` with `ld t,f` then
    //     `ld d,t` between (and `ld e,t` ahead of them when the E lane is
    //     parked), no ring read inside, and `jal` right after;
    //   * wrappers without D/E lanes carry no sandwich at all, and their
    //     last ring read (the deferred DE-pair load, when placed) abuts the
    //     call;
    //   * the HL stack carries link + spill words ONLY (the park route adds
    //     no stack op).
    let cases: &[(&str, &str, usize)] = &[
        ("extern s1 : i32 -> u8 -> u8 -> u16 -> u16\nlet main = fun () -> let x = s1 1 2 3 4 in ()\n", "s1", 0),
        ("extern s2 : u16 -> u8 -> u8 -> u8 -> u8 -> u16\nlet main = fun () -> let x = s2 1 2 3 4 5 in ()\n", "s2", 0),
        ("extern s3 : u8 -> u16 -> u8 -> u8 -> u8 -> u16\nlet main = fun () -> let x = s3 1 2 3 4 5 in ()\n", "s3", 1),
        ("extern s4 : u8 -> u8 -> u8 -> u8 -> u8 -> u16 -> u16\nlet main = fun () -> let x = s4 1 2 3 4 5 6 in ()\n", "s4", 1),
        ("extern s5 : unit -> u16 -> u16 -> u16 -> u16\nlet main = fun () -> let x = s5 () 1 2 3 in ()\n", "s5", 0),
        ("extern s6 : i32 -> u8 -> u8 -> u8 -> u8 -> u16\nlet main = fun () -> let x = s6 1 2 3 4 5 in ()\n", "s6", 0),
    ];
    for (src, name, stack_words) in cases {
        let asm = emit_ok(src);
        let body = extern_wrapper_body(&asm, name);
        let has_parks = body.contains("ld\th,t") || body.contains("ld\tl,t");
        if has_parks {
            let r1 = idx_after(&body, "exg\tft,hl", 0, "restore exg #1");
            assert!(
                !body[..r1].contains("ld\td,t") && !body[..r1].contains("ld\te,t"),
                "{name}: a D/E store may appear only inside the restore sandwich"
            );
            let r2 = idx_after(&body, "exg\tft,hl", r1 + 1, "restore exg #2");
            let mid = &body[r1..r2];
            assert!(!mid.contains("pick\tde"), "{name}: no ring read inside the sandwich");
            let tf = idx_after(mid, "ld\tt,f", 0, "T <- the parked D byte");
            // The D restore must follow the T staging (the search itself
            // enforces the order — it panics otherwise).
            idx_after(mid, "ld\td,t", tf, "D restore after the T staging");
            if body.contains("ld\te,t") {
                let re = idx_after(mid, "ld\te,t", 0, "E restore");
                assert!(re < tf, "{name}: E restores before T is reused");
            }
            assert_eq!(
                body[r2..].trim(), "exg\tft,hl",
                "{name}: the call must follow the restore (lanes exclude the DE pair)"
            );
        } else {
            assert!(!body.contains("exg"), "{name}: no sandwich without D/E lanes");
            // The last ring read abuts the call — the deferred DE-pair load
            // (s1/s5 place DE; the assertion also holds for a no-DE shape).
            let mut pos = 0;
            let mut last: Option<usize> = None;
            while let Some(k) = body[pos..].find("pick\tde") {
                last = Some(pos + k);
                pos += k + 1;
            }
            if let Some(lp) = last {
                let lp_line_end = lp + body[lp..].find('\n').expect("pick line");
                assert_eq!(body[lp..].matches("pick\tde").count(), 1, "{name}: one final ring read");
                assert_eq!(
                    body[lp_line_end..].trim(), "",
                    "{name}: the final ring read (deferred DE-pair load) must abut the call"
                );
            }
        }
        assert_eq!(
            body.matches("\tpush\thl").count(), 1 + stack_words,
            "{name}: HL stack = link + {stack_words} spill word(s) — the park route adds none"
        );
    }
    // s6 — the missing combination the audit now covers: a wide FIRST param
    // (the FT ladder — which IS the phase-B shape here) + D/E lanes (the four
    // u8s fill B/C/D/E, the D/E bytes park). The universal invariants above
    // already ran on it; these pin the ladder-specific shape: the parks, the
    // ladder's single LSW commit, the restore, and the call abutting the
    // restore (no DE-pair deferral — the lanes exclude the DE pair).
    let asm = emit_ok("extern s6 : i32 -> u8 -> u8 -> u8 -> u8 -> u16\nlet main = fun () -> let x = s6 1 2 3 4 5 in ()\n");
    let body = extern_wrapper_body(&asm, "s6");
    let hd = idx_after(&body, "ld\th,t", 0, "D-lane park (H)");
    let le = idx_after(&body, "ld\tl,t", hd, "E-lane park (L)");
    let lad = idx_after(&body, "push\tft", le, "ladder LSW commit (phase B)");
    let r1 = idx_after(&body, "exg\tft,hl", lad, "restore exg #1");
    let r2 = idx_after(&body, "exg\tft,hl", r1 + 1, "restore exg #2");
    assert!(hd < le && le < lad && lad < r1, "parks / ladder / restore ordering");
    assert_eq!(body.matches("\tpush\tft").count(), 1, "the ladder commits exactly its LSW cell");
    assert_eq!(body[r2..].trim(), "exg\tft,hl", "no DE-pair deferral — the call abuts the restore");
}

#[test]
fn m1_unit_param_places_nothing_on_the_standard_side() {
    let src = "extern f : unit -> i8\nlet main = fun () -> let c = f () in ()\n";
    let asm = emit_ok(src);
    let w = idx_after(&asm, "\nml8_extern_f:", 0, "wrapper") + 1;
    let j = idx_after(&asm, "jal\tf", w, "call");
    let body = &asm[w..j];
    // A unit param carries no bits: no lane load, no stack word — the only
    // `push hl` is the internal-link save.
    assert!(!body.contains("pick"), "unit param must not load a register slot: {body:?}");
    assert_eq!(body.matches("push\thl").count(), 1, "only the link save may push HL");
}

// -- N5: the extern stub consumes its HL-stack params -------------------------

#[test]
fn n5_extern_stub_consumes_its_stack_params() {
    let stub = std::fs::read_to_string(fixture_dir().join("extern_stub.asm")).unwrap();
    // combine : i32 -> i32 -> i32 spills the SECOND i32 (two words). The
    // stub must discard exactly those two with the swap-pop idiom (RA rides
    // HL) and return through it — the wrapper's `pop hl` then restores the
    // internal link.
    let swaps = stub.matches("swap\thl").count();
    let pops = stub.matches("pop\thl").count();
    assert_eq!(swaps, 2, "two spilled words → two swap-pops");
    assert_eq!(pops, 2, "two spilled words → two pops");
    assert!(stub.contains("j\t(hl)"), "the stub returns through the link");
    // And it links with the wrapper object.
    let asm = emit_fixture("extern_wide.ml8");
    let wd = wd_path("n5_stub_link");
    let _ = std::fs::remove_dir_all(&wd);
    std::fs::create_dir_all(&wd).unwrap();
    let asm_path = wd.join("n5_stub_link.asm");
    std::fs::write(&asm_path, &asm).unwrap();
    let obj = assemble(&asm_path);
    let stub_asm = wd.join("stub.asm");
    std::fs::write(&stub_asm, &stub).unwrap();
    let stub_obj = assemble(&stub_asm);
    let _bin = link("n5_stub_link", &[obj, stub_obj]);
}

// -- N7: an undefined jump target is an EmitError, never an abort ------------

#[test]
fn n7_undefined_jump_target_is_an_error_not_a_panic() {
    use ml8::emit::buf::{AsmBuf, Jump};
    let mut b = AsmBuf::new();
    b.label("here");
    b.line(1, "\tnop");
    b.jump(Jump::J("nowhere".into()));
    let err = b.finalize().expect_err("an undefined target must be an Err");
    assert!(err.msg.contains("undefined jump target"), "{}", err.msg);
    // A defined target still fixups cleanly.
    let mut ok = AsmBuf::new();
    ok.label("t");
    ok.jump(Jump::J("t".into()));
    ok.finalize().expect("defined target");
}

// ---------------------------------------------------------------------------
// M4 review round 2 — runtime-escalation findings (surfaced by the emulator
// smoke harness, root-caused with probe programs + an instruction-faithful
// simulation of the emitted loops): one structural witness per fix.
// ---------------------------------------------------------------------------

// R2-1: ml8_drain_any is accessed as a WORD everywhere (the startup init and
// the drain sweep both store/load it 16-bit). Declaring it DS 1 made the
// startup word-store spill into the NEXT BSS cell — with no destructor
// families that cell was ml8_sp_ft, so the SP_FT entry snapshot was zeroed
// and every exit restored SP_FT=0 (kernel push fault: "Stack Overflow").

#[test]
fn r2_drain_any_is_word_sized() {
    let asm = emit_fixture("tuple.ml8");
    assert!(
        asm.contains("ml8_drain_any:\tDS\t2"),
        "drain_any must be DS 2 — the startup/drain code accesses it as a word"
    );
}

// R2-2: the 32-bit divider's shift-bit park must clear F before stowing FT.
// CMP leaves its flags in F, and store_ft_slot parks the whole FT, so the
// bit landed as 0x02xx and `r += bit` polluted r with 512 on every zero-bit
// iteration — every 32-bit div/mod result came out garbage on the emulator.

#[test]
fn r2_udiv32_bit_park_clears_flags() {
    let asm = emit_fixture("arith.ml8");
    let region = routine_region(&asm, "ml8_udiv32");
    let and_idx = idx_after(region, "and\tt,$80", 0, "bit extraction");
    let f_idx = idx_after(region, "ld\tf,$00", and_idx, "F clear");
    let stow_idx = idx_after(region, "stow\tde,6", f_idx, "bit park");
    assert!(
        f_idx < stow_idx,
        "the ld f,$00 must sit between the extraction branch and the park"
    );
}

// R2-3: both quotient paths of the 16-bit core must shift q — a skip still
// shifts the 0 bit into place. The old shape shifted q only inside the
// subtract branch, compressing the quotient bits together (42/7 returned 3,
// 300/7 returned 7 — reproduced by simulating the emitted loop line for
// line before the fix).

#[test]
fn r2_udiv16_shifts_q_on_every_iteration() {
    let asm = emit_fixture("trap_div.ml8");
    let region = routine_region(&asm, "ml8_udiv16");
    // slot 2 (q) is stored once by the prologue init and once per loop path
    // (subtract: `(q<<1)|1`; skip: `q<<1`).
    let q_stows = region.lines().filter(|l| l.trim() == "stow\tde,2").count();
    assert!(
        q_stows >= 3,
        "expected prologue init + subtract-path + skip-path q stores, got {}",
        q_stows
    );
}

// R2-4: the 32-bit core's q update must shift the PAIR with the LSW→MSW
// carry (shl32_slot(2,3)) on BOTH paths — the old hand-rolled two-word
// shift dropped the carry (wrong whenever an intermediate quotient straddled
// 16 bits) and the skip path did not shift at all.

#[test]
fn r2_udiv32_q_pair_shift_carries() {
    let asm = emit_fixture("arith.ml8");
    let region = routine_region(&asm, "ml8_udiv32");
    // shl32_slot(2, 3) opens with `pick de,3 / ld ft,de / rs ft,15` (the
    // carry extraction); once per q-update path → exactly twice.
    let pat = "pick\tde,3\n\tld\tft,de\n\trs\tft,15";
    let n = region.matches(pat).count();
    assert_eq!(n, 2, "expected the carry-correct q shift on both paths, got {}", n);
}

// R2-5: a conversion of a slot-resident 32-bit source must read the pair's
// LSW cell (the frame invariant: MSW at s, LSW at s+1). Operand cannot tell
// a parked pair from a single word (K10b), so emit_convert re-wraps from the
// type-driven cell count; without it convert_seq treated the pair base as
// one cell, parked a single word and read the stale neighbour (every
// i32→u16 of a parameter printed garbage — `mark 81` emitted NUL).

#[test]
fn r2_convert_of_slot_pair_reads_lsw() {
    let src = "\
let emit c = let r = raw.syscall 6 c 0 0 in ()
let mark c = emit (i32_to_u16 c)
let main = fun () -> let _z = mark 81 in ()
";
    let asm = emit_ok(src);
    let region = routine_region(&asm, "ml8_fn_mark");
    // The prologue pushes exactly local_cells cells (hl save optional); the
    // param area starts above them: MSW at P+1, LSW at P+2.
    let p = region
        .lines()
        .take_while(|l| {
            let t = l.trim();
            t == "push\thl" || t == "push\tde"
        })
        .count() as u16;
    assert!(p >= 1, "mark's prologue must push its local cells");
    let first_pick = idx_after(region, "pick\tde,", p as usize, "first body pick");
    let line = line_at(&region, first_pick);
    let got: u16 = line
        .trim()
        .strip_prefix("pick\tde,")
        .and_then(|r| r.trim().parse().ok())
        .unwrap_or_else(|| panic!("expected `pick de,N`, got {line:?}"));
    assert_eq!(
        got,
        p + 2,
        "the i32→u16 conversion must read the param pair's LSW (P+2), got slot {got} (P={p})"
    );
}

// R2-6: the guarded drain call CLOBBERS BC (the sweep threads every worklist
// head through it), so the release entry must reload `bc,ml8_draining` before
// clearing the flag. The old post-jal `ld (bc),t` wrote to whatever BC held
// at return (&ml8_drain_any), leaving ml8_draining stuck at 1 — every later
// release then skipped its drain and dead blocks piled up uncollected.

#[test]
fn r2_release_reloads_bc_after_drain_call() {
    let asm = emit_fixture("tuple.ml8");
    let mut rest = &asm[..];
    let mut sites = 0;
    while let Some(k) = rest.find("jal\tml8_drain") {
        sites += 1;
        let after = &rest[k + "jal\tml8_drain".len()..];
        let reload = idx_after(after, "ld\tbc,ml8_draining", 0, "BC reload");
        if let Some(c) = after.find("ld\t(bc),t") {
            assert!(
                reload < c,
                "the flag clear must follow the BC reload (BC is clobbered by the sweep)"
            );
        }
        rest = after;
    }
    assert!(sites >= 1, "no guarded-drain site found — fixture wrong for this witness");
}

// R2-7: the startup heap-wrap check (`cmp ft,bc`) leaves the CMP flags in F,
// and the very next store writes the whole FT — so the base word must be
// re-materialised (`ld ft,ml8_heap`) after the branch. The old shape
// initialised heap_base to (flags<<8)|base_lo on EVERY startup (observed on
// the emulator: base high byte 0x40 → 0x0D = the V|N|C of the wrap-check
// compare; caught by polling the control cells instruction-by-instruction).

#[test]
fn r2_startup_base_store_reloads_after_wrap_cmp() {
    let asm = emit_fixture("globals.ml8");
    let s = idx_after(&asm, "ml8_start:", 0, "startup");
    let e = idx_after(&asm, "jal\tml8_init_run", s, "init call");
    let start = &asm[s..e];
    let cmp = idx_after(start, "cmp\tft,bc", 0, "wrap-check cmp");
    let reload = idx_after(start, "ld\tft,ml8_heap", cmp, "FT reload after the cmp");
    let bstore = idx_after(start, "ld\tde,ml8_heap_base", reload, "base store");
    assert!(
        reload < bstore,
        "heap_base must be re-materialised after the wrap-check CMP clobbers F"
    );
}

// R2-8: TST is a CMP against zero and CMP leaves its flags in F — the drain
// pop's zero test used to destroy the high byte of the block pointer before
// `exg ft,de` moved it into DE, so every popped block became (flags<<8)|lo,
// the sweep chased garbage links through $0028-ish padding and never
// terminated (single-stepped on the emulator: FT 0x4028 -> 0x0028 across
// the `tst ft`). The block must be RELOADED from the not-yet-advanced head
// after the test.

#[test]
fn r2_drain_pop_reloads_block_after_tst() {
    let asm = emit_fixture("list_cells.ml8");
    let region = routine_region(&asm, "ml8_drain");
    let tst = idx_after(region, "tst\tft", 0, "pop's zero test");
    let jeq = idx_after(region, "j/eq", tst, "empty-head branch");
    let reload = idx_after(region, "ld\tft,(bc)", jeq, "block reload after the test");
    let exg = idx_after(region, "exg\tft,de", reload, "DE = block");
    assert!(
        tst < jeq && jeq < reload && reload < exg,
        "the drain pop must reload the block word after the flag-clobbering tst"
    );
}

// R2-9: the width-1/2 scalar equality tail must return TRUE on equal —
// `ld t,$00 / j/NE skip / ld t,$01` — the old tail jumped ON eq with T=0
// and fell through to T=1 on mismatch, inverting every i8/i16/char/bool
// comparison (`(ln = 3)` came out false while ln was provably 3; M4
// runtime escalation). Width 4 has its own (correct) two-word form.

#[test]
fn r2_scalar_eq_tail_is_not_inverted() {
    let src = "\
let main = fun () ->
    let x : i8 = 7 in
    let y : i8 = 3 in
    let a = if x = y then 1 else 0 in
    let b = if x = x then 1 else 0 in
    ()
";
    let asm = emit_ok(src);
    // The byte-compare form: cmp t,c, then the bool tail.
    let cmp = idx_after(&asm, "cmp\tt,c", 0, "byte compare");
    let zero = idx_after(&asm, "ld\tt,$00", cmp, "T=0 default");
    let branch = idx_after(&asm, "j/ne", zero, "skip-on-NE branch");
    let one = idx_after(&asm, "ld\tt,$01", branch, "T=1 on the fall-through (equal) path");
    assert!(zero < branch && branch < one,
        "the eq tail must set T=1 on the fall-through and skip it on NE");
}

// R2-10: ml8_eqseq's side-B address computation must not ride BC — the old
// `ld bc,ft` (BC = i) clobbered C, which carries byte_a down from side A,
// so every comparison tested byte_b against the loop counter: ("abc" =
// "abc") came out false and only "" = "" (which never reaches the byte
// loop) compared equal. M4 runtime escalation; reproduced on the emulator
// and by a step-level trace of the byte loop.

#[test]
fn r2_eqseq_side_b_does_not_clobber_byte_a() {
    let src = "\
let main = fun () -> let b = (\"abc\" = \"abd\") in ()
";
    let asm = emit_ok(src);
    let region = routine_region(&asm, "ml8_eqseq");
    let park = idx_after(region, "ld\tc,t", 0, "side A parks byte_a in C");
    let cmp = idx_after(region, "cmp\tt,c", park, "the byte compare");
    let between = &region[park..cmp];
    assert!(
        !between.contains("ld\tbc,ft"),
        "side B must not reload BC between parking C and the compare (it clobbers byte_a)"
    );
    assert!(region.contains("add\tft,de"), "side B's address must ride DE");
}

// R2-11: ml8_ordstr (string domain Ord) — three defects of the same family:
// the side-B BC reload clobbering C, NO equal-continue path (every compare
// decided on the first byte pair), and inverted polarities in the byte
// result and the length tiebreak (flags are those of byte_b − byte_a /
// lb − la). The witnesses pin the DE-riding side B and the loop-back.

#[test]
fn r2_ordstr_keeps_byte_a_and_continues_on_equal() {
    let asm = emit_fixture("strings_cmp.ml8");
    let region = routine_region(&asm, "ml8_ordstr");
    assert!(region.contains("add\tft,de"), "the byte-b address must ride DE");
    // (M5 review C-2 note: the anchor is side A's full park sequence —
    // the min-phase length dance also ends in `ld c,t`, so a bare first-
    // `ld c,t` anchor would land in the wrong block.)
    let park = idx_after(region, "add\tft,bc\n\tld\tt,(ft)\n\tld\tc,t", 0, "side A parks byte_a in C");
    let cmp = idx_after(region, "cmp\tt,c", park, "the byte compare");
    let between = &region[park..cmp];
    assert!(
        !between.contains("ld\tbc,ft"),
        "no BC reload between parking C and the compare"
    );
    // An equal-continue path must exist: after the compare, i is bumped and
    // the loop re-entered (the old shape terminated on the first pair).
    let bump = idx_after(region, "pick\tde,1", cmp, "post-compare i bump");
    assert!(bump < region.len(), "equal bytes must advance i and continue");
}

// ---------------------------------------------------------------------------
// M5 witnesses — runtime/codegen fixes found by the stdlib hardware battery
// (see IMPLEMENTATION-PLAN.md M5 record). Each pins the emitted shape that
// the fix produced, so a regression re-fails the suite without an emulator.
// ---------------------------------------------------------------------------

#[test]
fn m5_r1_signed_widen_sign_fills_via_rsa() {
    // Signed 16→32 widening used to replicate the sign of the source's HIGH
    // BYTE (`ld t,f` / `ext`), which is only correct for i8 sources: -1000
    // ($FC18) converted to $FFFCFC18 instead of $FFFFFC18. The MSW is now
    // filled with the VALUE's sign bit via `rsa ft,15`.
    let asm = emit_ok("let main = fun () -> Print.i32 (i16_to_i32 (-1000))");
    let region = routine_region(&asm, "ml8_fn_main");
    idx_after(region, "rsa", 0, "the RSA sign-fill");
    idx_after(region, "ft,15", 0, "shift count 15");
    assert!(
        !region.contains("ld\tt,f"),
        "the old high-byte sign idiom must be gone"
    );
}

#[test]
fn m5_r2_width4_sub_borrow_check_loads_bc_first() {
    // The 32-bit sub borrow test compares the ORIGINAL low words
    // (ll <u rl). load_slot_bc routes through the FT hub, so it CLOBBERS FT:
    // BC must be staged before the FT operand. The old FT-first order made
    // the compare degenerate to rl vs rl (always geu → borrow never taken):
    // `0 - 1` computed 65535 instead of -1.
    let asm = emit_ok("let main = fun () -> Print.i32 (0 - (1 : i32))");
    let region = routine_region(&asm, "ml8_fn_main");
    let lines: Vec<&str> = region.split('\n').collect();
    let mut found = false;
    for i in 3..lines.len() {
        if lines[i] != "\tcmp\tft,bc" { continue; }
        let next = lines.get(i + 1).copied().unwrap_or("");
        if !next.starts_with("\tj/geu") { continue; }
        // Fixed shape: ld bc,ft / pick de,X / ld ft,de / cmp ft,bc / j/geu
        if lines[i - 1] == "\tld\tft,de"
            && lines[i - 2].starts_with("\tpick\tde,")
            && lines[i - 3] == "\tld\tbc,ft"
        {
            found = true;
            break;
        }
    }
    assert!(found, "the BC-first borrow-check shape is not present");
}

#[test]
fn m5_r3_width4_add_carry_check_loads_bc_first() {
    // Same hazard as the sub borrow check, on the ADD carry path: the
    // wrapped LSW result (FT) must be staged LAST, after the ll operand's
    // BC trampoline — otherwise the carry test compares ll against itself
    // and every width-4 add silently drops its carry.
    let asm = emit_ok("let main = fun () -> Print.u32 ((4294967295 : u32) + (1 : u32))");
    let region = routine_region(&asm, "ml8_fn_main");
    let lines: Vec<&str> = region.split('\n').collect();
    let mut found = false;
    for i in 3..lines.len() {
        if lines[i] != "\tcmp\tft,bc" { continue; }
        let next = lines.get(i + 1).copied().unwrap_or("");
        if !next.starts_with("\tj/geu") { continue; }
        if lines[i - 1] == "\tld\tft,de"
            && lines[i - 2].starts_with("\tpick\tde,")
            && lines[i - 3] == "\tld\tbc,ft"
        {
            found = true;
            break;
        }
    }
    assert!(found, "the BC-first carry-check shape is not present");
}

#[test]
fn m5_r4_eq_list_head_bytes_park_zero_extended() {
    // The list-equality spine plan reads both head fields before comparing.
    // A byte field read leaves the value in T while FT still holds the field
    // ADDRESS; parking it without clearing F would stage the address — every
    // same-shape pair compared equal. Each head read must park with
    // `ld f,$00` first (byte-park hygiene).
    let asm = emit_ok(
        "let main = fun () -> Print.char (if ([1; 2; 3] : list i8) = [1; 2; 4] then 'Y' else 'N')",
    );
    let region = routine_region(&asm, "ml8_eq_list_i8");
    let parks = region.matches("ld\tf,$00").count();
    assert!(parks >= 2, "both head reads must park zero-extended (found {parks})");
}

#[test]
fn m5_r5_primitive_routine_emitted_for_stdlib_use() {
    // `String.get` lowers through the __ml8_string_get_byte primitive; its
    // hand-written routine must appear in the emitted program.
    let asm = emit_ok(
        "let main = fun () -> Print.char (match String.get \"ab\" 0 with | Some c -> c | None -> 'z')",
    );
    assert!(
        asm.contains("__ml8_string_get_byte"),
        "the string-get-byte primitive routine must be emitted"
    );
}

#[test]
fn m5_r6_heap_lives_in_bss_s() {
    // File/Dir structs and every heap block are ≥ $4000 (the kernel-invisible
    // rule): the heap section must sit inside BSS_S, which the hc8s small
    // model places in the shared $4000+ pool.
    let asm = emit_ok("let main = fun () -> Print.u16 (Bytes.length (Bytes.create 4))");
    let bss = idx_after(&asm, "SECTION\t\"Bss\",BSS_S", 0, "the BSS_S section");
    let heap = idx_after(&asm, "\nml8_heap:", bss, "ml8_heap after the BSS_S marker");
    assert!(heap > bss, "ml8_heap must be inside BSS_S");
}

#[test]
fn m5_r7_mul32_cross_terms_land_in_the_high_word() {
    // ml8_mul32 composed the partial products at the WRONG weight: with
    // p = a_l*b_l (p_hi:p_lo) and q = a_l*b_m + a_m*b_l it computed
    // res_lo = p_lo + q and res_hi = p_hi + carry(low add) — the cross terms
    // entered at weight 1 instead of 2^16. Every product with a nonzero
    // cross term was wrong: `1 * 65536` yielded 1, `2 * 65536` yielded 2,
    // and File._read32 decoded a 70,000-byte file's Length as 4,465
    // (misdiagnosed initially as a kernel fat32 defect — retracted; see the
    // M5 record in IMPLEMENTATION-PLAN.md). Fixed composition mod 2^32:
    // res_lo = p_lo (no add, no carry), res_hi = p_hi + q (wrapping); the
    // ladder returns LSW = p_lo@2 and MSW = res_hi@7. End-to-end witness:
    // the m5f70k smoke probe (File.read 5000 on a 70,000-byte file).
    let asm = emit_ok("let main = fun () -> Print.u32 ((1 : u32) * 16777216)");
    let region = routine_region(&asm, "ml8_mul32");
    // The old low-word carry test (cmp ft,bc after the res_lo add) must be
    // gone — and with it the computed res_lo slot: the low word is p_lo
    // itself, so slot 6 is never written.
    assert!(
        !region.contains("cmp\tft,bc"),
        "the low-word carry test must be gone (the cross terms no longer touch the low word)"
    );
    assert!(
        !region.contains("stow\tde,6"),
        "res_lo must not be materialised — the ladder's LSW is p_lo@2"
    );
    // res_hi = p_hi@1 + q@5 (wrapping): q staged in BC, then added to p_hi.
    idx_after(
        region,
        "\tpick\tde,5\n\tld\tft,de\n\tld\tbc,ft\n\tpick\tde,1\n\tld\tft,de\n\tadd\tft,bc",
        0,
        "the high-word composition (q added to p_hi, not to p_lo)",
    );
    // The return ladder: LSW = p_lo@2 pushed, MSW = res_hi@7 loaded last.
    idx_after(
        region,
        "\tpick\tde,2\n\tld\tft,de\n\tpush\tft\n\tpick\tde,7\n\tld\tft,de",
        0,
        "the return ladder (LSW = p_lo@2, MSW = res_hi@7)",
    );
}

// ---------------------------------------------------------------------------
// M5 review round (2026-12-18) — the CMP/TST-writes-F hazard class.
//
// Only `cmp`/`tst` write the condition codes, and they write them into F —
// the HIGH HALF of FT. Any 16-bit FT value (data or pointer) held across a
// cmp/tst is therefore corrupted unless FT is reloaded first. The M5 review
// found five live instances (drain's closure dispatch, ordstr's two length
// compares + l_b_lt store, ml8_retain, the release entry, the list spine
// loop); the fixes reload before every post-test FT-value use. The witnesses
// below pin each fixed shape; the lint pins the CLASS: no emitted program
// may read FT's value after a cmp/tst without an intervening FT rewrite.
// ---------------------------------------------------------------------------

/// Lint classification of one emitted line.
#[derive(Clone, Copy, PartialEq)]
enum Lk {
    /// `cmp`/`tst` — writes F: FT's high byte becomes flags. `reads_ft`
    /// records whether the operand ALSO reads FT (only then a hazard).
    CmpTst,
    /// Full FT write from a fresh source (`ld ft,*`, `pick ft,*`, `pop ft`,
    /// `ext`).
    FtWrite,
    /// `ld f,*` — the emitter's explicit sanitise-before-park idiom (r2
    /// udiv32 bit park, m5_r4 byte-field park): F becomes a known constant,
    /// so a subsequent FT park is deliberate. Approximation, documented.
    LdF,
    /// Reads FT and writes it (`exg ft,X`, `add ft,*`, `sub ft,*`, …).
    FtRw,
    /// Reads FT's value without writing it (`ld bc,ft`, `ld (de),ft`,
    /// `ld t,(ft)` — FT-as-pointer, `stow ft,k`, …).
    FtRead,
    /// T-only write (`ld t,*`, `sub t,*`, …) — the low byte is fresh, the
    /// high byte stays whatever it was. The emitter's byte-class staging
    /// (brief §3.6: 8-bit values live in the low byte): a store/park after
    /// one is the documented byte-park idiom, not a pollution hazard.
    TWrite,
    /// T-only write whose source READS FT (`ld t,(ft)`, …) — hazard-checked
    /// as a read, then marks the low byte fresh.
    TFtRead,
    /// `push ft` — the LCR-epilogue park: restored by the paired `pop ft`
    /// before any consumer sees it. Documented non-hazard.
    ParkFt,
    /// `jal` — the callee writes FT (the return contract); the caller's
    /// post-call FT discipline is fresh.
    Call,
    /// Control transfer.
    Ctrl,
    /// Anything else (directives, data, …).
    Other,
}

/// The CMP/TST-writes-F hazard scanner (M5 review M-1, class level).
///
/// Models the emitted text as a small CFG and computes a fixpoint of
/// "(FT's high byte is flag-derived AND no fresh T-write since) per line:
///
/// - `cmp`/`tst` (any operand) set the polluted state — every one writes F.
///   A cmp/tst is a HAZARD only when its operand reads FT (`cmp ft,*`,
///   `tst ft`): 8-bit operands (T/E/…) and other pairs survive a cmp/tst
///   untouched, so `cmp t,$00` after `tst ft` is sound.
/// - Full FT writes (`ld ft,*`, `pick ft,*`, `pop ft`, `ext`, `ld f,*` —
///   the sanitise-before-park idiom) and `jal` (the callee's return
///   contract rewrites FT) clear it.
/// - T-only writes (`ld t,*`, `sub t,*`, …) keep the pollution but mark
///   the low byte fresh: the emitter's byte-class staging parks a fresh
///   byte with a deliberately-garbage high byte (brief §3.6), so a
///   store/park after one is the documented idiom, not a hazard.
/// - FT-value consumption while polluted-without-fresh-T is a hazard:
///   `ld X,ft`, FT stores (`ld (de),ft`, the store_ft_slot exg sandwich —
///   that is how the old C-2 shape parked a flags-polluted word), FT
///   arithmetic, `(ft`-addressed accesses, `stow ft,k`, and a further
///   `cmp ft,*`/`tst ft` (the old C-1 chain shape compared a polluted FT
///   against every later code label).
/// - Control flow: `j L` targets {L}; `j/cc L` targets {L, fallthrough};
///   the far-jump trampoline (`j/!cc .LtrN` / `ld bc,X` / `j (bc)`) is
///   covered by the generic rules (`j (bc)` after `ld bc,X` targets X).
///   Labels are join points — entry state = OR over incoming edges, which
///   is what catches the old ordstr C-2 (the polluted store sits BEHIND a
///   conditional target, past a linear-scan repair on the other branch).
///   Edges into an `ml8_*` routine label carry the CLEAN state (a routine
///   entry re-establishes register discipline — the trap path reached
///   through a trampoline starts fresh). Loops converge by iteration to
///   the fixpoint (capped and asserted).
///
/// Documented approximations: the state pair is OR-ed at joins (lenient);
/// `exg` does not propagate pollution to the partner register (the idiom
/// leaves the partner dead or re-staged); lines unreachable from the entry
/// are not analysed; this is a regression guard calibrated on the
/// emitter's idioms, not a verifier.
///
/// Scope note (M5.1, F-1): the lint stays FT-POLLUTION-only. The stale-T
/// hazard class it does NOT cover — a compare chain reading T across a
/// `jal` without a reload (the F-1 tag-dispatch destructor shape) — is
/// indistinguishable here from the legitimate post-call consumption of a
/// call result (`emit_plan_compare` parks its bool in T and the eq chains
/// compare it with `cmp t,$00`): modelling post-call T as stale would flag
/// every one of those. That class is guarded structurally instead, by
/// `m51_r1_tagdispatch_chain_exits_after_a_matched_arm` /
/// `m51_r2_phantom_arm_tag_one_is_unreachable_after_the_arm_zero_call`.
fn lint_ft_clobbers(asm: &str) -> Vec<String> {
    // ---- classify every line -------------------------------------------
    #[derive(Clone)]
    struct Ins {
        kind: Lk,
        reads_ft: bool, // cmp/tst: does the operand read FT?
        target: Option<String>, // jump target label (Ctrl lines)
        text: String,
    }
    let mut ins: Vec<Ins> = Vec::new();
    for raw in asm.lines() {
        let t = raw.trim();
        if t.is_empty() || t.starts_with(';') {
            ins.push(Ins { kind: Lk::Other, reads_ft: false, target: None, text: t.to_string() });
            continue;
        }
        if t.ends_with(':') && !t.contains(char::is_whitespace) {
            // label definition line (`name:` — any prefix: `ml8_fn_*`,
            // `.Le12`, `.Ltr3`, local names…)
            let name = t.trim_end_matches(':').to_string();
            ins.push(Ins { kind: Lk::Other, reads_ft: false, target: Some(name), text: t.to_string() });
            continue;
        }
        let toks: Vec<&str> = t.split_whitespace().collect();
        let m = toks[0];
        let ops: Vec<String> = toks[1..].iter().map(|s| s.to_string()).collect();
        let op1 = ops.first().map(|s| s.as_str()).unwrap_or("");
        let kind;
        let reads_ft = false;
        if m == "cmp" || m == "tst" {
            kind = Lk::CmpTst;
            let reads = ops.iter().any(|o| o.split(',').any(|p| p == "ft"));
            ins.push(Ins { kind, reads_ft: reads, target: None, text: t.to_string() });
            continue;
        } else if m == "ext" {
            kind = Lk::FtWrite; // sign/zero-extend T into FT — a full write
        } else if m == "ld" && !ops.is_empty() {
            let (dst, src) = match op1.split_once(',') {
                Some((d, s)) => (d.to_string(), s.to_string()),
                None => (op1.to_string(), String::new()),
            };
            if dst == "ft" {
                kind = Lk::FtWrite;
            } else if dst == "f" {
                kind = Lk::LdF;
            } else if dst == "t" {
                kind = if src.contains("(ft") { Lk::TFtRead } else { Lk::TWrite };
            } else if src == "ft" || dst.contains("(ft") || src.contains("(ft") {
                kind = Lk::FtRead;
            } else {
                kind = Lk::Other;
            }
        } else if matches!(m, "add" | "sub" | "and" | "or" | "xor" | "rs" | "ls" | "rsa" | "neg") {
            // operands ride as one token ("t,$01", "ft,bc") — split them
            let reg = op1.split(',').next().unwrap_or("");
            kind = if reg == "ft" {
                Lk::FtRw
            } else if reg == "t" {
                Lk::TWrite
            } else {
                Lk::Other
            };
        } else if m == "exg" && ops.iter().any(|o| o.split(',').any(|p| p == "ft")) {
            kind = Lk::FtRw;
        } else if m == "push" && op1 == "ft" {
            kind = Lk::ParkFt;
        } else if m == "pop" && op1 == "ft" {
            kind = Lk::FtWrite;
        } else if m == "pick" && op1.starts_with("ft") {
            kind = Lk::FtWrite;
        } else if m == "stow" && op1.starts_with("ft") {
            kind = Lk::FtRead;
        } else if m == "jal" {
            kind = Lk::Call;
        } else if m == "j" || m.starts_with("j/") {
            kind = Lk::Ctrl;
        } else {
            kind = Lk::Other;
        }
        let tgt = if kind == Lk::Ctrl {
            ops.last().map(|s| s.trim_end_matches(':').to_string())
        } else {
            None
        };
        ins.push(Ins { kind, reads_ft, target: tgt, text: t.to_string() });
    }
    let n = ins.len();
    // ---- label table -----------------------------------------------------
    let mut label_at: std::collections::HashMap<String, usize> = std::collections::HashMap::new();
    for (i, l) in ins.iter().enumerate() {
        if l.text.ends_with(':') && !l.text.contains(char::is_whitespace) {
            if let Some(name) = &l.target {
                label_at.entry(name.clone()).or_insert(i);
            }
        }
    }
    // ---- successors: (target line, resets-to-clean) ------------------------
    let mut succ: Vec<Vec<(usize, bool)>> = vec![Vec::new(); n];
    for i in 0..n {
        let l = &ins[i];
        let fallthrough = || -> Vec<(usize, bool)> {
            if i + 1 < n { vec![(i + 1, false)] } else { Vec::new() }
        };
        if l.text.is_empty() || l.text.starts_with(';') || l.text.ends_with(':') {
            succ[i] = fallthrough();
            continue;
        }
        match l.kind {
            Lk::Ctrl => {
                let t = l.target.clone().unwrap_or_default();
                if t == "(bc)" || t.starts_with("(bc") {
                    // indirect through BC: the trampoline's `ld bc,X`
                    let mut j = i as isize - 1;
                    while j >= 0 {
                        let pt = ins[j as usize].text.as_str();
                        if pt.starts_with("ld\tbc,") || pt.starts_with("ld bc,") {
                            let lbl = pt.trim_start_matches("ld\tbc,").trim_start_matches("ld bc,");
                            if let Some(&ti) = label_at.get(lbl) {
                                succ[i].push((ti, lbl.starts_with("ml8_")));
                            }
                            break;
                        }
                        if pt.ends_with(':') || pt.starts_with('j') || pt.starts_with("jal") {
                            break;
                        }
                        j -= 1;
                    }
                } else if t.starts_with('(') {
                    // return / indirect-unknown: no successors (region end)
                } else if let Some(&ti) = label_at.get(&t) {
                    succ[i].push((ti, t.starts_with("ml8_")));
                    if l.text.starts_with("j/") {
                        succ[i].extend(fallthrough()); // conditional: also falls through
                    }
                }
            }
            _ => {
                // jal and everything else falls through
                succ[i] = fallthrough();
            }
        }
    }
    // ---- fixpoint over (polluted, fresh-T) states ----------------------------
    // polluted = FT's high byte is flag-derived; fresh = the low byte was
    // written since. A consumption hazard needs polluted && !fresh.
    let mut e_p = vec![false; n];
    let mut e_f = vec![false; n];
    let mut x_p = vec![false; n];
    let mut x_f = vec![false; n];
    let mut converged = false;
    for _pass in 0..=n {
        let mut changed = false;
        for i in 0..n {
            let mut p = false;
            let mut f = false;
            for (pl, ss) in succ.iter().enumerate() {
                for &(ti, reset) in ss {
                    if ti != i {
                        continue;
                    }
                    if reset {
                        continue; // ml8_* entry: clean discipline
                    }
                    if x_p[pl] {
                        p = true;
                    }
                    if x_f[pl] {
                        f = true;
                    }
                }
            }
            if i == 0 {
                p = false;
                f = false;
            }
            if p != e_p[i] {
                e_p[i] = p;
                changed = true;
            }
            if f != e_f[i] {
                e_f[i] = f;
                changed = true;
            }
            let (xp, xf) = match ins[i].kind {
                // CMP/TST write F but NOT T — a fresh low byte survives the
                // test (the emitter's byte-park convention, brief §3.6).
                Lk::CmpTst => (true, e_f[i]),
                // The callee's return contract rewrites FT — post-call the
                // value is fresh (a unit call's dead FT read is the
                // caller-saved class, out of this lint's scope).
                Lk::Call => (false, true),
                Lk::FtWrite | Lk::LdF | Lk::FtRw => (false, false),
                Lk::TWrite | Lk::TFtRead => (e_p[i], true),
                Lk::FtRead | Lk::ParkFt | Lk::Other | Lk::Ctrl => (e_p[i], e_f[i]),
            };
            if xp != x_p[i] {
                x_p[i] = xp;
                changed = true;
            }
            if xf != x_f[i] {
                x_f[i] = xf;
                changed = true;
            }
        }
        if !changed {
            converged = true;
            break;
        }
    }
    assert!(converged, "lint fixpoint did not converge");
    // ---- report hazards from the stable states ------------------------------
    let mut hazards: Vec<String> = Vec::new();
    for i in 0..n {
        if !(e_p[i] && !e_f[i]) {
            continue;
        }
        let hit = match ins[i].kind {
            Lk::CmpTst => ins[i].reads_ft,
            Lk::FtRw | Lk::FtRead | Lk::TFtRead => true,
            _ => false,
        };
        if hit {
            hazards.push(format!("line {}: {} (FT read while its high byte is flag-derived)", i + 1, ins[i].text));
        }
    }
    hazards
}

/// Synthetic pre-fix shapes: each MUST be flagged by the lint. These are the
/// five M5-review defect shapes, minimised to their hazard core.
#[test]
fn m5_lint_flags_the_pre_fix_shapes() {
    let shapes: &[(&str, &str)] = &[
        // C-1: the drain dispatch chain — one code load, then a cmp per
        // entry: every cmp after the first reads the polluted FT.
        ("c1-drain-chain",
         "\tpush\tde\n\tld\tft,de\n\tadd\tft,4\n\texg\tft,bc\n\tld\tt,(bc+)\n\tld\tf,(bc+)\n\tdisp:\n\tld\tbc,code_a\n\tcmp\tft,bc\n\tj/ne\t nxt1\n\tjal\tdtor_a\n\tj\tdisp_end\n nxt1:\n\tld\tbc,code_b\n\tcmp\tft,bc\n\tj/ne\tdisp_end\n\tjal\tdtor_b\ndisp_end:\n\tnop\n"),
        // C-2: ordstr's l_b_lt — the CMP pollutes F, the branch target
        // stores FT straight into the min slot (the la path repairs FT
        // linearly; the join keeps the pollution).
        ("c2-ordstr-store",
         "\tpick\tde,3\n\tld\tft,de\n\tadd\tft,4\n\texg\tft,bc\n\tld\tt,(bc+)\n\tld\tf,(bc+)\n\tld\tbc,ft\n\tpick\tde,4\n\tld\tft,de\n\tadd\tft,4\n\texg\tft,bc\n\tld\tt,(bc+)\n\tld\tf,(bc+)\n\tcmp\tft,bc\n\tj/ltu\tblt\n\tld\tft,bc\n\texg\tft,de\n\tstow\tde,2\n\texg\tft,de\n\tj\thave\nblt:\n\texg\tft,de\n\tstow\tde,2\n\texg\tft,de\nhave:\n\tld\tft,$0000\n"),
        // M-1: ml8_retain — tst then add without a reload.
        ("m1-retain",
         "\tpick\tde,1\n\tld\tft,(de)\n\ttst\tft\n\tj/eq\tepi\n\tadd\tft,1\n\tld\t(de),ft\nepi:\n\tpop\tde\n\tj\t(hl)\n"),
        // M-1: the release entry — sub after tst, and the store label
        // reached with a polluted FT.
        ("m1-release-entry",
         "\tpick\tde,3\n\tld\tft,(de)\n\ttst\tft\n\tj/eq\tepi\n\tsub\tft,1\n\ttst\tft\n\tj/ne\tstore\n\tld\tbc,wl\n\tld\tft,(bc)\n\tld\t(de),ft\n\texg\tft,de\n\tld\t(bc),ft\n\tj\tepi\nstore:\n\tld\t(de),ft\nepi:\n\tpop\tde\n\tpop\tde\n\tpop\tde\n\tj\t(hl)\n"),
        // M-1: the list spine loop — cmp against 1 with a polluted FT.
        ("m1-spine-loop",
         "\tpick\tde,2\n\tld\tft,(de)\n\ttst\tft\n\tj/eq\tcase0\n\tld\tbc,$0001\n\tcmp\tft,bc\n\tj/ne\tcase2\n\tnop\n case2:\n\tnop\n case0:\n\tnop\n"),
    ];
    for (name, src) in shapes {
        let h = lint_ft_clobbers(src);
        assert!(
            !h.is_empty(),
            "{name}: the lint must flag the pre-fix shape (it silently regressed)"
        );
    }
    // And the fixed shapes of the same cores must be clean.
    let fixed: &[(&str, &str)] = &[
        ("c1-fixed",
         "\tpush\tde\n\tdisp:\n\tld\tft,de\n\tadd\tft,4\n\texg\tft,bc\n\tld\tt,(bc+)\n\tld\tf,(bc+)\n\tld\tbc,code_a\n\tcmp\tft,bc\n\tj/ne\t nxt1\n\tjal\tdtor_a\n\tj\tdisp_end\n nxt1:\n\tld\tft,de\n\tadd\tft,4\n\texg\tft,bc\n\tld\tt,(bc+)\n\tld\tf,(bc+)\n\tld\tbc,code_b\n\tcmp\tft,bc\n\tj/ne\tdisp_end\n\tjal\tdtor_b\ndisp_end:\n\tnop\n"),
        ("c2-fixed",
         "\tpick\tde,3\n\tld\tft,de\n\tadd\tft,4\n\texg\tft,bc\n\tld\tt,(bc+)\n\tld\tf,(bc+)\n\texg\tft,de\n\tstow\tde,3\n\texg\tft,de\n\tpick\tde,4\n\tld\tft,de\n\tadd\tft,4\n\texg\tft,bc\n\tld\tt,(bc+)\n\tld\tf,(bc+)\n\texg\tft,de\n\tstow\tde,4\n\texg\tft,de\n\tpick\tde,3\n\tld\tt,d\n\tld\tb,t\n\tld\tt,e\n\tld\tc,t\n\tpick\tde,4\n\tld\tft,de\n\tcmp\tft,bc\n\tj/ltu\tblt\n\tld\tft,bc\n\texg\tft,de\n\tstow\tde,2\n\texg\tft,de\n\tj\thave\nblt:\n\tpick\tde,4\n\tld\tft,de\n\texg\tft,de\n\tstow\tde,2\n\texg\tft,de\nhave:\n\tld\tft,$0000\n"),
        ("m1-retain-fixed",
         "\tpick\tde,1\n\tld\tft,(de)\n\ttst\tft\n\tj/eq\tepi\n\tld\tft,(de)\n\tadd\tft,1\n\tld\t(de),ft\nepi:\n\tpop\tde\n\tj\t(hl)\n"),
        ("m1-release-fixed",
         "\tpick\tde,3\n\tld\tft,(de)\n\ttst\tft\n\tj/eq\tepi\n\tld\tft,(de)\n\tsub\tft,1\n\ttst\tft\n\tj/ne\tstore\n\tld\tbc,wl\n\tld\tft,(bc)\n\tld\t(de),ft\n\texg\tft,de\n\tld\t(bc),ft\n\tj\tepi\nstore:\n\tld\tft,(de)\n\tsub\tft,1\n\tld\t(de),ft\nepi:\n\tpop\tde\n\tpop\tde\n\tpop\tde\n\tj\t(hl)\n"),
        ("m1-spine-fixed",
         "\tpick\tde,2\n\tld\tft,(de)\n\ttst\tft\n\tj/eq\tcase0\n\tld\tbc,$0001\n\tld\tft,(de)\n\tcmp\tft,bc\n\tj/ne\tcase2\n\tnop\n case2:\n\tnop\n case0:\n\tnop\n"),
    ];
    for (name, src) in fixed {
        let h = lint_ft_clobbers(src);
        assert!(h.is_empty(), "{name}: the fixed shape must be clean, got {h:?}");
    }
}

/// The class sweep: every fixture, every smoke probe source, and a
/// kitchen-sink program must lint clean.
#[test]
fn m5_lint_no_hazard_in_current_emissions() {
    let mut sources: Vec<(String, String)> = Vec::new();
    for f in FIXTURES {
        sources.push((format!("fixture:{f}"), emit_fixture(f)));
    }
    let smoke_dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tools")
        .join("smoke");
    let mut names: Vec<String> = std::fs::read_dir(&smoke_dir)
        .unwrap_or_else(|e| panic!("smoke dir: {e}"))
        .filter_map(|e| e.ok().map(|e| e.file_name().to_string_lossy().into_owned()))
        .filter(|n| n.ends_with(".ml8"))
        .collect();
    names.sort();
    for n in names {
        let src = std::fs::read_to_string(smoke_dir.join(&n))
            .unwrap_or_else(|e| panic!("read {n}: {e}"));
        sources.push((format!("smoke:{n}"), emit_ok(&src)));
    }
    // Kitchen sink: closures (two codes), string ordering, Dir, file, wide
    // arithmetic — in one program.
    let sink = r#"
let main = fun () ->
    let l = [1; 2; 3] in
    let e = List.exists (fun x -> x = 2) l in
    let f = List.for_all (fun x -> x > 0) l in
    let c = String.compare "ab" "abc" in
    let d = File.read_all "nope.ml8" in
    let dr = Dir.list "./" in
    let n = (match dr with | Ok l2 -> List.length l2 | Error x -> 0) in
    let q = (12345678 : u32) * (65536 : u32) in
    let r = 100 / (7 : i32) in
    let s = String.concat "ab" "cd" in
    (Print.char (if e && f && c = -1 then 'Y' else 'N');
     Print.u16 n;
     Print.u32 q;
     Print.i32 r;
     Print.string s;
     Print.u16 (Bytes.length (match d with | Ok b -> b | Error x -> Bytes.create 0)))
"#;
    sources.push(("sink".to_string(), emit_ok(sink)));
    let mut bad: Vec<String> = Vec::new();
    for (name, asm) in &sources {
        let h = lint_ft_clobbers(asm);
        if !h.is_empty() {
            bad.push(format!("{name}: {}", h.join(" | ")));
        }
    }
    assert!(bad.is_empty(), "CMP/TST-FT hazards found:\n{}", bad.join("\n"));
}

// -- M5 review-fix site witnesses: the fixed shapes, pinned ------------------

/// The region's non-empty lines, trimmed.
fn region_lines(asm: &str, label: &str) -> Vec<String> {
    routine_region(asm, label)
        .lines()
        .map(|l| l.trim().to_string())
        .filter(|l| !l.is_empty() && !l.starts_with(';'))
        .collect()
}

/// The C-1 witness source: three closure codes die through the drain.
const WIT_CLOSURES: &str = "let main = fun () ->\n\
     let l = [1; 2; 3] in\n\
     let e = List.exists (fun x -> x = 2) l in\n\
     let f = List.for_all (fun x -> x > 0) l in\n\
     Print.char (if e && f then 'Y' else 'N')";

#[test]
fn m5_r8_drain_dispatch_reloads_the_code_word_per_entry() {
    // C-1 (root cause of the escalated "defect B" corruption): `cmp`
    // writes its flags into F — the high half of FT — so the old
    // load-once-per-chain dispatch left every entry after the first
    // comparing (flags<<8)|code_lo against the label: no later code ever
    // matched, the record fell through without running its destructor,
    // and the pushed arg cell leaked — the DE-ring drift that corrupted
    // whatever ran next (victims moved with program shape). Each entry
    // now reloads the record pointer from DE (intact until its
    // destructor) and re-reads the code word before its compare.
    let asm = emit_ok(WIT_CLOSURES);
    let region = routine_region(&asm, "ml8_drain");
    let borrow = "exg\tft,bc\n\tld\tt,(bc+)\n\tld\tf,(bc+)\n\tld\tbc,";
    let reload = region.matches(borrow).count();
    assert!(reload >= 2, "expected >= 2 dispatch entries, got {reload}");
    assert_eq!(
        region.matches("cmp\tft,bc").count(),
        reload,
        "every dispatch compare must be preceded by its own code-word reload"
    );
    assert_eq!(
        region.matches("ld\tft,de\n\tadd\tft,4\n\texg\tft,bc").count(),
        reload,
        "each entry must reload the record pointer from DE before the borrow load"
    );
    assert_eq!(
        region.matches("jal\tml8_dtor_cl").count(),
        reload,
        "one destructor call per code"
    );
    // The behavioural witness: smoke probe m5cl2 (EF4:10).
}

#[test]
fn m5_r9_ordstr_stages_lengths_bc_safe_and_reloads_lb() {
    // C-2 (two hazards, one root): (1) the general-pair borrow load
    // CLOBBERS BC — the old shape staged BC=la and then re-loaded lb
    // through the borrow, so every length compare compared lb against a
    // stale block pointer (>= $4000): the compare ALWAYS borrowed,
    // j/ltu fired on every input, and every common-prefix finish
    // returned +1 (String.compare(x,x) = +1!). The lengths now ride
    // slots la@3/lb@4; BC is staged from la with T-only writes (D/E are
    // HIGH/LOW — high goes to B, low to C), and FT = lb loads last via
    // pick/ld-ft (which never touch BC). (2) `cmp` pollutes F, so the
    // l_b_lt path reloads lb from its slot before storing the min (the
    // old shape parked (flags<<8)|lb_lo).
    let asm = emit_ok("let main = fun () -> Print.i8 (String.compare \"ab\" \"abc\")");
    let region = routine_region(&asm, "ml8_ordstr");
    let dance = "pick\tde,3\n\tld\tt,d\n\tld\tb,t\n\tld\tt,e\n\tld\tc,t";
    assert_eq!(
        region.matches(dance).count(),
        2,
        "the BC=la staging must appear twice (min computation + common-prefix finish)"
    );
    assert!(
        !region.contains("ld\tt,d\n\tld\tc,t"),
        "the byte-SWAPPED staging (which multiplied la by 256) must be gone"
    );
    assert!(
        region.contains("pick\tde,4\n\tld\tft,de\n\texg\tft,de\n\tstow\tde,2"),
        "l_b_lt must reload lb from its slot before storing the min"
    );
    assert!(
        region.contains("pick\tde,5") && region.contains("pick\tde,6"),
        "the params must be read from their shifted slots (four locals now)"
    );
    // The behavioural witness: smoke probe m5cmp (1,-1,1,-1,0,-1,1,0).
}

#[test]
fn m5_r10_retain_reloads_rc_after_the_test() {
    // M-1: TST writes its flags into F (FT's high half) — rc must be
    // reloaded before the increment; an rc of 256+ stored back as
    // (flags<<8)|rc_lo+1, silently collapsing the count.
    let asm = emit_ok("let main = fun () -> Print.u16 (Bytes.length (Bytes.create 4))");
    let lines = region_lines(&asm, "ml8_retain");
    let i = lines.iter().position(|l| l == "tst\tft").expect("tst ft in ml8_retain");
    assert!(lines[i + 1].starts_with("j/eq"), "the rc==0 branch must consume the flags first");
    assert_eq!(lines[i + 2], "ld\tft,(de)", "rc must be RELOADED after the test");
    assert_eq!(lines[i + 3], "add\tft,1");
    assert_eq!(lines[i + 4], "ld\t(de),ft");
    // The behavioural witness: smoke probe m5rc256 (45-1 44-1).
}

#[test]
fn m5_r11_release_entry_reloads_rc_before_sub_and_store() {
    // M-1: same hazard in the release entry — the dead-check decrement
    // AND the store path both ran on a flags-clobbered FT before the fix
    // (an rc of 256+ stored back as its low byte).
    let asm = emit_ok(WIT_CLOSURES);
    let lines = region_lines(&asm, "ml8_release_cl");
    let mut subs = 0;
    for (i, l) in lines.iter().enumerate() {
        if l == "sub\tft,1" {
            subs += 1;
            assert!(
                i > 0 && lines[i - 1] == "ld\tft,(de)",
                "sub ft,1 at line {i} must follow an rc reload"
            );
        }
    }
    assert_eq!(subs, 2, "the dead-check and the store path each decrement");
    let i = lines.iter().position(|l| l == "tst\tft").expect("tst ft");
    assert!(lines[i + 1].starts_with("j/eq"), "the immortal branch consumes the flags first");
    assert_eq!(lines[i + 2], "ld\tft,(de)");
}

#[test]
fn m5_r12_spine_release_reloads_tail_rc_before_the_compare() {
    // M-1: the list spine loop compared a TST-clobbered rc_t against 1 —
    // a tail with rc >= 256 could compare as 1 and free a shared cell as
    // if exclusive. DE still holds the tail pointer (tst/j/ld-bc never
    // write it), so the reload is one instruction.
    let asm = emit_ok(WIT_CLOSURES);
    let region = routine_region(&asm, "ml8_dtor_list_i8");
    assert!(
        region.contains("ld\tbc,$0001\n\tld\tft,(de)\n\tcmp\tft,bc"),
        "the tail-rc compare must reload rc_t after the test"
    );
}

#[test]
fn m5_r13_dir_list_closes_on_every_open_success_path() {
    // C-3: fat32's dirOpen allocates an index sector per open BEFORE the
    // first pre-read, so every path that resolved the volume must issue
    // KCloseDirectory (17): the collect outcome (Ok AND the mid-scan
    // Error) and the empty-directory code=0 quirk. A genuine open
    // failure allocated nothing: no close there.
    let asm = emit_ok(
        "let main = fun () ->\n\
         match Dir.list \"./\" with\n\
         | Ok l -> Print.u16 (List.length l)\n\
         | Error x -> Print.newline ()",
    );
    let region = routine_region(&asm, "ml8_fn_Dir__list");
    let close = "ld\tde,$0011";
    let pos: Vec<usize> = region.match_indices(close).map(|(i, _)| i).collect();
    assert_eq!(pos.len(), 2, "two close sites: the collect outcome and the empty-directory path");
    let open_i = region.find("ld\tde,$000A").expect("the open staging (n=10)");
    let collect_i = region.find("jal\tml8_fn_Dir____collect").expect("the collect call");
    assert!(
        open_i < collect_i && collect_i < pos[0] && pos[0] < pos[1],
        "open < collect < close1 < close2"
    );
    for &p in &pos {
        let end = (p + 400).min(region.len());
        assert!(
            region[p..end].contains("jal\tml8_ns_raw_syscall"),
            "a close staging must reach the syscall stub"
        );
    }
    // The behavioural witness: smoke probe m5dirl (N N N identical).
}

// ---------------------------------------------------------------------------
// M5.1 hotfix witnesses: F-1 tag-dispatch chain exit, F-2 splice-at-found
// ---------------------------------------------------------------------------

/// The F-1 witness source: a two-constructor ADT whose BOTH constructors
/// carry a pointer field, so the tag-dispatch destructor's arm bodies each
/// contain a child-release `jal`. This is also the F-1 regression shape:
/// arm 0 (Leaf, tag 0) releases a string child — under a drain that release
/// leaves T=1 (see `m51_r2_...`) — and the NEXT tag is 1.
const WIT_TAGDISPATCH: &str = "type node = Leaf of string | More of u16 * string\n\
     let main = fun () ->\n\
         let a = Leaf \"ab\" in\n\
         let b = More (7, \"cd\") in\n\
         Print.newline ()";

/// Scan one tag-dispatch chain window (the lines from the tag load up to —
/// but not including — the inline free's head load): returns every F-1
/// discipline violation found. An empty result means the chain honours the
/// M5.1 contract: exactly one tag load feeds every compare, every compare
/// is consumed by its own `j/ne`, every arm has exactly one unconditional
/// exit to a common label, and NO compare is reachable after a child-release
/// call without passing an arm exit first (the phantom-arm impossibility).
fn tagdispatch_chain_violations(chain: &[String]) -> Vec<String> {
    let mut bad: Vec<String> = Vec::new();
    let loads: Vec<usize> = chain.iter().enumerate()
        .filter(|(_, l)| *l == "ld\tt,(ft)")
        .map(|(i, _)| i)
        .collect();
    if loads.len() != 1 {
        bad.push(format!("expected exactly one tag load, got {}", loads.len()));
    }
    let cmps: Vec<usize> = chain.iter().enumerate()
        .filter(|(_, l)| l.starts_with("cmp\tt,"))
        .map(|(i, _)| i)
        .collect();
    if cmps.is_empty() {
        bad.push("no chain compares".into());
    }
    for &c in &cmps {
        match chain.get(c + 1) {
            Some(l) if l.starts_with("j/ne\t") => {}
            other => bad.push(format!("compare at {c} is not consumed by a j/ne ({other:?})")),
        }
    }
    // Unconditional exits: one per arm, all to the same label.
    let exits: Vec<&str> = chain.iter()
        .filter(|l| l.starts_with("j\t"))
        .map(|l| l.as_str())
        .collect();
    if exits.len() != cmps.len() {
        bad.push(format!(
            "expected one post-match exit per arm ({}), got {}",
            cmps.len(),
            exits.len()
        ));
    }
    if !exits.windows(2).all(|w| w[0] == w[1]) {
        bad.push("arm exits do not all target one label".into());
    }
    // The phantom core: every child-release call must be dominated by an
    // arm exit before the next compare (or end the chain).
    let jals: Vec<usize> = chain.iter().enumerate()
        .filter(|(_, l)| l.starts_with("jal\t"))
        .map(|(i, _)| i)
        .collect();
    if jals.is_empty() {
        bad.push("the chain has no child-release call — not a destructor chain".into());
    }
    for &j in &jals {
        let exit = chain[j..].iter().position(|l| l.starts_with("j\t"));
        let next_cmp = chain[j..].iter().position(|l| l.starts_with("cmp\tt,"));
        match (exit, next_cmp) {
            (Some(e), Some(c)) if e < c => {}
            (Some(_), None) => {}
            _ => bad.push(format!(
                "a child-release call at {j} is reachable to the next compare without an arm exit"
            )),
        }
    }
    bad
}

/// The chain window of an emitted tag-dispatch destructor: from the tag
/// load up to (exclusive) the inline free's head load.
fn tagdispatch_window(asm: &str, dtor_label: &str) -> Vec<String> {
    let lines = region_lines(asm, dtor_label);
    let tag_i = lines
        .iter()
        .position(|l| l == "ld\tt,(ft)")
        .unwrap_or_else(|| panic!("{dtor_label}: no tag load"));
    let free_i = lines[tag_i..]
        .iter()
        .position(|l| l == "ld\tbc,ml8_free_head")
        .map(|k| tag_i + k)
        .unwrap_or_else(|| panic!("{dtor_label}: no inline free after the tag load"));
    lines[tag_i..free_i].to_vec()
}

#[test]
fn m51_r1_tagdispatch_chain_exits_after_a_matched_arm() {
    // F-1 (M5.1 hotfix, HIGH): the tag-dispatch destructor loaded the tag
    // ONCE and then ran one `cmp t,<tag>` per constructor with FALLTHROUGH
    // between the arms. A matched arm's child releases (jal) clobber T — a
    // fallthrough compare reads the polluted value, and when the pollution
    // equals the next tag that arm phantom-matches: another constructor's
    // fields release against this block (wrong-field/wild release — the F-3
    // corruption family). The fix makes the chain EXCLUSIVE: every arm body
    // jumps past the remaining chain to the free; the mismatch paths never
    // write T (only cmp/jcc sit between the load and the next compare), so
    // the single load stays valid for every comparison it feeds.
    let asm = emit_ok(WIT_TAGDISPATCH);
    let chain = tagdispatch_window(&asm, "ml8_dtor_u_node");
    let bad = tagdispatch_chain_violations(&chain);
    assert!(bad.is_empty(), "F-1 discipline violations:\n{}", bad.join("\n"));

    // The pre-fix shape, minimised to its hazard core: the same scan MUST
    // flag it (this is the regression the fix removes — a fallthrough from
    // the child-release call into the next compare).
    let pre_fix = "\tpick\tde,3\n\tld\tft,de\n\tadd\tft,4\n\tld\tt,(ft)\n\
                   \tcmp\tt,0\n\tj/ne\t.L1\n\tjal\tml8_release_seq\n\
                   \tcmp\tt,1\n\tj/ne\t.L2\n\tjal\tml8_release_seq\n\
                   \tld\tbc,ml8_free_head\n";
    let pre_lines: Vec<String> = pre_fix
        .lines()
        .map(|l| l.trim().to_string())
        .filter(|l| !l.is_empty())
        .collect();
    // Window: tag load .. exclusive of the free's head load.
    let s = pre_lines.iter().position(|l| l == "ld\tt,(ft)").unwrap();
    let e = pre_lines[s..].iter().position(|l| l == "ld\tbc,ml8_free_head").unwrap() + s;
    let bad_pre = tagdispatch_chain_violations(&pre_lines[s..e]);
    assert!(
        !bad_pre.is_empty(),
        "the pre-fix fallthrough shape must be flagged by the scan"
    );
    // The behavioural witness: the phantom mechanism is pinned concretely
    // by m51_r2_phantom_arm_tag_one_is_unreachable_after_the_arm_zero_call.
}

#[test]
fn m51_r2_phantom_arm_tag_one_is_unreachable_after_the_arm_zero_call() {
    // The F-1 regression shape, concretely. (a) The pollution source: a
    // child release running INSIDE a destructor takes the release entry's
    // guarded no-drain path, which reads ml8_draining (=1 while the sweep
    // runs destructors) into T — so the call returns with T=1. (b) The
    // phantom pair: arm 0 is tag 0 and the NEXT compare is `cmp t,1` — the
    // exact collision the review record describes. Pre-fix the arm fell
    // through into that compare on the polluted T and phantom-matched
    // (More's string field released against the Leaf block — a wild
    // pointer). Post-fix the arm exits the chain, so `cmp t,1` is
    // unreachable after the call, and the exit lands past the WHOLE chain.
    let asm = emit_ok(WIT_TAGDISPATCH);
    // (a) the drain guard: `ld t,(ml8_draining)` + `cmp t,$00` + j/ne —
    // T=1 on the path a destructor's child release takes.
    let rel = region_lines(&asm, "ml8_release_seq");
    let gi = rel
        .iter()
        .position(|l| l == "ld\tbc,ml8_draining")
        .expect("drain guard in ml8_release_seq");
    assert_eq!(rel[gi + 1], "ld\tt,(bc)");
    assert_eq!(rel[gi + 2], "cmp\tt,$00");
    assert!(rel[gi + 3].starts_with("j/ne\t"), "the no-drain path branches on the flag");
    // (b) the phantom pair in the dtor chain.
    let lines = region_lines(&asm, "ml8_dtor_u_node");
    let c0 = lines.iter().position(|l| l == "cmp\tt,0").expect("arm 0 compare");
    let c1 = lines.iter().position(|l| l == "cmp\tt,1").expect("arm 1 compare (tag 1)");
    assert!(c0 < c1, "the arms run in tag order");
    let last_jal = lines[..c1]
        .iter()
        .rposition(|l| l.starts_with("jal\t"))
        .expect("arm 0 releases a child");
    let between = &lines[last_jal..c1];
    let exit = between
        .iter()
        .find(|l| l.starts_with("j\t"))
        .unwrap_or_else(|| panic!("no arm exit separates the call from cmp t,1 — the phantom is reachable"));
    // The exit target is a label defined PAST the whole chain (the free
    // section), never back into it.
    let tgt = exit.trim_start_matches("j\t").to_string();
    let tgt_i = lines
        .iter()
        .position(|l| l == &format!("{tgt}:"))
        .unwrap_or_else(|| panic!("exit target {tgt} undefined"));
    let last_cmp = lines.iter().rposition(|l| l.starts_with("cmp\tt,"))
        .expect("chain compares");
    assert!(
        tgt_i > last_cmp,
        "the arm exit must land past the WHOLE chain, got target at {tgt_i} vs last compare at {last_cmp}"
    );
}

#[test]
fn m51_r3_alloc_splices_the_remainder_at_the_found_position() {
    // F-2 (M5.1 hotfix, LOW–MED): ml8_alloc's split used to re-anchor the
    // free-list head UNCONDITIONALLY (`free_head = srest`) — when the
    // matched block was NOT the list head, the whole head..pred prefix was
    // orphaned: lost from reuse forever (a permanent leak; the
    // first-fit/premature-OOM class under pressure, not corruption). The
    // remainder now takes the found block's PLACE: [pred] = srest when
    // pred ≠ 0, free_head = srest only when pred == 0 — mirroring the
    // unlink's own conditional. The unlink/split ordering and the
    // overflow-safe size math are unchanged (srem = ssz − size; split only
    // when srem ≥ 5; srest = b + 4 + size ≤ b + ssz — no wrap possible
    // inside the heap window).
    let asm = emit_fixture("heap_loop.ml8");
    let region = routine_region(&asm, "ml8_alloc");
    // Slot map pinned by emit_allocator: sp=2 (pred), sn=4, srest=6, sb=1.
    // Anchor: the [srest] = sn store — the remainder inherits b's next-free
    // link (unchanged by the fix).
    let anchor = "pick\tde,4\n\tld\tft,de\n\tpick\tde,6\n\tld\t(de),ft";
    assert_eq!(region.matches(anchor).count(), 1, "the [srest]=sn anchor must be unique");
    let a_i = region.find(anchor).unwrap() + anchor.len();
    // Window: anchor → the split path's rc store ([b+0..1] = 1).
    let rc_store = "ld\tft,$0001\n\tpick\tde,1\n\tld\t(de),ft";
    let r_i = region[a_i..]
        .find(rc_store)
        .map(|k| a_i + k)
        .expect("the split path's rc store");
    let window = &region[a_i..r_i];
    // The re-anchor is CONDITIONAL on pred: one test, one branch...
    assert_eq!(window.matches("tst\tft").count(), 1, "the pred test");
    assert_eq!(window.matches("j/ne\t").count(), 1, "the pred branch");
    // ...the pred==0 side stores the head...
    assert_eq!(window.matches("ld\tbc,ml8_free_head").count(), 1, "the head store");
    assert!(
        window.contains("pick\tde,6\n\tld\tft,de\n\tld\tbc,ml8_free_head\n\tld\t(bc),ft"),
        "the pred==0 side must store srest into ml8_free_head"
    );
    // ...and the pred≠0 side splices [pred] = srest (the fix).
    assert!(
        window.contains("pick\tde,6\n\tld\tft,de\n\tpick\tde,2\n\tld\t(de),ft"),
        "the pred≠0 side must splice srest into [pred]"
    );
    // Ordering: test → branch → BOTH stores behind it. A straight-line
    // re-anchor (the pre-fix shape) cannot satisfy this.
    let tst_i = window.find("tst\tft").unwrap();
    let jne_i = window.find("j/ne\t").unwrap();
    let head_i = window.find("ld\tbc,ml8_free_head").unwrap();
    let splice_i = window.find("pick\tde,6\n\tld\tft,de\n\tpick\tde,2").unwrap();
    assert!(
        tst_i < jne_i && jne_i < head_i && jne_i < splice_i,
        "the head store and the [pred] splice must both sit behind the pred branch"
    );
    // The pre-fix shape, minimised: the anchor followed by an UNCONDITIONAL
    // re-anchor and the rc store. The same conditionality checks must fail
    // on it (no pred test, no branch — the prefix-orphaning shape).
    let pre_window = "pick\tde,4\n\tld\tft,de\n\tpick\tde,6\n\tld\t(de),ft\n\
                      ld\tbc,ml8_free_head\n\tpick\tde,6\n\tld\tft,de\n\tld\t(bc),ft\n\
                      ld\tft,$0001\n\tpick\tde,1\n\tld\t(de),ft";
    assert_eq!(pre_window.matches("tst\tft").count(), 0);
    assert_eq!(pre_window.matches("j/ne\t").count(), 0);
    assert!(
        pre_window.contains("ld\tbc,ml8_free_head\n\tpick\tde,6\n\tld\tft,de\n\tld\t(bc),ft"),
        "the pre-fix shape is the unconditional re-anchor"
    );
    // Runtime handoff: free-list LENGTH/integrity across mixed-size
    // alloc/free cycles with a non-head split is execution evidence — the
    // M6 heap-reuse probe carries it (IMPLEMENTATION-PLAN M5.1 record).
}

// ---------------------------------------------------------------------------
// M5.2 witnesses: the raw-builtin heap-ownership leak class (borrowed
// arguments + released binders + the fresh-argument temp lifetime)
// ---------------------------------------------------------------------------

/// Count `jal <label>` occurrences in a trimmed line list.
fn jal_count(lines: &[String], label: &str) -> usize {
    let needle = format!("jal\t{label}");
    lines.iter().filter(|l| **l == needle).count()
}

/// The flat move-evaporation witness source: a flat body whose single
/// own-position reads MOVE each heap binder into `raw.addr_of` (pre-fix:
/// ZERO releases — the blocks never reach rc=0).
const WIT_RAW_FLAT: &str = "let g () =\n    let x = Bytes.create 4 in\n    let y = Bytes.create 4 in\n    (raw.addr_of x, raw.addr_of y)\n\nlet main = fun () ->\n    match g () with\n    | (p, q) -> (Print.u16 p; Print.u16 q)";

/// The branch retain-orphan witness source: the same read inside an if
/// branch RETAINs (+1) while the region-tail release fires once for the
/// binder's own reference (pre-fix: net rc=1 forever).
const WIT_RAW_BRANCH: &str = "let h (c : bool) =\n    let x = Bytes.create 4 in\n    if c then raw.addr_of x else 0\n\nlet main = fun () ->\n    (Print.u16 (h true); Print.char 'n')";

/// The fresh-argument idiom: `let p = raw.addr_of (Bytes.create n) in
/// body` — mono tempes the argument, and the temp's release must sit AFTER
/// the body's statements (the address stays usable inside the binding), not
/// right after the call (pre-fix: the read MOVEs — zero releases, leak).
const WIT_RAW_FRESH: &str = "let k () =\n    let p = raw.addr_of (Bytes.create 4) in\n    (raw.poke8 p 65; raw.peek8 p)\n\nlet main = fun () ->\n    (Print.char (u8_to_char (k ())); Print.char 'n')";

#[test]
fn m52_r1_flat_raw_reads_are_borrows_and_the_binders_release() {
    // Move-evaporation (F-3 secondary finding): in a flat body the single
    // own-position read of a heap binder MOVEs it into the call; a `raw.*`
    // builtin never releases, so the block never reaches rc=0 (the F-3
    // record's evidence: ZERO releases for the two-binder flat shape).
    // The fix borrows the argument (plain read — no move, no retain) and the
    // binder's own release discipline stands: both blocks reach rc=0.
    let asm = emit_ok(WIT_RAW_FLAT);
    let lines = region_lines(&asm, "ml8_fn_g");
    let addr = jal_count(&lines, "ml8_ns_raw_addr_of");
    let rel = jal_count(&lines, "ml8_release_seq");
    let ret = jal_count(&lines, "ml8_retain");
    assert_eq!(addr, 2, "two raw.addr_of calls");
    assert_eq!(ret, 0, "a borrowed read never retains (move-evaporation fixed)");
    assert!(rel >= 2, "both binders release at the region tail (got {rel})");
    // The pre-fix shape, captured from the pre-fix build: the same scan must
    // flag it — zero releases against two heap binders.
    let pre_fix = vec![
        "pick\tde,1".to_string(),
        "stow\tde,5".to_string(),
        "pick\tde,5".to_string(),
        "push\tde".to_string(),
        "jal\tml8_ns_raw_addr_of".to_string(),
        "pick\tde,2".to_string(),
        "stow\tde,5".to_string(),
        "pick\tde,5".to_string(),
        "push\tde".to_string(),
        "jal\tml8_ns_raw_addr_of".to_string(),
    ];
    assert_eq!(jal_count(&pre_fix, "ml8_release_seq"), 0, "the pre-fix shape has zero releases");
    // The behavioural witness: smoke probe m52dirl.ml8 (ten Dir.list
    // listings under heap pressure — the leaked-block family OOMs pre-fix)
    // and the Dir__list scan below.
}

#[test]
fn m52_r2_branch_raw_read_leaves_no_orphaned_retain() {
    // Retain-orphan (F-3 secondary finding): inside a branch the read
    // RETAINs (+1) while the region-tail release fires once for the binder's
    // own reference — net rc=1 forever (the f3w2 marker blocks' artifact).
    // The fix borrows: no retain anywhere in the function, and BOTH branch
    // tails release the binder (rc reaches 0 on every path).
    let asm = emit_ok(WIT_RAW_BRANCH);
    let lines = region_lines(&asm, "ml8_fn_h");
    // The branch read sits in tail position → the call takes the tail-jump
    // form (`ld bc,label` / `j (bc)`), not `jal`.
    let addr = lines
        .iter()
        .filter(|l| {
            *l == "jal\tml8_ns_raw_addr_of" || *l == "ld\tbc,ml8_ns_raw_addr_of"
        })
        .count();
    assert_eq!(addr, 1, "the branch's single raw.addr_of call");
    // The class scan: a retain anywhere in the window is the orphaned +1
    // (the fixed function must contain none), and every branch tail must
    // carry the binder's release.
    let violations = |ls: &[String]| -> Vec<String> {
        let mut v = vec![];
        if jal_count(ls, "ml8_retain") > 0 {
            v.push("an orphaned retain feeds the raw call".to_string());
        }
        if jal_count(ls, "ml8_release_seq") < 2 {
            v.push("a branch tail misses the binder's release".to_string());
        }
        v
    };
    let bad = violations(&lines);
    assert!(bad.is_empty(), "borrow-discipline violations:\n{}", bad.join("\n"));
    // Pre-fix discriminator: the captured pre-fix body (retain through a
    // temp before the tail-form call; one release shown per branch) — the
    // same scan must flag it.
    let pre_fix = vec![
        "jal\tml8_retain".to_string(),
        "pick\tde,5".to_string(),
        "stow\tde,2".to_string(),
        "pick\tde,1".to_string(),
        "stow\tde,5".to_string(),
        "pick\tde,5".to_string(),
        "push\tde".to_string(),
        "jal\tml8_release_seq".to_string(),
        "ld\tbc,ml8_ns_raw_addr_of".to_string(),
        "j\t(bc)".to_string(),
    ];
    assert!(
        !violations(&pre_fix).is_empty(),
        "the pre-fix shape must be flagged by the scan"
    );
    // Runtime note: with the orphan gone, the f3w2 marker blocks reach the
    // free list as the probe originally intended (its v2 retain workaround
    // is obsolete — recorded in the M5.2 plan record).
}

#[test]
fn m52_r3_dir_list_buffers_are_released_not_orphaned() {
    // The reported victim: Dir.list's path buffer (pb) and dir struct (db)
    // — pre-fix, `jal ml8_retain` sat immediately before every addr_of read
    // (orphaned +1; the region-tail release left them at rc=1 forever, so
    // every call leaked pb+db plus the per-entry name blocks). Post-fix the
    // reads are plain borrows and the buffers release at the branch tails.
    let asm = emit_ok(
        "let count (r : result (list (string * u32 * bool)) sys_error) =\n    match r with\n    | Ok l -> let n = List.length l in n\n    | Error e -> 65535\n\nlet main = fun () ->\n    (Print.u16 (count (Dir.list \"./\")); Print.char 'n')",
    );
    let lines = region_lines(&asm, "ml8_fn_Dir__list");
    let addr_is = |i: usize| lines[i] == "jal\tml8_ns_raw_addr_of";
    let mut addr_sites: Vec<usize> = vec![];
    for (i, _) in lines.iter().enumerate() {
        if addr_is(i) {
            addr_sites.push(i);
        }
    }
    assert_eq!(addr_sites.len(), 2, "pb and db each take one address");
    let mut violations: Vec<String> = vec![];
    for &i in &addr_sites {
        // A retain feeding the call (within the staging window between the
        // retain and the call) is the orphan class — none may exist post-fix.
        let lo = i.saturating_sub(8);
        if lines[lo..i].iter().any(|l| l == "jal\tml8_retain") {
            violations.push(format!("line {i}: a retain feeds the addr_of read (orphan class)"));
        }
    }
    assert!(violations.is_empty(), "borrow-discipline violations:\n{}", violations.join("\n"));
    let rel = jal_count(&lines, "ml8_release_seq");
    assert!(rel >= 3, "the region-tail releases stand (pb, db, path...) — got {rel}");
    // Pre-fix discriminator: the captured pre-fix staging put the retain
    // five lines above the call — inside the same 8-line window.
    let pre_window = vec![
        "jal\tml8_retain".to_string(),
        "pick\tde,25".to_string(),
        "stow\tde,26".to_string(),
        "pick\tde,26".to_string(),
        "push\tde".to_string(),
        "jal\tml8_ns_raw_addr_of".to_string(),
    ];
    let hit = pre_window
        .iter()
        .rposition(|l| l == "jal\tml8_retain")
        .map(|r| pre_window[..r + 1].iter().any(|l| l == "jal\tml8_retain"))
        .unwrap_or(false);
    assert!(hit, "the pre-fix shape must be flagged by the adjacency scan");
}

#[test]
fn m52_r4_fresh_arg_temp_outlives_the_body() {
    // The fresh-argument lifetime rule (M5.2 record): `let p = raw.addr_of
    // (Bytes.create n) in body` — mono tempes the argument; the temp's
    // release must sit AFTER the body's statements (poke8), not right after
    // the call, so every use of the address inside the binding sees a live
    // buffer. Pre-fix the read MOVEd (zero releases — the block leaked but
    // the pointer stayed valid); the fixed shape must show the ordered
    // triple addr_of < poke8 < release.
    let asm = emit_ok(WIT_RAW_FRESH);
    let lines = region_lines(&asm, "ml8_fn_k");
    let pos = |needle: &str| lines.iter().position(|l| l == needle);
    let addr_i = pos("jal\tml8_ns_raw_addr_of").expect("the addr_of call");
    let poke_i = pos("jal\tml8_ns_raw_poke8").expect("the body's poke8");
    let rel_i = pos("jal\tml8_release_seq").expect("the temp's release");
    assert!(
        addr_i < poke_i && poke_i < rel_i,
        "addr_of({addr_i}) < poke8({poke_i}) < release({rel_i}) — the temp must outlive the body"
    );
    // The pre-fix discriminator: the move-evaporated shape has NO release at
    // all (the block leaked instead of being freed early) — the ordering
    // check cannot pass on it.
    let pre_fix = vec![
        "pick\tde,1".to_string(),
        "stow\tde,5".to_string(),
        "pick\tde,5".to_string(),
        "push\tde".to_string(),
        "jal\tml8_ns_raw_addr_of".to_string(),
    ];
    assert_eq!(pre_fix.iter().position(|l| l == "jal\tml8_release_seq"), None);
    // Runtime witness: smoke probe m52dirl.ml8 — ten Dir.list listings
    // under heap pressure complete post-fix where the leaked family OOMs
    // pre-fix.
}

#[test]
fn m52_r5_primitive_wrappers_release_their_param_at_exit() {
    // The class is bigger than Dir.list: EVERY compiled stdlib wrapper over
    // a heap-arg primitive (`String.length`, `String.of_bytes`, ...) moved
    // its owned parameter into the primitive (last use, universal) — the
    // hand-written routine never released, so every call through a wrapper
    // leaked the argument block. Post-fix the primitive call borrows and the
    // wrapper's parameter releases at its exit.
    let asm = emit_ok(
        "let main = fun () ->\n    (Print.u16 (String.length \"ab\"); Print.char ' ';\n     Print.u16 (String.length (String.of_bytes (Bytes.create 2))))",
    );
    for (label, prim) in [
        ("ml8_fn_String__length", "__ml8_string_length"),
        ("ml8_fn_String__of__bytes", "__ml8_string_from_bytes"),
    ] {
        let lines = region_lines(&asm, label);
        let ret = jal_count(&lines, "ml8_retain");
        let rel = lines.iter().position(|l| l == "jal\tml8_release_seq");
        let prim_i = lines
            .iter()
            .position(|l| l.contains(&format!("ld\tbc,{prim}")))
            .or_else(|| lines.iter().position(|l| l == &format!("jal\t{prim}")));
        assert!(rel.is_some(), "{label}: the param must release at the wrapper's exit");
        let prim_i = prim_i.unwrap_or_else(|| panic!("{label}: no {prim} reference"));
        assert!(
            rel.unwrap() < prim_i,
            "{label}: the release sits before the primitive tail jump"
        );
        assert_eq!(ret, 0, "{label}: the borrow path never retains");
    }
}

// ---------------------------------------------------------------------------
// M6b carry-forward witnesses (plan M6 task 6): the runtime witnesses riding
// tools/acceptance.py get their structural half here — pinned against the
// VERY acceptance sources, so a compiler change that stops emitting the
// claimed shape fails the suite even if the run would still happen to pass.
// ---------------------------------------------------------------------------

fn accept_src(name: &str) -> String {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("accept");
    std::fs::read_to_string(dir.join(name))
        .unwrap_or_else(|e| panic!("read the acceptance program {name}: {e}"))
}

#[test]
fn m6b_closure_rt_record_alloc_indirect_call_k7() {
    // Plan M6 task 6(a) — the structural half of tests/accept/closure_rt.ml8:
    // (1) each escaping closure shape really ALLOCATES a record and stores
    //     its code label into the record's code field (mkadd's returned
    //     lambda; main's partial application `add 7`);
    // (2) the calls go THROUGH the records — exactly three indirect
    //     `jal (ft)` sites (f 7 / g 3 / p 8), never a direct jal to a stage
    //     wrapper;
    // (3) the drain carries the universal-family dispatch (the K7 shape) for
    //     all three closure codes: guard cmp -> dtor jal -> leave-chain.
    let asm = emit_ok(&accept_src("closure_rt.ml8"));

    // (1) record allocation + code-field store in both allocating bodies.
    for label in ["ml8_fn_mkadd", "ml8_fn_main"] {
        let lines = region_lines(&asm, label);
        let alloc = lines.iter().position(|l| l == "jal\tml8_alloc");
        assert!(
            alloc.is_some(),
            "{label}: the closure record allocation is missing"
        );
        let code = lines
            .iter()
            .position(|l| l.starts_with("ld\tft,ml8_wrap_"))
            .unwrap_or_else(|| panic!("{label}: the code-label store into the record is missing"));
        assert!(
            alloc.unwrap() < code,
            "{label}: the code store must follow the allocation"
        );
        assert!(
            lines[code..].iter().any(|l| l == "ld\t(de),ft"),
            "{label}: the code word must be stored into the record (ld (de),ft)"
        );
    }

    // (2) the three calls are indirect through the records.
    let main_lines = region_lines(&asm, "ml8_fn_main");
    let indirect = main_lines
        .iter()
        .filter(|l| **l == "jal\t(ft)")
        .count();
    assert_eq!(
        indirect, 3,
        "closure_rt: expected exactly 3 indirect call sites (f/g/p), found {indirect}"
    );

    // (3) the K7 dispatch chain in the drain — one guarded closure dtor per
    //     distinct code, each match leaving the chain (the k7 discipline).
    let drain = routine_region(&asm, "ml8_drain");
    let mut dtors = 0;
    let mut from = 0;
    while let Some(k) = drain[from..].find("jal\tml8_dtor_cl") {
        let k = from + k;
        // The guard compare precedes the destructor…
        let cmp = drain[..k].rfind("cmp\tft,bc").expect("dispatch cmp");
        let window = &drain[cmp..k];
        // …with NO label definition between them and at least one conditional
        // jump (the k7 shape, verbatim).
        assert!(
            !window
                .lines()
                .any(|l| l.trim_end().ends_with(':') && !l.trim_start().starts_with(';')),
            "a label sits between the guard cmp and the dtor jal: {window:?}"
        );
        assert!(
            window.lines().any(|l| l.trim().starts_with("j/")),
            "no conditional guard before the dtor jal: {window:?}"
        );
        // A match runs the destructor and LEAVES the chain.
        let after = &drain[k..];
        let next2 = &after[..(after
            .find('\n')
            .map(|x| {
                after[x + 1..]
                    .find('\n')
                    .map(|y| x + 1 + y)
                    .unwrap_or(after.len())
            })
            .unwrap_or(after.len()))];
        assert!(
            next2.lines().skip(1).any(|l| l.trim().starts_with("j\t")),
            "the matched destructor must jump out of the chain: {next2:?}"
        );
        dtors += 1;
        from = k + 5;
    }
    assert!(
        dtors >= 3,
        "expected the three closure destructors in the drain, found {dtors}"
    );
}

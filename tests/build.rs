//! M6 acceptance tests for the `ml8 build` product CLI (IMPLEMENTATION-PLAN
//! M6 task 1): the full chain `.ml8` → `.rc8` → `motorrc8` → `xlink` with the
//! firmware-app flags, extra hand-written objects linked alongside, the map
//! file (`Entry` at $0000), `--heap`, `--keep-asm`, positioned compile
//! diagnostics and the documented exit codes.
//!
//! Plus the CLI-level negative sweep (M6 task 2 / brief §6 item 3): every
//! pinned negative fixture must fail the PRODUCT binary with exit 1 and a
//! positioned `path:line:col:` diagnostic — the class-specific message text
//! stays pinned at library level in `tests/typecheck.rs` (`NEG_EXPECTED`).

use std::path::{Path, PathBuf};
use std::process::Command;

fn ml8_bin() -> &'static str {
    env!("CARGO_BIN_EXE_ml8")
}

fn fixtures(sub: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("fixtures")
        .join(sub)
}

/// A per-test scratch directory under `target/build_tests/`.
fn workdir(tag: &str) -> PathBuf {
    let d = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("target")
        .join("build_tests")
        .join(tag);
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).expect("create workdir");
    d
}

fn build(wd: &Path, args: &[&str]) -> std::process::Output {
    Command::new(ml8_bin())
        .arg("build")
        .current_dir(wd)
        .args(args)
        .output()
        .expect("run ml8 build")
}

fn stdout_str(o: &std::process::Output) -> String {
    String::from_utf8_lossy(&o.stdout).into_owned()
}

fn stderr_str(o: &std::process::Output) -> String {
    String::from_utf8_lossy(&o.stderr).into_owned()
}

/// Parse a linker map row: `$0000 | Entry           |` → (symbol, address).
fn map_symbols(map: &Path) -> Vec<(String, u32)> {
    let text = std::fs::read_to_string(map).expect("read map");
    let mut out = vec![];
    for line in text.lines() {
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

#[test]
fn build_cli_produces_np_with_entry_at_zero() {
    let wd = workdir("basic");
    let src = fixtures("m4").join("tail_loop.ml8");
    let out = build(
        &wd,
        &[src.to_str().unwrap(), "-o", "prog.np", "--map", "prog.map"],
    );
    assert!(out.status.success(), "{}", stderr_str(&out));
    // The delivered image exists, is non-empty, and the command line reports
    // its path (the harness consumes that).
    let np = wd.join("prog.np");
    let meta = std::fs::metadata(&np).expect("no np delivered");
    assert!(meta.len() > 0, "empty image");
    assert!(
        stdout_str(&out).trim().ends_with("prog.np"),
        "stdout should report the delivered path: {:?}",
        stdout_str(&out)
    );
    // The map pins the firmware-app link: Entry at $0000 (brief §3.5).
    let syms = map_symbols(&wd.join("prog.map"));
    let entry = syms
        .iter()
        .find(|(n, _)| n == "Entry")
        .unwrap_or_else(|| panic!("no Entry symbol in the map: {syms:?}"));
    assert_eq!(entry.1, 0x0000, "Entry must link at $0000");
}

#[test]
fn build_cli_default_output_stem_np() {
    let wd = workdir("stem");
    let src = fixtures("m4").join("globals.ml8");
    let out = build(&wd, &[src.to_str().unwrap()]);
    assert!(out.status.success(), "{}", stderr_str(&out));
    // Default: <stem>.np in the current directory.
    assert!(wd.join("globals.np").exists(), "default <stem>.np missing");
    // No intermediates leak into the delivery directory by default.
    assert!(!wd.join("globals.rc8").exists(), "rc8 leaked without --keep-asm");
    assert!(!wd.join("globals.o").exists(), "object leaked without --keep-asm");
    assert!(!wd.join("globals.map").exists(), "map leaked without --map");
}

#[test]
fn build_cli_links_extra_asm_and_obj() {
    let wd = workdir("extras");
    // The extern program needs its hand-written stub: the .asm extra is
    // assembled to an object and linked alongside (brief §3.4 extern rule).
    let src = fixtures("m4").join("extern_wide.ml8");
    let stub = fixtures("m4").join("extern_stub.asm");
    let out = build(&wd, &[src.to_str().unwrap(), stub.to_str().unwrap(), "-o", "ew.np"]);
    assert!(
        out.status.success(),
        "extra .asm link failed: {}",
        stderr_str(&out)
    );
    assert!(wd.join("ew.np").exists());
    // A pre-assembled .obj links alongside too: assemble the stub by hand
    // (relative-cwd discipline), then build with the object as the extra.
    let obj_wd = workdir("extras_obj");
    let stub_copy = obj_wd.join("extern_stub.asm");
    std::fs::copy(&stub, &stub_copy).unwrap();
    let asm_out = Command::new("motorrc8")
        .current_dir(&obj_wd)
        .args(["-o", "extern_stub.o", "extern_stub.asm"])
        .output()
        .expect("run motorrc8");
    assert!(asm_out.status.success(), "{}", stderr_str(&asm_out));
    let out = build(
        &obj_wd,
        &[src.to_str().unwrap(), "extern_stub.o", "-o", "ew2.np"],
    );
    assert!(
        out.status.success(),
        "extra .obj link failed: {}",
        stderr_str(&out)
    );
    assert!(obj_wd.join("ew2.np").exists());
}

#[test]
fn build_cli_heap_flag_and_keep_asm() {
    let wd = workdir("heap");
    let src = fixtures("m4").join("globals.ml8");
    let out = build(
        &wd,
        &[src.to_str().unwrap(), "-o", "h.np", "--heap", "2048", "--keep-asm"],
    );
    assert!(out.status.success(), "{}", stderr_str(&out));
    // --keep-asm keeps the intermediates next to the output.
    assert!(wd.join("h.np").exists());
    let rc8 = std::fs::read_to_string(wd.join("globals.rc8")).expect("kept rc8");
    assert!(
        rc8.contains("ML8_HEAP_SIZE\tEQU\t2048"),
        "heap flag did not reach the emitted source"
    );
    assert!(wd.join("globals.o").exists(), "kept object missing");
    assert!(wd.join("globals.map").exists(), "kept map missing");
}

#[test]
fn build_cli_compile_error_exits_1_positioned() {
    let wd = workdir("badsrc");
    let bad = wd.join("bad.ml8");
    std::fs::write(&bad, "let main = fun () -> 42\n").unwrap();
    let out = build(&wd, &[bad.to_str().unwrap(), "-o", "bad.np"]);
    assert_eq!(out.status.code(), Some(1), "{}", stderr_str(&out));
    let err = stderr_str(&out);
    assert!(err.contains("bad.ml8:1:"), "not positioned: {err}");
    assert!(!wd.join("bad.np").exists(), "no image on a compile error");
}

#[test]
fn build_cli_frame_too_large_is_a_compile_diagnostic() {
    // The DE-frame budget diagnostic (brief §3.6) reaches the product CLI
    // as a positioned exit-1 diagnostic — never a wrapped index, never a
    // linked image.
    let wd = workdir("frame");
    let mut src = String::from("let main = fun () ->\n");
    for i in 0..130 {
        src.push_str(&format!("    let v{i} = {} in\n", i % 2));
    }
    src.push_str("    ()\n");
    let p = wd.join("big.ml8");
    std::fs::write(&p, src).unwrap();
    let out = build(&wd, &[p.to_str().unwrap(), "-o", "big.np"]);
    assert_eq!(out.status.code(), Some(1));
    let err = stderr_str(&out);
    assert!(err.contains("frame too large"), "{err}");
    assert!(err.contains("big.ml8:"), "not positioned: {err}");
    assert!(!wd.join("big.np").exists());
}

#[test]
fn build_cli_usage_errors_exit_2() {
    let wd = workdir("missing");
    let out = build(&wd, &["nosuch.ml8", "-o", "x.np"]);
    assert_eq!(out.status.code(), Some(2));
    assert!(stderr_str(&out).contains("nosuch.ml8"));
    // A source that exists but an extra that is neither .asm nor .obj/.o.
    let src = wd.join("ok.ml8");
    std::fs::write(&src, "let main = fun () -> ()\n").unwrap();
    let junk = wd.join("junk.txt");
    std::fs::write(&junk, "x").unwrap();
    let out = build(&wd, &[src.to_str().unwrap(), junk.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(2), "{}", stderr_str(&out));
    assert!(stderr_str(&out).contains("junk.txt"));
    // No arguments at all: usage, exit 2.
    let out = build(&wd, &[]);
    assert_eq!(out.status.code(), Some(2));
    // M6 review minor 1: an unknown `-`-prefixed option is a usage error
    // ("unknown option"), never misread as an extra-file argument.
    let out = build(&wd, &[src.to_str().unwrap(), "--bogus"]);
    assert_eq!(out.status.code(), Some(2), "{}", stderr_str(&out));
    let err = stderr_str(&out);
    assert!(err.contains("unknown option"), "{err}");
    assert!(err.contains("--bogus"), "{err}");
    // M6 review minor 2: an extra whose basename is a RESERVED build
    // artifact of the main source's stem is rejected with a clear
    // diagnostic (it would collide with the main artifacts in the build
    // dir) — checked for the names the staging-time existence check
    // cannot see (.o/.map are produced later; .rc8 is written first).
    let rsrc = wd.join("res.ml8");
    std::fs::write(&rsrc, "let main = fun () -> ()\n").unwrap();
    for reserved in ["res.o", "res.map", "res.rc8"] {
        let r = wd.join(reserved);
        std::fs::write(&r, b"x").unwrap();
        let out = build(&wd, &[rsrc.to_str().unwrap(), r.to_str().unwrap()]);
        assert_eq!(out.status.code(), Some(2), "{}", stderr_str(&out));
        let err = stderr_str(&out);
        assert!(err.contains("reserved"), "{reserved}: {err}");
        assert!(err.contains(reserved), "{reserved}: {err}");
    }
}

// ---------------------------------------------------------------------------
// CLI-level negative sweep (brief §6 item 3 through the product binary)
// ---------------------------------------------------------------------------

/// The pinned negative fixtures (M2 review F5 set). Class-specific messages
/// are pinned in `tests/typecheck.rs::NEG_EXPECTED`; this sweep binds the
/// PRODUCT CLI to them: every fixture must exit 1 with a positioned
/// diagnostic, and a few representative signatures are re-checked here.
fn neg_fixtures() -> Vec<PathBuf> {
    let dir = fixtures("m2").join("neg");
    let mut v: Vec<_> = std::fs::read_dir(&dir)
        .unwrap_or_else(|e| panic!("missing {:?}: {e}", dir))
        .map(|r| r.unwrap().path())
        .filter(|p| p.extension().map(|e| e == "ml8").unwrap_or(false))
        .collect();
    v.sort();
    assert!(v.len() >= 30, "expected the full pinned negative set");
    v
}

#[test]
fn cli_negative_sweep_positioned_exit_1() {
    let mut checked = 0;
    for path in neg_fixtures() {
        let stem = path.file_stem().unwrap().to_string_lossy().into_owned();
        let out = Command::new(ml8_bin())
            .arg(&path)
            .output()
            .expect("run ml8");
        assert_eq!(
            out.status.code(),
            Some(1),
            "fixture {stem}: expected exit 1, got {:?}",
            out.status.code()
        );
        let err = stderr_str(&out);
        // Positioned: `<path>:<line>:<col>: <message>` on the first line.
        let first = err.lines().next().unwrap_or("");
        assert!(
            first.contains(&format!("{}:", path.display())),
            "fixture {stem}: diagnostic not positioned: {first}"
        );
        let after = first
            .rsplit_once(&format!("{}:", path.display()))
            .unwrap()
            .1;
        let mut parts = after.split(':');
        let line_ok = parts
            .next()
            .and_then(|s| s.parse::<u32>().ok())
            .is_some();
        let col_ok = parts.next().and_then(|s| s.parse::<u32>().ok()).is_some();
        assert!(
            line_ok && col_ok,
            "fixture {stem}: diagnostic not `path:line:col:`: {first}"
        );
        assert!(!parts.next().unwrap_or("").trim().is_empty(), "empty message");
        checked += 1;
    }
    assert_eq!(checked, neg_fixtures().len());
}

#[test]
fn cli_negative_signatures_reach_the_product_binary() {
    // Representative class signatures through the CLI (the full map lives in
    // tests/typecheck.rs): the string ceiling, mixed widths, non-exhaustive
    // match and the emit-stage frame budget.
    let wd = workdir("sig");
    let cases: &[(&str, &str, &str)] = &[
        (
            "ceiling.ml8",
            &format!("let main = fun () -> let s = \"{}\" in ()\n", "a".repeat(65_534)),
            "65533-byte representable content ceiling",
        ),
        ("widths.ml8", "let f (a : i8) (b : i16) = a + b\nlet main = fun () -> ()\n", "does not match"),
        (
            "exhaust.ml8",
            "type c = Red | Green\nlet f x = match x with | Red -> 1\nlet main = fun () -> ()\n",
            "non-exhaustive",
        ),
    ];
    for (name, src, want) in cases {
        let p = wd.join(name);
        std::fs::write(&p, src).unwrap();
        let out = Command::new(ml8_bin())
            .arg(&p)
            .output()
            .expect("run ml8");
        assert_eq!(out.status.code(), Some(1), "{name}: expected exit 1");
        let err = stderr_str(&out);
        assert!(err.contains(want), "{name}: expected `{want}` in: {err}");
        assert!(err.contains(&format!("{name}:")), "{name}: not positioned: {err}");
    }
}

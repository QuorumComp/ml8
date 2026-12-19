//! ml8 binary (M2/M4/M6): read a `.ml8` file, run the frontend (lex → layout →
//! LALRPOP parse) and then name resolution + HM type checking with
//! exhaustiveness (M2 — IMPLEMENTATION-PLAN). Success: exit 0, printing the
//! AST dump plus the inferred top-level types. Type errors: exit 1 with a
//! positioned (`path:line:col:`) diagnostic. Warnings (redundant patterns)
//! and leftover-constraint notes go to stderr (non-fatal).
//!
//! `ml8 --ast <file.ml8>` keeps the M1 parse-only mode (AST dump only) —
//! used to regenerate the golden dumps of fixtures that deliberately do not
//! typecheck (`tests/fixtures/pos/*`).
//!
//! `ml8 --emit-asm <file.ml8> [-o <out.rc8>] [--heap <n>]` (M4) compiles all
//! the way to monomorphic ASMotor source: the `.rc8` text goes to `-o <file>`
//! when given, otherwise to stdout (two positionals `--emit-asm <out> <in>`
//! also work). `--heap <n>` sets the allocator's BSS reservation in bytes
//! (default 32768; brief §3.3). Emit errors are positioned diagnostics on
//! stderr with exit 1.
//!
//! `ml8 build <file.ml8> [-o <out.np>] [--heap <n>] [--map <file>]
//! [--keep-asm] [extra.asm|extra.obj ...]` (M6 — the product surface) runs
//! the whole chain to a linked program image: `.ml8` → `.rc8` (stdlib
//! automatic via [`ml8::emit::compile_source`]) → `motorrc8` → `xlink` with
//! the firmware-app flags (`-chc8s -fhc800`, entry `Entry`, map file). Extra
//! hand-written `.asm` files are assembled to objects and extra `.obj`/`.o`
//! files are linked alongside (brief §3.4 — the extern boundary). The final
//! image lands at `-o <out>` or, by default, `<stem>.np` in the current
//! directory. Tool paths override with `ML8_MOTOR` / `ML8_XLINK` (default:
//! `motorrc8` / `xlink` from PATH).
//!
//! Build discipline (M4 disposition, brief §3.5): the tools are invoked with
//! `current_dir` set to a scratch build directory and RELATIVE artifact
//! names — xlink v1.3.4 mishandles absolute-path positional arguments (it
//! prints its usage and exits 0 without linking), so the driver also guards
//! that the produced image exists and is non-empty. `--map <file>` copies
//! the linker map out; `--keep-asm` additionally keeps the intermediate
//! `.rc8`, objects and map next to the output.
//!
//! Exit codes (all modes): 0 success; 1 a compile diagnostic (positioned,
//! stderr); 2 usage, I/O or external-tool failure.
//!
//! The whole frontend runs on a large-stack worker thread (F1): the passes
//! recurse once per AST nesting level (accepted programs have depth ≤ 256,
//! brief §3.7) and debug-build frames are large. The emitter runs the same
//! pattern internally (its own scoped worker; see `src/emit/mod.rs`).

use ml8::span::Lines;
use ml8::FrontError;

/// Stack size for the CLI worker (matches [`ml8::infer::TYPECHECK_STACK_SIZE`];
/// the typechecker also spawns its own large-stack worker internally).
const CLI_STACK_SIZE: usize = 32 * 1024 * 1024;

/// One parsed command line.
enum Mode {
    /// Default: parse + typecheck, print the dump and inferred types.
    Check,
    /// `--ast`: parse only, print the AST dump.
    Ast,
    /// `--emit-asm`: full pipeline, write the `.rc8` text (file or stdout).
    Emit { output: Option<String>, heap: Option<u32> },
    /// `build`: full chain to a linked program image (M6 product surface).
    Build(Box<BuildArgs>),
}

/// The parsed `ml8 build` subcommand line.
struct BuildArgs {
    /// The `.ml8` source.
    source: String,
    /// `-o <out.np>` — the delivered image path (default `<stem>.np`).
    output: Option<String>,
    /// `--heap <n>` — allocator BSS reservation in bytes.
    heap: Option<u32>,
    /// `--map <file>` — copy the linker map here.
    map: Option<String>,
    /// `--keep-asm` — keep the intermediate `.rc8`/objects/map next to the output.
    keep_asm: bool,
    /// Extra hand-written `.asm`/`.obj`/`.o` files linked alongside.
    extras: Vec<String>,
}

fn usage() -> ! {
    eprintln!("usage: ml8 <file.ml8>                       parse + typecheck; print the AST dump and inferred types");
    eprintln!("       ml8 --ast <file.ml8>                 parse only; print the AST dump (M1 mode, golden regeneration)");
    eprintln!("       ml8 --emit-asm <file.ml8> [-o <out.rc8>] [--heap <n>]");
    eprintln!("                                           full compile to monomorphic ASMotor source");
    eprintln!("       ml8 build <file.ml8> [-o <out.np>] [--heap <n>] [--map <file>] [--keep-asm] [extra.asm|extra.obj ...]");
    eprintln!("                                           full chain to a linked program image (motorrc8 + xlink)");
    std::process::exit(2);
}

/// Parse the arguments after the `build` subcommand word.
fn parse_build_args(args: &[String]) -> Mode {
    let mut a = BuildArgs {
        source: String::new(),
        output: None,
        heap: None,
        map: None,
        keep_asm: false,
        extras: vec![],
    };
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-o" | "--output" => match args.get(i + 1) {
                Some(f) => {
                    a.output = Some(f.clone());
                    i += 1;
                }
                None => usage(),
            },
            "--map" => match args.get(i + 1) {
                Some(f) => {
                    a.map = Some(f.clone());
                    i += 1;
                }
                None => usage(),
            },
            "--heap" => match args.get(i + 1) {
                Some(v) => match v.parse::<u32>() {
                    Ok(n) => {
                        a.heap = Some(n);
                        i += 1;
                    }
                    Err(_) => {
                        eprintln!("ml8: --heap expects a byte count (got `{v}`)");
                        usage();
                    }
                },
                None => usage(),
            },
            "--keep-asm" => a.keep_asm = true,
            other => {
                // M6 review minor 1: an unknown `-`-prefixed option is a
                // usage error — never misread as an extra file (which would
                // surface later as a file-IO/extension error).
                if other.starts_with('-') {
                    eprintln!("ml8 build: unknown option `{other}`");
                    usage();
                }
                if a.source.is_empty() {
                    a.source = other.to_string();
                } else {
                    a.extras.push(other.to_string());
                }
            }
        }
        i += 1;
    }
    if a.source.is_empty() {
        eprintln!("ml8 build: missing the .ml8 source file");
        usage();
    }
    Mode::Build(Box::new(a))
}

fn parse_args(args: &[String]) -> (Mode, String) {
    // The `build` subcommand intercepts the first word (M6 product surface);
    // every other mode keeps its historical grammar untouched.
    if args.first().map(|s| s.as_str()) == Some("build") {
        return (parse_build_args(&args[1..]), String::new());
    }
    let mut mode: Option<Mode> = None;
    let mut pos: Vec<String> = vec![];
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--ast" => {
                if mode.is_some() {
                    eprintln!("ml8: --ast and --emit-asm cannot be combined");
                    usage();
                }
                mode = Some(Mode::Ast);
            }
            "--emit-asm" => {
                if mode.is_some() {
                    eprintln!("ml8: --ast and --emit-asm cannot be combined");
                    usage();
                }
                mode = Some(Mode::Emit { output: None, heap: None });
            }
            "-o" | "--output" => match args.get(i + 1) {
                Some(f) => {
                    match &mut mode {
                        Some(Mode::Emit { output, .. }) => *output = Some(f.clone()),
                        _ => {
                            eprintln!("ml8: -o belongs to --emit-asm");
                            usage();
                        }
                    }
                    i += 1;
                }
                None => usage(),
            },
            "--heap" => match args.get(i + 1) {
                Some(v) => match v.parse::<u32>() {
                    Ok(n) => {
                        match &mut mode {
                            Some(Mode::Emit { heap, .. }) => *heap = Some(n),
                            _ => {
                                eprintln!("ml8: --heap belongs to --emit-asm");
                                usage();
                            }
                        }
                        i += 1;
                    }
                    Err(_) => {
                        eprintln!("ml8: --heap expects a byte count (got `{v}`)");
                        usage();
                    }
                },
                None => usage(),
            },
            other => pos.push(other.to_string()),
        }
        i += 1;
    }
    let mode = mode.unwrap_or(Mode::Check);
    match (&mode, pos.as_slice()) {
        (Mode::Emit { output: None, heap }, [out, input]) => {
            // `--emit-asm <out> <in>` form.
            (
                Mode::Emit { output: Some(out.clone()), heap: *heap },
                input.clone(),
            )
        }
        (_, []) | (_, [_, _, ..]) => usage(),
        _ => (mode, pos[0].clone()),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (mode, path) = parse_args(&args);
    // F1: run on a worker with an explicit large stack so the deep
    // recursion of every accepted program is safe in any profile.
    let result = std::thread::Builder::new()
        .stack_size(CLI_STACK_SIZE)
        .spawn(move || run(&path, mode))
        .expect("spawn ml8 CLI thread")
        .join();
    if let Err(payload) = result {
        std::panic::resume_unwind(payload);
    }
}

fn run(path: &str, mode: Mode) {
    if let Mode::Build(a) = &mode {
        run_build(a);
        return;
    }
    let src = match std::fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("{path}: {e}");
            std::process::exit(2);
        }
    };
    match mode {
        Mode::Emit { output, heap } => {
            let heap = heap.unwrap_or(ml8::emit::DEFAULT_HEAP_SIZE);
            let asm = match ml8::emit::compile_source(&src, heap) {
                Ok(a) => a,
                Err(e) => {
                    let lines = Lines::new(&src);
                    let (line, col) = lines.locate_in(&src, e.span.start);
                    eprintln!("{path}:{line}:{col}: {e}");
                    std::process::exit(1);
                }
            };
            match output {
                Some(file) => {
                    if let Err(e) = std::fs::write(&file, asm) {
                        eprintln!("{file}: {e}");
                        std::process::exit(2);
                    }
                }
                None => print!("{asm}"),
            }
            return;
        }
        Mode::Ast | Mode::Check => {}
        Mode::Build(_) => unreachable!("build mode returns before the source load"),
    }
    let ast_only = matches!(mode, Mode::Ast);
    let lines = Lines::new(&src);
    let prog = match ml8::parse_program(&src) {
        Ok(p) => p,
        Err(err) => {
            let off = err.offset();
            let (line, col) = lines.locate_in(&src, off);
            eprintln!("{path}:{line}:{col}: {}", describe(&err));
            std::process::exit(1);
        }
    };
    if ast_only {
        println!("{}", ml8::ast::dump_program(&prog));
        return;
    }
    match ml8::infer::typecheck_program(&prog) {
        Ok(typed) => {
            println!("{}", ml8::ast::dump_program(&prog));
            println!("--- inferred types ---");
            print!("{}", typed.summary());
            // Warnings and M3 leftover-constraint notes: stderr, non-fatal.
            for w in &typed.warnings {
                let (line, col) = lines.locate_in(&src, w.span.start);
                eprintln!("{path}:{line}:{col}: warning[{}]: {}", w.kind, w.msg);
            }
            for r in &typed.residual_constraints {
                let (line, col) = lines.locate_in(&src, r.span.start);
                let decl = match r.decl_idx {
                    Some(i) => format!("#{i}"),
                    None => "entry-point check".to_string(),
                };
                eprintln!(
                    "{path}:{line}:{col}: note: leftover {} constraint (decl {decl}) — M3 must check it at monomorphization",
                    r.kind.name()
                );
            }
        }
        Err(err) => {
            let (line, col) = lines.locate_in(&src, err.span.start);
            eprintln!("{path}:{line}:{col}: {}", err.msg);
            std::process::exit(1);
        }
    }
}

/// The `build` subcommand (M6 task 1): `.ml8` → `.rc8` → `motorrc8` →
/// `xlink` → a linked program image. Every tool invocation uses `current_dir`
/// + RELATIVE artifact names inside a scratch directory — xlink v1.3.4
/// mishandles absolute-path positional arguments (M4 disposition) — and the
/// produced image is guarded to exist and be non-empty (the usage-and-exit-0
/// quirk). Exit codes: 1 = compile diagnostic (positioned), 2 = usage/IO/tool
/// failure.
fn run_build(a: &BuildArgs) {
    use std::process::Command;

    let src_path = std::path::Path::new(&a.source);
    let stem = match src_path.file_stem().and_then(|s| s.to_str()) {
        Some(s) => s.to_string(),
        None => {
            eprintln!("ml8 build: cannot derive an output stem from `{}`", a.source);
            std::process::exit(2);
        }
    };
    let motor =
        std::env::var("ML8_MOTOR").unwrap_or_else(|_| "motorrc8".to_string());
    let xlink =
        std::env::var("ML8_XLINK").unwrap_or_else(|_| "xlink".to_string());

    // Scratch build directory (unique per run; cleaned up at the end).
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let wd = std::env::temp_dir().join(format!(
        "ml8-build-{}-{nanos}-{}",
        std::process::id(),
        stem
    ));
    if let Err(e) = std::fs::create_dir_all(&wd) {
        eprintln!("ml8 build: cannot create {}: {e}", wd.display());
        std::process::exit(2);
    }

    // Compile: .ml8 → self-contained .rc8 (stdlib automatic).
    let src = match std::fs::read_to_string(src_path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("{}: {e}", a.source);
            std::fs::remove_dir_all(&wd).ok();
            std::process::exit(2);
        }
    };
    let heap = a.heap.unwrap_or(ml8::emit::DEFAULT_HEAP_SIZE);
    let asm = match ml8::emit::compile_source(&src, heap) {
        Ok(s) => s,
        Err(e) => {
            let lines = Lines::new(&src);
            let (line, col) = lines.locate_in(&src, e.span.start);
            eprintln!("{}:{line}:{col}: {e}", a.source);
            std::fs::remove_dir_all(&wd).ok();
            std::process::exit(1);
        }
    };
    let rc8_name = format!("{stem}.rc8");
    if let Err(e) = std::fs::write(wd.join(&rc8_name), asm) {
        eprintln!("{}: {e}", wd.join(&rc8_name).display());
        std::fs::remove_dir_all(&wd).ok();
        std::process::exit(2);
    }

    // Stage the extra files (flattened basenames; assemble the .asm ones).
    // Returns the object names in link order (main first).
    // M6 review minor 2: a hand-written extra must not carry a RESERVED
    // build-artifact basename — the build dir holds `{stem}.rc8` /
    // `{stem}.o` / `{stem}.np` / `{stem}.map` by construction, so such an
    // extra would collide with (or silently replace) a main artifact.
    let reserved: Vec<String> = vec![
        format!("{stem}.rc8"),
        format!("{stem}.o"),
        format!("{stem}.np"),
        format!("{stem}.map"),
    ];
    let mut objs = vec![format!("{stem}.o")];
    let run_tool = |cmd: &str, args: &[&str], what: &str| -> Result<(), ()> {
        let out = Command::new(cmd)
            .current_dir(&wd)
            .args(args)
            .output()
            .map_err(|e| {
                eprintln!("ml8 build: cannot run {cmd} ({what}): {e}");
            });
        match out {
            Ok(o) if o.status.success() => Ok(()),
            Ok(o) => {
                eprintln!("ml8 build: {cmd} failed ({what}): {}", args.join(" "));
                eprint!("{}", String::from_utf8_lossy(&o.stderr));
                Err(())
            }
            Err(()) => Err(()),
        }
    };
    for extra in &a.extras {
        let p = std::path::Path::new(extra);
        let name = match p.file_name().and_then(|s| s.to_str()) {
            Some(n) => n.to_string(),
            None => {
                eprintln!("ml8 build: bad extra file `{extra}`");
                std::fs::remove_dir_all(&wd).ok();
                std::process::exit(2);
            }
        };
        if reserved.iter().any(|r| *r == name) {
            eprintln!(
                "ml8 build: extra file `{extra}` collides with the reserved build artifact `{name}` of the main source `{}` — rename the extra",
                a.source
            );
            std::fs::remove_dir_all(&wd).ok();
            std::process::exit(2);
        }
        let dest = wd.join(&name);
        if dest.exists() {
            eprintln!("ml8 build: extra file name collision in the build dir: {name}");
            std::fs::remove_dir_all(&wd).ok();
            std::process::exit(2);
        }
        if let Err(e) = std::fs::copy(p, &dest) {
            eprintln!("{extra}: {e}");
            std::fs::remove_dir_all(&wd).ok();
            std::process::exit(2);
        }
        match dest.extension().and_then(|e| e.to_str()) {
            Some("asm") => {
                let obj = dest.with_extension("o");
                let obj_name = obj.file_name().unwrap().to_string_lossy().into_owned();
                let asm_name = name.clone();
                if run_tool(&motor, &["-o", &obj_name, &asm_name], "assembling extra").is_err() {
                    std::fs::remove_dir_all(&wd).ok();
                    std::process::exit(2);
                }
                if !obj.exists() || std::fs::metadata(&obj).map(|m| m.len() == 0).unwrap_or(true) {
                    eprintln!("ml8 build: motorrc8 produced no object for {extra}");
                    std::fs::remove_dir_all(&wd).ok();
                    std::process::exit(2);
                }
                objs.push(obj_name);
            }
            Some("obj") | Some("o") => objs.push(name),
            _ => {
                eprintln!(
                    "ml8 build: extra file `{extra}` is neither .asm nor .obj/.o — nothing to link"
                );
                std::fs::remove_dir_all(&wd).ok();
                std::process::exit(2);
            }
        }
    }

    // Assemble the generated source.
    let obj_name = format!("{stem}.o");
    if run_tool(&motor, &["-o", &obj_name, &rc8_name], "assembling").is_err() {
        std::fs::remove_dir_all(&wd).ok();
        std::process::exit(2);
    }
    if !wd.join(&obj_name).exists() {
        eprintln!("ml8 build: motorrc8 produced no object for {rc8_name}");
        std::fs::remove_dir_all(&wd).ok();
        std::process::exit(2);
    }

    // Link: firmware-app flags, entry `Entry`, map file (brief §3.5).
    let np_name = format!("{stem}.np");
    let map_name = format!("{stem}.map");
    let mut link_args: Vec<&str> = vec![
        "-chc8s",
        "-fhc800",
        "-sEntry",
        "-m",
        &map_name,
        "-o",
        &np_name,
    ];
    link_args.extend(objs.iter().map(|s| s.as_str()));
    if run_tool(&xlink, &link_args, "linking").is_err() {
        std::fs::remove_dir_all(&wd).ok();
        std::process::exit(2);
    }
    // The xlink 1.3.4 usage-and-exit-0 quirk guard: the image must exist.
    let np_tmp = wd.join(&np_name);
    match std::fs::metadata(&np_tmp) {
        Ok(m) if m.len() > 0 => {}
        _ => {
            eprintln!("ml8 build: xlink produced no program image ({np_name} missing or empty)");
            std::fs::remove_dir_all(&wd).ok();
            std::process::exit(2);
        }
    }

    // Deliver: the image at `-o` or `<stem>.np` in the current directory;
    // optionally the map and (with `--keep-asm`) the intermediates.
    let dest = match &a.output {
        Some(o) => std::path::PathBuf::from(o),
        None => std::path::Path::new(&np_name).to_path_buf(),
    };
    if let Some(parent) = dest.parent() {
        if !parent.as_os_str().is_empty() {
            let _ = std::fs::create_dir_all(parent);
        }
    }
    let mut fail = false;
    if let Err(e) = std::fs::copy(&np_tmp, &dest) {
        eprintln!("{}: {e}", dest.display());
        fail = true;
    }
    let keep_dir = dest
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .map(|p| p.to_path_buf())
        .unwrap_or_else(|| std::path::PathBuf::from("."));
    if let Some(m) = &a.map {
        if let Err(e) = std::fs::copy(wd.join(&map_name), m) {
            eprintln!("{}: {e}", m);
            fail = true;
        }
    }
    if a.keep_asm && !fail {
        let intermediates: Vec<String> = std::fs::read_dir(&wd)
            .map(|rd| {
                rd.filter_map(|e| e.ok())
                    .map(|e| e.file_name().to_string_lossy().into_owned())
                    .filter(|n| n.ends_with(".rc8") || n.ends_with(".o") || n.ends_with(".map"))
                    .collect()
            })
            .unwrap_or_default();
        for n in &intermediates {
            if let Err(e) = std::fs::copy(wd.join(n), keep_dir.join(n)) {
                eprintln!("{}: {e}", keep_dir.join(n).display());
                fail = true;
            }
        }
    }
    let _ = std::fs::remove_dir_all(&wd);
    if fail {
        std::process::exit(2);
    }
    println!("{}", dest.display());
}

fn describe(err: &FrontError<'_>) -> String {
    match err {
        FrontError::Lex(e) => format!("lex error: {}", e.msg),
        FrontError::Layout(e) => format!("layout error: {}", e.msg),
        FrontError::Nesting(e) => format!(
            "AST nesting depth {} exceeds the limit {}",
            e.depth, e.limit
        ),
        FrontError::Parse(pe) => {
            use lalrpop_util::ParseError::*;
            match pe {
                UnrecognizedToken { token, expected } => {
                    format!(
                        "syntax error: unexpected {} (expected {})",
                        token.1.name(),
                        expected.join(", ")
                    )
                }
                UnrecognizedEof { expected, .. } => {
                    format!(
                        "syntax error: unexpected end of input (expected {})",
                        expected.join(", ")
                    )
                }
                ExtraToken { token } => format!("syntax error: extra token {}", token.1.name()),
                InvalidToken { location } => format!("syntax error: invalid token at byte {location}"),
                User { error } => format!("syntax error: {error:?}"),
            }
        }
    }
}
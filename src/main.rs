//! ml8 binary (M2/M4): read a `.ml8` file, run the frontend (lex → layout →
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
}

fn usage() -> ! {
    eprintln!("usage: ml8 <file.ml8>                       parse + typecheck; print the AST dump and inferred types");
    eprintln!("       ml8 --ast <file.ml8>                 parse only; print the AST dump (M1 mode, golden regeneration)");
    eprintln!("       ml8 --emit-asm <file.ml8> [-o <out.rc8>] [--heap <n>]");
    eprintln!("                                           full compile to monomorphic ASMotor source");
    std::process::exit(2);
}

fn parse_args(args: &[String]) -> (Mode, String) {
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
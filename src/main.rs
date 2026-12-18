//! ml8 binary (M2): read a `.ml8` file, run the frontend (lex → layout →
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
//! The whole frontend runs on a large-stack worker thread (F1): the passes
//! recurse once per AST nesting level (accepted programs have depth ≤ 256,
//! brief §3.7) and debug-build frames are large. The real compile driver
//! (`.ml8` → `.rc8`, `--heap`, …) lands in M6.

use ml8::span::Lines;
use ml8::FrontError;

/// Stack size for the CLI worker (matches [`ml8::infer::TYPECHECK_STACK_SIZE`];
/// the typechecker also spawns its own large-stack worker internally).
const CLI_STACK_SIZE: usize = 32 * 1024 * 1024;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let work = match args.as_slice() {
        [path] => Some((path.clone(), false)),
        [flag, path] if flag == "--ast" => Some((path.clone(), true)),
        _ => None,
    };
    match work {
        Some((path, ast_only)) => {
            // F1: run on a worker with an explicit large stack so the deep
            // recursion of every accepted program is safe in any profile.
            let result = std::thread::Builder::new()
                .stack_size(CLI_STACK_SIZE)
                .spawn(move || run(&path, ast_only))
                .expect("spawn ml8 CLI thread")
                .join();
            if let Err(payload) = result {
                std::panic::resume_unwind(payload);
            }
        }
        None => {
            eprintln!("usage: ml8 <file.ml8>         parse + typecheck; print the AST dump and inferred types");
            eprintln!("       ml8 --ast <file.ml8>   parse only; print the AST dump (M1 mode, golden regeneration)");
            std::process::exit(2);
        }
    }
}

fn run(path: &str, ast_only: bool) {
    let src = match std::fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("{path}: {e}");
            std::process::exit(2);
        }
    };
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
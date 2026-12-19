//! ml8 compiler frontend + typechecker + M3 middle end (M1–M3b): source →
//! lexer → layout pass → LALRPOP parser → AST with spans (DESIGN-BRIEF
//! §3.7), then name resolution + Hindley–Milner type inference with
//! integer-kind defaulting, equality-safe/ordered constraints and
//! exhaustiveness (`infer`, `types`, `unify`, `exhaust`), then the M3
//! pipeline: monomorphization ([`mono`]), closure conversion / arity
//! analysis / tail marks ([`closure`]) and the RC ownership pass ([`rc`]).
//! [`compile_to_core`] runs the whole chain; the emit stage (ASMotor text)
//! lands in M4–M6 per IMPLEMENTATION-PLAN.md.

pub mod ast;
pub mod closure;
pub mod core;
pub mod emit;
pub mod exhaust;
pub mod infer;
pub mod layout;
pub mod lexer;
pub mod mono;
pub mod rc;
pub mod span;
pub mod stdlib;
pub mod types;
pub mod unify;

// The LALRPOP-generated parser (parser of record — no fallback parser,
// DESIGN-BRIEF §3.7). Generated into OUT_DIR/parser.rs by build.rs; never
// hand-edited. The generated file sits outside the Clippy gate surface
// (docs/IMPLEMENTATION.md lint policy): LALRPOP's embedded `#[allow]` blocks
// do not cover every generated shape (measured: `vec_box`, `type_complexity`),
// so `clippy::all` is allowed here at the module boundary. The one known
// rustc warning in the generated file (`unreachable_code` — LALRPOP's
// `map_err` shape) stays visible in plain rustc builds and is silenced only
// under Clippy, where `-D warnings` would otherwise fail on generated code.
#[allow(clippy::all)]
#[cfg_attr(clippy, allow(unreachable_code))]
mod generated {
    use lalrpop_util::lalrpop_mod;
    lalrpop_mod!(pub parser);
}
pub use generated::parser;

use std::convert::Infallible;

use crate::ast::{Program, DepthError, MAX_NESTING_DEPTH};
use crate::core::{CoreError, CoreProgram};
use crate::lexer::{LexError, Tok};
use crate::layout::LayoutError;
use crate::span::Lines;

/// Stack size for every ml8 worker thread (frontend, middle end, emitter and
/// CLI). The passes recurse per AST/Core nesting level; 32 MiB keeps accepted
/// programs safe in debug builds (DESIGN-BRIEF §3.7, IMPLEMENTATION-PLAN M1/M3).
pub const WORKER_STACK_SIZE: usize = 32 * 1024 * 1024;

/// Run `work` on a scoped large-stack worker and propagate its result (and any
/// panic) to the caller. `stage` names the worker in the spawn-failure message
/// (for example `"typechecker"`, `"emit"`).
pub fn on_worker<T, F>(stage: &'static str, work: F) -> T
where
    T: Send,
    F: FnOnce() -> T + Send,
{
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(WORKER_STACK_SIZE)
            .spawn_scoped(s, work)
            // `unwrap_or_else` keeps the stage-specific message (and the
            // error's Debug tail, exactly as `expect` renders it) while
            // formatting lazily — only a spawn failure pays for it.
            .unwrap_or_else(|e| panic!("spawn ml8 {stage} thread: {e:?}"))
            .join()
            .unwrap_or_else(|payload| std::panic::resume_unwind(payload))
    })
}

/// The full M3 pipeline: typed program → monomorphized Core
/// ([`mono::lower_to_core`]) → closure conversion / arity analysis /
/// tail-call marks + ABI metadata ([`closure::closure_convert`]) → RC
/// ownership operations + destructor/equality plans ([`rc::rc_pass`]) — the
/// final M4-ready [`CoreProgram`].
///
/// The first error wins (the pipeline's report-first-error policy). Each
/// stage stays public and individually usable; [`mono::lower_to_core`]
/// remains the M3a entry point (its output keeps the placeholder ABI and
/// empty [`crate::core::RcTables`]).
pub fn compile_to_core(prog: &infer::TypedProgram) -> Result<CoreProgram, CoreError> {
    let core = mono::lower_to_core(prog)?;
    let core = closure::closure_convert(core)?;
    let core = rc::rc_pass(core)?;
    Ok(core)
}

/// A frontend failure. The pipeline reports the first error only
/// (lex → layout → parse → depth guard, in that order).
#[derive(Debug)]
pub enum FrontError<'src> {
    Lex(LexError),
    Layout(LayoutError),
    Parse(lalrpop_util::ParseError<usize, Tok<'src>, Infallible>),
    /// AST nesting beyond [`MAX_NESTING_DEPTH`] — a clean diagnostic instead
    /// of a stack-overflow crash (later passes rely on the bound).
    Nesting(DepthError),
}

impl<'src> FrontError<'src> {
    /// Byte offset the error points at (best effort, for diagnostics).
    pub fn offset(&self) -> usize {
        match self {
            FrontError::Lex(e) => e.span.start,
            FrontError::Layout(e) => e.span.start,
            FrontError::Nesting(e) => e.span.start,
            FrontError::Parse(lalrpop_util::ParseError::InvalidToken { location }) => *location,
            FrontError::Parse(lalrpop_util::ParseError::UnrecognizedToken { token, .. }) => token.0,
            FrontError::Parse(lalrpop_util::ParseError::UnrecognizedEof { location, .. }) => *location,
            FrontError::Parse(lalrpop_util::ParseError::ExtraToken { token }) => token.0,
            FrontError::Parse(lalrpop_util::ParseError::User { .. }) => 0,
        }
    }
}

/// Run the M1 frontend over `src`: tokenise, apply the normative layout
/// rules (DESIGN-BRIEF §4), parse, and return the AST. The parsed AST is then
/// checked against the nesting budget (256): deeper input is rejected with a
/// positioned diagnostic so that the recursive AST dump and every later pass
/// (M2–M4) stay safe on accepted programs.
pub fn parse_program(src: &str) -> Result<Program, FrontError<'_>> {
    let lexed = lexer::lex(src).map_err(FrontError::Lex)?;
    let lines = Lines::new(src);
    let stream = layout::layout(&lexed, src, &lines).map_err(FrontError::Layout)?;
    let parser = parser::ProgramParser::new();
    let program = parser.parse(stream).map_err(FrontError::Parse)?;
    match crate::ast::check_nesting_depth(&program, MAX_NESTING_DEPTH) {
        Ok(()) => Ok(program),
        Err(e) => {
            // The rejected AST may be arbitrarily deep, and dropping it
            // recursively would overflow the stack — the very crash the
            // depth guard exists to prevent. Leak the rejected program
            // instead: ml8 is a batch compiler, the program is refused
            // anyway, and accepted programs (depth ≤ 256) drop safely.
            std::mem::forget(program);
            Err(FrontError::Nesting(e))
        }
    }
}
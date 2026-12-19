//! Name resolution + Hindley–Milner type inference over the AST, producing
//! the typed AST that is the M2→M3/M4 interface (M2 — IMPLEMENTATION-PLAN
//! tasks 1, 3–5; DESIGN-BRIEF §3.1–§3.2).
//!
//! # What this module does
//!
//! - **Name resolution / scoping** (task 1): top-level names are in scope
//!   only after their declaration (source order); a forward reference to a
//!   later top-level value *or type* is an error; `let rec … and …` groups
//!   (top-level only) are mutually in scope within themselves and are
//!   function-only; `type … and …` groups likewise. Duplicate top-level
//!   value names, duplicate type names and duplicate constructor names are
//!   errors; prelude names/types/constructors and the 12 compiler namespaces
//!   are reserved at top level. Local shadowing is allowed. The 12 namespaces
//!   are qualified-access-only (`List.map`, `raw.peek8`): a namespace name
//!   used as a value is an error, unknown namespace/member is an error.
//! - **Types/unification** (tasks 2–3, in [`crate::types`] /
//!   [`crate::unify`]): union-find with occurs check; integer-kind
//!   metavariables for literals and the operators `+ - * / mod land lor
//!   lxor lsl lsr asr` (one shared integer kind per operator — not
//!   width-polymorphic), defaulting to `i8` at each let-generalization
//!   boundary and at top-level finalisation; integer-literal range
//!   obligations checked against the final signed/unsigned type after
//!   defaulting; equality-safe / ordered constraint records carried on
//!   schemes, checked concrete in M2, leftovers handed to M3.
//! - **Inference** (task 4): HM over the AST with optional annotations —
//!   annotations are checked by ordinary unification (their type variables
//!   are ordinary variables scoped to the enclosing definition; no rigid
//!   skolems, no higher-rank in v1). `let`-polymorphism via level-based
//!   generalization (only variables born inside the binding are quantified —
//!   so `let f g = let h = g in h 1; h true` stays monomorphic in `g`).
//!   `let rec` groups are monomorphic inside (polymorphic recursion is
//!   rejected with a diagnostic); curried functions; application;
//!   constructors (a bare non-nullary constructor is an error — nullary
//!   constructors are values); tuples/lists/cons/unit/negative literals;
//!   if/match/fun/blocks/sequences/assignment; operators/conversions/
//!   namespaces; `main : unit -> unit` required; `extern` scalar-only and
//!   monomorphic; `let mutable` requires its `: t` annotation, is
//!   monomorphic, and assignment `g <- e` accepts only a bare `Ident` naming
//!   a top-level mutable global (result `unit`, RHS must equal `t`).
//! - **Exhaustiveness** (task 5, in [`crate::exhaust`]): non-exhaustive
//!   match = compile error with a witness description; integer/char/string
//!   literal matches require a wildcard/variable catch-all; `bool` is
//!   enumerable; `unit` single; lists complete with `[]`/`::`; redundant
//!   patterns warn (non-fatal, spanned); parameter-pattern irrefutability
//!   rides the same machinery.
//!
//! # The typed AST / M3 interface
//!
//! [`TypedProgram`] is what M3 consumes:
//! - every expression node carries its inferred type ([`TypedE::ty`]);
//! - every name reference is resolved ([`RefTarget`]: local slot / top-level
//!   id / mutable-global id / extern id / constructor / namespace member);
//! - every application classifies its callee ([`Callee`]) — M3's arity
//!   analysis and direct-call recognition start here;
//! - generalized bindings carry their [`Scheme`] (quantified variables +
//!   constraints) — [`TypedBinding::scheme`], [`TopValue`];
//! - integer literals/arithmetic carry resolved concrete integer types after
//!   defaulting (obligations are checked per declaration);
//! - operator kinds are the [`crate::ast::BinOp`]/[`crate::ast::UnaryOp`]
//!   tags on the typed nodes;
//! - pattern binders retain their local slot id ([`TPat::Var::slot`] /
//!   [`TPat::As::slot`] — M3 interface completion: monomorphization maps
//!   [`RefTarget::Local`] references to pattern binders without re-deriving
//!   the inference slot schedule);
//! - equality-safe/ordered constraints live on schemes
//!   ([`Scheme::constraints`]) and, for the cases M2 could not resolve, on
//!   [`TypedProgram::residual_constraints`] — **M3 must check those at
//!   instantiation/monomorphization**: a residual `(decl_idx, kind, var)`
//!   says the comparison at `span` imposed `kind` on a still-polymorphic
//!   variable; when M3 instantiates that variable with a concrete type it
//!   must verify EqSafe (no function value, no `file` anywhere inside) or
//!   Ordered (integer/`char`/`string` only) and fail compilation otherwise.
//!   M2 checks every instantiation it can see concretely (via the pending
//!   constraint table at each declaration's finalisation); what remains here
//!   is precisely the leftover polymorphic surface.
//! - spans are preserved on every node for diagnostics.
//!
//! Monomorphization/Core are NOT implemented here (that is M3).
//!
//! # Share-aware traversal discipline (M2 review F2) — binding for M3/M4
//!
//! [`crate::types::UType`] is a **shared DAG**, not a tree: structural children live
//! behind `Arc` and are cloned O(1); deep chain types (a `let t_k =
//! (t_{k-1}, …)` program, tuple-doubling chains) are represented in O(new
//! nodes), never O(2^size). Consequences for every later pass:
//! - never expand a type by cloning/recursing blindly — follow the
//!   [`crate::unify::Typer`] helpers (`resolve` short-circuits closed
//!   subtrees; the predicates `has_free_var` / `contains_fun_or_file` /
//!   `is_ordered_type`, `occurs`, `default_ints_in` and rendering are all
//!   share-aware with visited sets or caps);
//! - a fresh recursive walk over an unshared DAG is exponential in the
//!   chain depth — use a visited set keyed by [`crate::types::UType::node_ptr`];
//! - **diagnostics must render through [`crate::unify::Typer::render`]**
//!   (capped at `RENDER_CAP`): never build an unbounded type string;
//! - depth budget: accepted programs have AST nesting ≤ 256 (brief §3.7);
//!   passes may recurse per nesting level, and heavy passes should follow
//!   [`typecheck_program`]'s large-stack worker pattern (debug frames are
//!   fat). Variable-bound chains (not just AST depth) can be deeper in
//!   principle — the closed-node cache keeps the common ones O(1).

use std::collections::HashMap;

use crate::ast::Decl;
use crate::span::{Lines, Span};
use crate::stdlib;
use crate::types::{build_prelude, build_prelude_combined, Env, RefKind, Scheme, ValueInfo};
use crate::unify::{TypeError, Typer};

pub use typed::*;

mod conv;
mod decls;
mod expr;
mod generalize;
mod pat;
mod typed;

// ---------------------------------------------------------------------------
// The inference driver
// ---------------------------------------------------------------------------

pub struct Infer {
    typer: Typer,
    /// Root environment (top-level table + prelude). Expression inference
    /// receives scoped clones; only declaration processing mutates the root.
    env: Env,
    warnings: Vec<Warning>,
    top_values: Vec<TopValue>,
    residuals: Vec<ResidualConstraint>,
    next_slot: u32,
    /// M5: the stdlib file currently loading (None = user-code phase). While
    /// set, top-level declarations register under their internal
    /// `{ns}_{name}` global name, their bare names go into the env's
    /// file-local layer, and exported members land in the namespace table.
    stdlib_ctx: Option<StdlibCtx>,
}

/// M5: per-file stdlib loading state (diagnostics locate inside the
/// embedded source).
struct StdlibCtx {
    ns: &'static str,
    source: &'static str,
    lines: Lines,
}

/// Typecheck a parsed program: name resolution, HM inference with
/// defaulting/constraints/exhaustiveness. The first error wins (matching the
/// M1 frontend's report-first-error policy); warnings and leftover
/// constraints ride along in the [`TypedProgram`] on success.
///
/// Runs on a scoped worker thread with an explicit large stack (F1 — the
/// deep-recursion guarantee for accepted programs); the public API and
/// result are unchanged.
pub fn typecheck_program(program: &[Decl]) -> Result<TypedProgram, TypeError> {
    let owned: Vec<Decl> = program.to_vec();
    crate::on_worker("typechecker", move || typecheck_program_inner(&owned))
}

fn typecheck_program_inner(program: &[Decl]) -> Result<TypedProgram, TypeError> {
    let mut typer = Typer::new();
    let env = build_prelude(&mut typer);
    let mut inf = Infer {
        typer,
        env,
        warnings: vec![],
        top_values: vec![],
        residuals: vec![],
        next_slot: 0,
        stdlib_ctx: None,
    };
    let mut decls = Vec::with_capacity(program.len());
    for (idx, decl) in program.iter().enumerate() {
        let td = inf.check_decl(idx, decl)?;
        inf.finalize_decl(Some(idx))?;
        decls.push(td);
    }
    inf.check_main()?;
    // The main check may have transferred scheme constraints — finalise those
    // (no owning declaration: `decl_idx = None`, F6).
    inf.finalize_decl(None)?;
    Ok(inf.finish_program(decls))
}

// ---------------------------------------------------------------------------
// M5: the combined stdlib + user path
// ---------------------------------------------------------------------------

/// Typecheck the embedded stdlib plus `user_program` as ONE program
/// (M5 — DESIGN-BRIEF §3.7: the stdlib is written in ml8 and compiled by
/// the same compiler). The stdlib files load first in dependency order
/// ([`crate::stdlib::STDLIB_FILES`]); their top-level bindings become the
/// namespace members (qualified access resolves to the real definitions,
/// so monomorphization shares/specializes instances exactly like user
/// code). The `__ml8_*` primitive intrinsics are visible ONLY during the
/// stdlib load — user references are name-resolution errors. After the
/// load the member sets and schemes are verified against the expected §5
/// signature tables (a mismatch is a compile-time error).
///
/// `require_main` enforces the `main : unit -> unit` entry point (the CLI
/// and [`crate::emit::compile_source`] path); the stdlib-only check
/// (tests) passes `false`. Runs on the same scoped large-stack worker as
/// [`typecheck_program`].
pub fn typecheck_combined(user_program: &[Decl], require_main: bool) -> Result<TypedProgram, TypeError> {
    let owned: Vec<Decl> = user_program.to_vec();
    crate::on_worker("typechecker", move || typecheck_combined_inner(&owned, require_main))
}

fn typecheck_combined_inner(user_program: &[Decl], require_main: bool) -> Result<TypedProgram, TypeError> {
    let mut typer = Typer::new();
    // The combined prelude: `raw` installs as a builtin (runtime-owned);
    // the expected §5 tables ride along for the verification step.
    let (env, expected) = build_prelude_combined(&mut typer);
    let mut inf = Infer {
        typer,
        env,
        warnings: vec![],
        top_values: vec![],
        residuals: vec![],
        next_slot: 0,
        stdlib_ctx: None,
    };
    // -- the `__ml8_*` intrinsic layer (stdlib-load only) -------------------
    let mut intrinsics: HashMap<String, ValueInfo> = HashMap::new();
    for name in stdlib::PRIMITIVE_NAMES {
        let sig = stdlib::primitive_sig(name).expect("PRIMITIVE_NAMES and primitive_sig agree");
        intrinsics.insert(
            name.to_string(),
            ValueInfo { scheme: Scheme::mono(sig), kind: RefKind::Builtin, span: Span::default(), slot: 0 },
        );
        // Reserved against top-level redefinition in user code.
        inf.env.reserve(name);
    }
    inf.env.set_intrinsics(intrinsics);

    // -- the stdlib files, in load order -------------------------------------
    let mut decls: Vec<TypedDecl> = Vec::new();
    for file in stdlib::STDLIB_FILES {
        inf.load_stdlib_file(file, decls.len(), &mut decls)?;
    }

    // -- §5 signature verification (member sets + schemes) -------------------
    let loaded = inf.env.namespaces_view().clone();
    let problems = stdlib::verify_signatures(&loaded, &expected, &|ty| inf.typer.render(ty));
    if !problems.is_empty() {
        return Err(TypeError::new(
            Span::default(),
            format!(
                "stdlib signature verification failed ({} problem(s)):\n  {}",
                problems.len(),
                problems.join("\n  ")
            ),
        ));
    }

    // -- the loading layers close: user code never sees them -----------------
    inf.env.set_module_names(HashMap::new());
    inf.env.set_intrinsics(HashMap::new());

    // -- the user program (the normal path) -----------------------------------
    // Declaration indices are positions in the COMBINED vector: the stdlib
    // declarations occupy 0..user_base, the user's follow it (residual
    // constraints and warnings index into this vector).
    let user_base = decls.len();
    for (i, decl) in user_program.iter().enumerate() {
        let td = inf.check_decl(user_base + i, decl)?;
        inf.finalize_decl(Some(user_base + i))?;
        decls.push(td);
    }
    if require_main {
        inf.check_main()?;
    }
    inf.finalize_decl(None)?;
    Ok(inf.finish_program(decls))
}

impl Infer {
    /// Shared handoff tail for both typecheck entry points: resolve the typed
    /// AST for M3, retain the typer for on-demand rendering, and package the
    /// program. Declaration checking/verification has already happened by the
    /// time this runs, so the tail is identical on both paths.
    fn finish_program(&mut self, mut decls: Vec<TypedDecl>) -> TypedProgram {
        // Deeply resolve every node type so M3 sees concrete types (integer
        // kinds defaulted/unified away; only genuinely free, scheme-quantified
        // variables remain as variable ids).
        self.resolve_typed(&mut decls);
        let typer = std::mem::replace(&mut self.typer, Typer::new());
        TypedProgram {
            decls,
            top_values: std::mem::take(&mut self.top_values),
            warnings: std::mem::take(&mut self.warnings),
            residual_constraints: std::mem::take(&mut self.residuals),
            typer,
        }
    }
}

// ---------------------------------------------------------------------------
// Unit tests (the acceptance suite proper lives in tests/typecheck.rs)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use crate::types::{NAMESPACES, Prim, UType};

    use super::generalize::fold_fun;
    use super::*;

    #[test]
    fn parse_int_literal_cases() {
        assert_eq!(parse_int_literal("0"), 0);
        assert_eq!(parse_int_literal("42"), 42);
        assert_eq!(parse_int_literal("007"), 7);
        assert_eq!(parse_int_literal("-1"), -1);
        assert_eq!(parse_int_literal("-128"), -128);
        assert_eq!(parse_int_literal("127"), 127);
        assert_eq!(parse_int_literal("4294967295"), i128::from(u32::MAX));
        // Values beyond i128 map to the out-of-range sentinels (rejected for
        // every ml8 integer type); 1e23 fits i128 but not any ml8 type — the
        // range check handles it with the real value.
        let huge = "9".repeat(40);
        assert_eq!(parse_int_literal(&huge), i128::MAX);
        assert_eq!(parse_int_literal(&format!("-{huge}")), i128::MIN);
        assert_eq!(parse_int_literal("99999999999999999999999"), 99_999_999_999_999_999_999_999i128);
    }

    #[test]
    fn prelude_table_is_complete() {
        let mut typer = Typer::new();
        let env = build_prelude(&mut typer);
        // 30 integer-pair conversions + 2 char conversions + the lowercase
        // namespace `raw`.
        for name in ["i8_to_i16", "u8_to_i32", "i32_to_u8", "u16_to_i8", "char_to_u8", "u8_to_char", "raw"] {
            assert!(env.is_reserved(name), "reserved: {name}");
        }
        // Exactly 33 reserved names (32 conversions + `raw`).
        let mut reserved_count = 0;
        for s in ["i8", "i16", "i32", "u8", "u16", "u32"] {
            for d in ["i8", "i16", "i32", "u8", "u16", "u32"] {
                if s != d && env.is_reserved(&format!("{s}_to_{d}")) {
                    reserved_count += 1;
                }
            }
        }
        assert_eq!(reserved_count, 30);
        assert!(env.is_reserved("char_to_u8") && env.is_reserved("u8_to_char"));
        assert!(env.is_reserved("raw"));
        for ns in NAMESPACES {
            assert!(env.is_namespace_name(ns), "namespace {ns}");
            assert!(env.ns_members(ns).is_some(), "members {ns}");
        }
        assert!(env.ns_members("List").unwrap().contains_key("fold_left"));
        assert!(env.ns_members("raw").unwrap().contains_key("syscall"));
        assert!(env.ns_members("Sys").unwrap().contains_key("kernel_version"));
        // Prelude constructors.
        for c in ["[]", "::", "None", "Some", "Ok", "Error", "Protocol", "Timeout", "NotAvailable", "Format", "TooLarge", "Other"] {
            assert!(env.has_ctor(c), "ctor {c}");
        }
        // Prelude ADTs as named type constructors.
        for t in ["list", "option", "result", "sys_error"] {
            assert!(env.has_type_ctor(t), "type {t}");
        }
    }

    #[test]
    fn typed_ast_carries_resolved_integer_types() {
        let prog = crate::parse_program("let n = 5\nlet m = n + 1\nlet main = fun () -> ()").unwrap();
        let prog = typecheck_program(&prog).unwrap();
        // The literal's and the arithmetic's types are resolved to concrete
        // i8 in the handoff AST (defaulting made them concrete).
        let mut seen = 0;
        for d in &prog.decls {
            if let TypedDecl::Let { b, .. } = d {
                if b.name == "n" || b.name == "m" {
                    assert!(matches!(b.rhs.ty, UType::Prim(Prim::I8)), "{} : {:?}", b.name, b.rhs.ty);
                    seen += 1;
                }
            }
        }
        assert_eq!(seen, 2);
    }

    #[test]
    fn builtin_conversions_resolve_as_builtin_refs() {
        // Prelude conversions carry RefKind::Builtin and resolve to
        // `Callee::Builtin { name }` — never to a colliding top-level id.
        let prog = crate::parse_program("let w = i8_to_i16 5\nlet main = fun () -> ()").unwrap();
        let prog = typecheck_program(&prog).unwrap();
        let found = prog.decls.iter().any(|d| match d {
            TypedDecl::Let { b, .. } if b.name == "w" => match &b.rhs.node {
                TypedExpr::App { callee: Some(Callee::Builtin { name }), .. } => name == "i8_to_i16",
                _ => false,
            },
            _ => false,
        });
        assert!(found, "i8_to_i16 should resolve as a builtin callee");
    }

    #[test]
    fn fold_fun_builds_curried_chain() {
        let a = UType::Prim(Prim::I8);
        let b = UType::Prim(Prim::Bool);
        let r = UType::Prim(Prim::Unit);
        let ty = fold_fun(&[a.clone(), b.clone()], r.clone());
        assert!(matches!(ty, UType::Fun(_)));
    }
}

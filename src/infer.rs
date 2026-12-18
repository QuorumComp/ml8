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
//! [`UType`] is a **shared DAG**, not a tree: structural children live
//! behind `Arc` and are cloned O(1); deep chain types (a `let t_k =
//! (t_{k-1}, …)` program, tuple-doubling chains) are represented in O(new
//! nodes), never O(2^size). Consequences for every later pass:
//! - never expand a type by cloning/recursing blindly — follow the
//!   [`crate::unify::Typer`] helpers (`resolve` short-circuits closed
//!   subtrees; the predicates `has_free_var` / `contains_fun_or_file` /
//!   `is_ordered_type`, `occurs`, `default_ints_in` and rendering are all
//!   share-aware with visited sets or caps);
//! - a fresh recursive walk over an unshared DAG is exponential in the
//!   chain depth — use a visited set keyed by [`UType::node_ptr`];
//! - **diagnostics must render through [`crate::unify::Typer::render`]**
//!   (capped at `RENDER_CAP`): never build an unbounded type string;
//! - depth budget: accepted programs have AST nesting ≤ 256 (brief §3.7);
//!   passes may recurse per nesting level, and heavy passes should follow
//!   [`typecheck_program`]'s large-stack worker pattern (debug frames are
//!   fat). Variable-bound chains (not just AST depth) can be deeper in
//!   principle — the closed-node cache keeps the common ones O(1).

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use crate::ast::{
    Arm, BinOp, Decl, Expr, IfExpr, LetBinding, Pattern as APat, Type as AType, TypeDecl, UnaryOp,
};
use crate::exhaust::{self, NP};
use crate::span::{Lines, Span};
use crate::stdlib::{self, StdlibFile};
use crate::types::{
    build_prelude, build_prelude_combined, instantiate, instantiate_fields, AdtDef, ConstraintKind,
    CtorInfo, Env, Prim, RefKind, Scheme, UType, ValueInfo, VarKind, NAMESPACES,
};
use crate::unify::{ConstraintState, IntObligation, TypeError, Typer};

/// Maximum representable `string`/`bytes` content length (brief §3.1/§3.3:
/// a format ceiling from the 16-bit header, not an allocatability guarantee).
pub const MAX_CONTENT_LEN: usize = 65_533;

// ---------------------------------------------------------------------------
// Integer literal parsing
// ---------------------------------------------------------------------------

/// Parse an integer literal's text (digits, optionally `-`-prefixed for
/// patterns). Values too large for `i128` map to the corresponding sentinel
/// (`i128::MAX` / `i128::MIN`) — both are out of range for every ml8 integer
/// type, so the range check rejects them either way.
pub fn parse_int_literal(text: &str) -> i128 {
    let (neg, digits) = match text.strip_prefix('-') {
        Some(d) => (true, d),
        None => (false, text),
    };
    match digits.parse::<i128>() {
        Ok(v) => {
            if neg {
                -v
            } else {
                v
            }
        }
        Err(_) => {
            if neg {
                i128::MIN
            } else {
                i128::MAX
            }
        }
    }
}

// ---------------------------------------------------------------------------
// The typed AST (M3/M4 interface)
// ---------------------------------------------------------------------------

/// A typed expression: the node plus its inferred type.
#[derive(Clone, Debug)]
pub struct TypedE {
    pub node: TypedExpr,
    /// The inferred type (after unification; integer kinds are resolved by
    /// the boundary defaulting when the binding is generalized/finalised).
    pub ty: UType,
}

/// How an application's callee resolves (M3 dispatch / arity analysis).
/// Every application whose head is a name, constructor or qualified
/// namespace member carries a classification; computed heads
/// (parenthesised expressions such as `(fun x -> x) e`) carry `None` and M3
/// dispatches on the head node itself.
#[derive(Clone, Debug)]
pub enum Callee {
    Local { slot: u32 },
    Top { id: u32 },
    MutableGlobal { id: u32 },
    Extern { id: u32 },
    Ctor(Arc<CtorInfo>),
    /// A compiler-provided namespace member (`List.map`, `raw.peek8`, …) —
    /// populated from the `Qualified` head (M2 review F4).
    Namespace { ns: String, member: String },
    /// A flat prelude conversion (`i8_to_i16`, `char_to_u8`, …).
    Builtin { name: String },
}

/// How a value-name reference resolves. Namespace members are NOT a
/// `RefTarget`: they occur only as `Expr::Qualified` heads/bodies and carry
/// their resolution on [`TypedExpr::Qualified`] + [`Callee::Namespace`]
/// (the dead `RefTarget::Namespace` variant was removed — M2 review F4).
#[derive(Clone, Debug)]
pub enum RefTarget {
    /// Block-local binding (slot id assigned during inference).
    Local { slot: u32 },
    /// Immutable top-level user binding.
    Top { id: u32, name: String },
    /// Top-level `let mutable` global cell.
    MutableGlobal { id: u32, name: String },
    /// `extern` declaration (monomorphic, scalar-only).
    Extern { id: u32, name: String },
    /// A nullary constructor used as a value.
    Ctor(Arc<CtorInfo>),
    /// A compiler-provided builtin (a flat prelude conversion), resolved by
    /// name — M3/M4 map it to the runtime/stdlib symbol.
    Builtin { name: String },
}

impl RefTarget {
    pub fn callee(&self) -> Callee {
        match self {
            RefTarget::Local { slot } => Callee::Local { slot: *slot },
            RefTarget::Top { id, .. } => Callee::Top { id: *id },
            RefTarget::MutableGlobal { id, .. } => Callee::MutableGlobal { id: *id },
            RefTarget::Extern { id, .. } => Callee::Extern { id: *id },
            RefTarget::Ctor(c) => Callee::Ctor(c.clone()),
            RefTarget::Builtin { name } => Callee::Builtin { name: name.clone() },
        }
    }
}

/// `if … elif … else …`, typed.
#[derive(Clone, Debug)]
pub struct TypedIf {
    pub cond: TypedE,
    pub then_branch: TypedE,
    pub elifs: Vec<(TypedE, TypedE)>,
    pub else_branch: TypedE,
    pub span: Span,
}

/// One typed match arm.
#[derive(Clone, Debug)]
pub struct TypedArm {
    pub pat: TypedPat,
    pub body: TypedE,
    pub span: Span,
}

/// Typed expressions — the M1 AST shapes with resolution + types attached.
#[derive(Clone, Debug)]
pub enum TypedExpr {
    Unit(Span),
    Int { text: String, value: i128, span: Span },
    Str { value: Vec<u8>, span: Span },
    Char { value: u8, span: Span },
    Bool { value: bool, span: Span },
    /// A resolved variable / constructor / namespace-member reference.
    Var { target: RefTarget, span: Span },
    Qualified { ns: String, member: String, span: Span },
    Tuple { items: Vec<TypedE>, span: Span },
    List { items: Vec<TypedE>, span: Span },
    /// Application; `callee` classifies the head when it is a name/constructor
    /// (M3 recognizes saturated direct calls and constructor applications).
    App {
        head: Box<TypedE>,
        args: Vec<TypedE>,
        callee: Option<Callee>,
        span: Span,
    },
    Cons { head: Box<TypedE>, tail: Box<TypedE>, span: Span },
    Unary { op: UnaryOp, operand: Box<TypedE>, span: Span },
    Binary { op: BinOp, lhs: Box<TypedE>, rhs: Box<TypedE>, span: Span },
    /// Assignment to a top-level mutable global (the only assignable shape).
    Assign { global: String, global_id: u32, value: Box<TypedE>, span: Span },
    Sequence { lhs: Box<TypedE>, rhs: Box<TypedE>, span: Span },
    If(Box<TypedIf>),
    Match { scrutinee: Box<TypedE>, arms: Vec<TypedArm>, span: Span },
    Fun { params: Vec<TypedPat>, body: Box<TypedE>, span: Span },
    LetIn { binding: TypedBinding, body: Box<TypedE>, span: Span },
    Block { bindings: Vec<TypedBinding>, body: Box<TypedE>, span: Span },
    Annotated { expr: Box<TypedE>, ann: UType, span: Span },
}

/// A typed pattern (node + inferred type).
#[derive(Clone, Debug)]
pub struct TypedPat {
    pub node: TPat,
    pub ty: UType,
}

#[derive(Clone, Debug)]
pub enum TPat {
    Wild(Span),
    /// A variable binder. `slot` is the inference-assigned local slot id —
    /// the same id [`RefTarget::Local`] references carry (M3 handoff:
    /// monomorphization maps `Local{slot}` references to pattern binders;
    /// the slot is retained here so the mapping needs no re-derivation).
    Var { name: String, slot: u32, span: Span },
    LitInt { text: String, value: i128, span: Span },
    Char { value: u8, span: Span },
    Str { value: Vec<u8>, span: Span },
    Bool { value: bool, span: Span },
    Unit(Span),
    Ctor { ctor: Arc<CtorInfo>, args: Vec<TypedPat>, span: Span },
    Tuple { items: Vec<TypedPat>, span: Span },
    List { items: Vec<TypedPat>, span: Span },
    Cons { head: Box<TypedPat>, tail: Box<TypedPat>, span: Span },
    /// `p as x` — binds the whole matched value to `name`; `slot` is the
    /// binder's local slot id (see [`TPat::Var`]).
    As { pat: Box<TypedPat>, name: String, slot: u32, span: Span },
    Annotated { pat: Box<TypedPat>, ann: UType, span: Span },
}

/// A typed `let` binding (local or top-level).
#[derive(Clone, Debug)]
pub struct TypedBinding {
    pub name: String,
    /// Inference-assigned local slot id (uniform across local/top bindings).
    pub slot: u32,
    pub mutable: bool,
    pub params: Vec<TypedPat>,
    /// The resolved annotation, when the surface carried one.
    pub annotation: Option<UType>,
    /// The binding's type after generalization (monomorphic for `let mutable`
    /// and `let rec` members before group exit; generalized schemes elsewhere).
    pub scheme: Scheme,
    pub rhs: Box<TypedE>,
    pub span: Span,
}

/// A typed top-level value in the program table.
#[derive(Clone, Debug)]
pub struct TopValue {
    pub name: String,
    pub kind: RefKind,
    /// Index into `TypedProgram::top_values` (stable program-wide id).
    pub id: u32,
    /// Index of the owning top-level declaration.
    pub decl_idx: usize,
    /// The binding's scheme (rendered on demand by [`TypedProgram::summary`]
    /// / [`TypedProgram::scheme_str`] — type strings are never built eagerly
    /// during typechecking (M2 review F2)).
    pub scheme: Scheme,
    pub span: Span,
}

/// A non-fatal diagnostic.
#[derive(Clone, Debug)]
pub struct Warning {
    pub kind: &'static str,
    pub span: Span,
    pub msg: String,
}

/// **M2→M3 handoff:** an equality-safe/ordered constraint that M2 could not
/// resolve to a concrete type (brief §3.1 — "leftover polymorphic cases in
/// M3 at instantiation/monomorphization"). M3 must, when it instantiates the
/// referenced still-polymorphic variable with a concrete type, verify the
/// constraint (EqSafe: no function value and no `file` anywhere inside;
/// Ordered: integer/`char`/`string` only) and fail compilation otherwise.
/// See also [`Scheme::constraints`] (constraints carried on generalized
/// schemes — the same obligation, reachable from the typed decls).
#[derive(Clone, Debug)]
pub struct ResidualConstraint {
    /// The declaration that produced the constraint — `None` for constraints
    /// transferred by the entry-point (`main`) check, which runs after every
    /// declaration (M2 review F6: `Option` so M3 can never index the decl
    /// vector out of bounds with a synthetic sentinel).
    pub decl_idx: Option<usize>,
    pub kind: ConstraintKind,
    /// The comparison site that imposed the constraint.
    pub span: Span,
    /// The still-polymorphic variable the constraint sits on (opaque id).
    pub var: u32,
}

/// One typed type declaration.
#[derive(Clone, Debug)]
pub struct TypedTypeDecl {
    pub name: String,
    pub tyvars: Vec<String>,
    pub def: Arc<AdtDef>,
    pub span: Span,
}

/// A typed top-level declaration.
#[derive(Clone, Debug)]
pub enum TypedDecl {
    Let { b: TypedBinding, id: u32 },
    LetRec { members: Vec<TypedBinding>, ids: Vec<u32>, span: Span },
    Type { decls: Vec<TypedTypeDecl>, span: Span },
    Extern { name: String, id: u32, ty: UType, span: Span },
}

/// A whole typechecked program — the M3 input.
///
/// Depth-budget assumption (brief §3.7, ratified M1): accepted programs have
/// AST nesting depth ≤ 256, so every recursive pass over the typed tree
/// (this module's resolution pass, and M3/M4's Core/mono/closure/RC/emitter
/// passes) may either recurse per nesting level or be iterative. The
/// typechecker itself additionally runs on a large-stack worker thread
/// (see [`typecheck_program`]) so debug-build frame sizes cannot overflow.
#[derive(Debug)]
pub struct TypedProgram {
    pub decls: Vec<TypedDecl>,
    /// Program-wide table of top-level values (ids are stable).
    pub top_values: Vec<TopValue>,
    /// Non-fatal diagnostics (redundant patterns, …).
    pub warnings: Vec<Warning>,
    /// Leftover equality-safe/ordered constraints for M3 (see
    /// [`ResidualConstraint`]).
    pub residual_constraints: Vec<ResidualConstraint>,
    /// The inference state, retained so type rendering is ON DEMAND
    /// (capped) rather than eagerly computed per declaration (F2). Not part
    /// of the M3 interface proper — M3 works from `decls`/`top_values`.
    typer: Typer,
}

impl TypedProgram {
    /// Render one top-level value's scheme (capped) — CLI/diagnostics.
    pub fn scheme_str(&self, name: &str) -> Option<String> {
        let tv = self.top_values.iter().find(|t| t.name == name)?;
        Some(self.render_scheme(&tv.scheme))
    }

    /// Render a scheme: `forall 'a 'b. …` when quantified, else the type.
    fn render_scheme(&self, s: &Scheme) -> String {
        if s.quantified.is_empty() {
            return self.typer.render(&s.ty);
        }
        let names: Vec<String> =
            s.quantified.iter().map(|v| self.typer.render(&UType::Var(*v))).collect();
        format!("forall {}. {}", names.join(" "), self.typer.render(&s.ty))
    }

    /// A short human-readable summary (CLI "typed info" output; all strings
    /// capped — F2).
    pub fn summary(&self) -> String {
        let mut out = String::new();
        for d in &self.decls {
            if let TypedDecl::Type { decls, .. } = d {
                for td in decls {
                    let tv = if td.tyvars.is_empty() {
                        String::new()
                    } else {
                        format!(" {}", td.tyvars.iter().map(|v| format!("'{v}")).collect::<Vec<_>>().join(" "))
                    };
                    out.push_str(&format!("type {}{}\n", td.name, tv));
                }
            }
        }
        for tv in &self.top_values {
            let note = match tv.kind {
                RefKind::MutableGlobal => "  (mutable global)",
                RefKind::Extern => "  (extern)",
                _ => "",
            };
            out.push_str(&format!("{} : {}{}\n", tv.name, self.render_scheme(&tv.scheme), note));
        }
        for r in &self.residual_constraints {
            out.push_str(&format!(
                "note[M3 leftover {} constraint]: decl {}, var #{} — M3 must check it at monomorphization\n",
                r.kind.name(),
                match r.decl_idx {
                    Some(i) => format!("#{i}"),
                    None => "(entry-point check)".to_string(),
                },
                r.var
            ));
        }
        out
    }
}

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

/// Stack size for the typechecker worker thread (F1): the M2 passes recurse
/// once per AST nesting level — accepted programs have depth ≤ 256 (the
/// ratified budget, brief §3.7) — and debug-build frames are large; 32 MiB
/// keeps every accepted program safe in any profile. M3/M4 passes may rely
/// on the same budget (documented on [`TypedProgram`]) or spawn their own
/// large-stack workers.
pub const TYPECHECK_STACK_SIZE: usize = 32 * 1024 * 1024;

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
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(TYPECHECK_STACK_SIZE)
            .spawn_scoped(s, move || typecheck_program_inner(&owned))
            .expect("spawn ml8 typechecker thread")
            .join()
            .unwrap_or_else(|payload| std::panic::resume_unwind(payload))
    })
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
    // Finalise the typed AST for handoff: deeply resolve every node type so
    // M3 sees concrete types (integer kinds defaulted/unified away; only
    // genuinely free, scheme-quantified variables remain as variable ids).
    inf.resolve_typed(&mut decls);
    let typer = std::mem::replace(&mut inf.typer, Typer::new());
    Ok(TypedProgram {
        decls,
        top_values: std::mem::take(&mut inf.top_values),
        warnings: std::mem::take(&mut inf.warnings),
        residual_constraints: std::mem::take(&mut inf.residuals),
        typer,
    })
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
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(TYPECHECK_STACK_SIZE)
            .spawn_scoped(s, move || typecheck_combined_inner(&owned, require_main))
            .expect("spawn ml8 typechecker thread")
            .join()
            .unwrap_or_else(|payload| std::panic::resume_unwind(payload))
    })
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
    inf.resolve_typed(&mut decls);
    let typer = std::mem::replace(&mut inf.typer, Typer::new());
    Ok(TypedProgram {
        decls,
        top_values: std::mem::take(&mut inf.top_values),
        warnings: std::mem::take(&mut inf.warnings),
        residual_constraints: std::mem::take(&mut inf.residuals),
        typer,
    })
}

impl Infer {
    // -- declarations ----------------------------------------------------------

    /// M5: load one stdlib file — parse the embedded source, check its
    /// declarations with the stdlib context on (internal-name globals,
    /// file-local bare names, namespace-member registration), append the
    /// typed declarations to `out`. Declaration indices continue from
    /// `idx_base` (the combined vector positions). Diagnostics are retagged
    /// with the file's own line:col (the spans point into embedded text the
    /// CLI has no source for).
    fn load_stdlib_file(
        &mut self,
        file: &StdlibFile,
        idx_base: usize,
        out: &mut Vec<TypedDecl>,
    ) -> Result<(), TypeError> {
        let source = file.source;
        let lines = Lines::new(source);
        let prog = crate::parse_program(source).map_err(|e| {
            TypeError::new(
                Span::default(),
                format!("[stdlib {}.ml8] internal frontend error: {e:?}", file.ns),
            )
        })?;
        // Stdlib files are value-declaration modules: no types, no externs,
        // no mutable globals (the §5 surface is functions only).
        for d in &prog {
            match d {
                Decl::Let(b) if b.mutable => {
                    return Err(self.retag_stdlib_error(&TypeError::new(
                        b.name_span,
                        "`let mutable` is not allowed in a stdlib file",
                    )));
                }
                Decl::Type { .. } => {
                    return Err(self.retag_stdlib_error(&TypeError::new(
                        d.span(),
                        "type declarations are not allowed in a stdlib file",
                    )));
                }
                Decl::Extern { .. } => {
                    return Err(self.retag_stdlib_error(&TypeError::new(
                        d.span(),
                        "extern declarations are not allowed in a stdlib file",
                    )));
                }
                _ => {}
            }
        }
        // A fresh file-local layer per file (bare names never cross files).
        self.env.set_module_names(HashMap::new());
        self.stdlib_ctx = Some(StdlibCtx { ns: file.ns, source, lines });
        let mut count = 0usize;
        for d in &prog {
            let idx = idx_base + count;
            let td = self
                .check_decl(idx, d)
                .map_err(|e| self.retag_stdlib_error(&e))?;
            self.finalize_decl(Some(idx)).map_err(|e| self.retag_stdlib_error(&e))?;
            out.push(td);
            count += 1;
        }
        self.stdlib_ctx = None;
        Ok(())
    }

    /// Rewrite a stdlib-phase diagnostic: the true position (located inside
    /// the embedded file) moves into the message; the span resets so no
    /// caller mis-locates it against user source.
    fn retag_stdlib_error(&self, e: &TypeError) -> TypeError {
        let ctx = match &self.stdlib_ctx {
            Some(c) => c,
            None => return e.clone(),
        };
        let (line, col) = ctx.lines.locate_in(ctx.source, e.span.start);
        TypeError::new(
            Span::default(),
            format!("[stdlib {}.ml8 {}:{}]: {}", ctx.ns, line, col, e.msg),
        )
    }    fn check_decl(&mut self, idx: usize, decl: &Decl) -> Result<TypedDecl, TypeError> {
        match decl {
            Decl::Let(b) => {
                if b.mutable {
                    self.check_top_mutable_decl(idx, b).map(|(id, tb)| TypedDecl::Let { b: tb, id })
                } else {
                    let (id, tb) = self.check_top_value_decl(idx, b, RefKind::TopValue)?;
                    Ok(TypedDecl::Let { b: tb, id })
                }
            }
            Decl::LetRec { members, span } => self.check_top_let_rec(idx, members, *span),
            Decl::Type { decls, span } => self.check_top_type(decls, *span),
            Decl::Extern { name, ty, span } => self.check_extern(idx, name, ty, *span),
        }
    }

    /// Duplicate / reserved-name check for a top-level value declaration.
    fn check_top_name_available(&self, name: &str, span: Span) -> Result<(), TypeError> {
        if self.env.is_reserved(name) {
            return Err(TypeError::new(
                span,
                format!("`{name}` is a compiler-provided prelude name — it is reserved and cannot be redefined at top level"),
            ));
        }
        if self.env.has_global(name) {
            return Err(TypeError::new(span, format!("duplicate top-level name `{name}`")));
        }
        Ok(())
    }

    fn check_top_value_decl(&mut self, idx: usize, b: &LetBinding, kind: RefKind) -> Result<(u32, TypedBinding), TypeError> {
        // M5: while a stdlib file loads, the binding's GLOBAL name is the
        // internal `{ns}_{name}` (injective across files; user code cannot
        // redefine it); the bare name goes into the file-local layer, and
        // exported (non-`_`) names also become namespace members.
        let internal = match &self.stdlib_ctx {
            Some(ctx) => Some(stdlib::internal_name(ctx.ns, &b.name)),
            None => None,
        };
        let glob_name = internal.clone().unwrap_or_else(|| b.name.clone());
        self.check_top_name_available(&glob_name, b.name_span)?;
        // Parameters and RHS see a scope clone (parameter binders must not
        // leak into the top-level table). The scope is DROPPED before the
        // global registration so `Arc::make_mut` sees refcount 1 and the
        // insert stays O(1) (F2 — no per-declaration globals copy).
        let tb = {
            let mut scope = self.env.clone();
            self.infer_binding(b, &mut scope, kind)?
        };
        let id = self.top_values.len() as u32;
        let top_name = internal.clone().unwrap_or_else(|| b.name.clone());
        self.top_values.push(TopValue {
            name: top_name,
            kind,
            id,
            decl_idx: idx,
            scheme: tb.scheme.clone(),
            span: b.span,
        });
        let vi = ValueInfo { scheme: tb.scheme.clone(), kind, span: b.span, slot: id };
        self.env.insert_global(glob_name, vi.clone());
        if let Some(ctx_ns) = self.stdlib_ctx.as_ref().map(|c| c.ns) {
            // The bare name: file-local resolution layer …
            self.env.insert_module_name(b.name.clone(), vi.clone());
            // … and the namespace member table (helpers stay internal).
            if !stdlib::is_internal_helper(&b.name) {
                self.env.insert_ns_member(ctx_ns, b.name.clone(), vi);
            }
        }
        Ok((id, tb))
    }

    fn check_top_mutable_decl(&mut self, idx: usize, b: &LetBinding) -> Result<(u32, TypedBinding), TypeError> {
        if !b.params.is_empty() {
            return Err(TypeError::new(b.name_span, "mutable globals cannot take parameters"));
        }
        let ann = match &b.annotation {
            Some(t) => t.clone(),
            None => {
                return Err(TypeError::new(
                    b.name_span,
                    "`let mutable` requires a `: t` type annotation (brief §3.3)",
                ))
            }
        };
        self.check_top_name_available(&b.name, b.name_span)?;
        let ann_ty = self.conv_type(&ann)?;
        let rhs = self.infer_expr(&b.rhs, &self.env.clone(), "let mutable initialiser")?;
        self.typer.unify(&rhs.ty, &ann_ty, b.span, "`let mutable` initialiser")?;
        // Monomorphic: default integer kinds; any other unresolved variable
        // is an error (M2 task list: "mutable globals monomorphic").
        self.typer.default_ints_in(&ann_ty);
        let rty = self.typer.resolve(&ann_ty);
        if let Some(v) = self.first_free_var(&rty) {
            return Err(TypeError::new(
                b.name_span,
                format!("`let mutable` global `{}` must be monomorphic — unresolved type variable (#{v}) in its declared type", b.name),
            ));
        }
        let scheme = Scheme::mono(rty.clone());
        let id = self.top_values.len() as u32;
        self.top_values.push(TopValue {
            name: b.name.clone(),
            kind: RefKind::MutableGlobal,
            id,
            decl_idx: idx,
            scheme: scheme.clone(),
            span: b.span,
        });
        self.env.insert_global(
            b.name.clone(),
            ValueInfo { scheme: scheme.clone(), kind: RefKind::MutableGlobal, span: b.span, slot: id },
        );
        let slot = self.next_slot;
        self.next_slot += 1;
        Ok((
            id,
            TypedBinding {
                name: b.name.clone(),
                slot,
                mutable: true,
                params: vec![],
                annotation: Some(ann_ty),
                scheme,
                rhs: Box::new(rhs),
                span: b.span,
            },
        ))
    }

    fn check_top_let_rec(&mut self, idx: usize, members: &[LetBinding], span: Span) -> Result<TypedDecl, TypeError> {
        // Function-only groups (brief §3.2): each RHS a lambda or a parameter
        // abbreviation; mutually in scope within the group; monomorphic.
        for m in members {
            if m.mutable {
                return Err(TypeError::new(m.name_span, "`let rec` members cannot be mutable"));
            }
            if m.params.is_empty() && !matches!(m.rhs, Expr::Fun { .. }) {
                return Err(TypeError::new(
                    m.name_span,
                    format!("`let rec` member `{}` is not a function — group members must be lambdas or parameter abbreviations", m.name),
                ));
            }
            // M5: the availability check runs against the internal global
            // name while a stdlib file loads (the bare name stays
            // file-local).
            let avail = match &self.stdlib_ctx {
                Some(ctx) => stdlib::internal_name(ctx.ns, &m.name),
                None => m.name.clone(),
            };
            self.check_top_name_available(&avail, m.name_span)?;
        }
        let mut seen = HashSet::new();
        for m in members {
            if !seen.insert(m.name.clone()) {
                return Err(TypeError::new(m.name_span, format!("duplicate name `{}` in `let rec` group", m.name)));
            }
        }

        let group_start = self.typer.mark();
        let mut scope = self.env.clone();
        struct Work {
            binding: LetBinding,
            penv: Env,
            typed_params: Vec<TypedPat>,
            mono_ty: UType,
            unify_target: UType,
            ann_typed: Option<UType>,
            /// Pre-allocated top id (stable for references made during body
            /// inference; the scheme/ty_str are filled in after generalisation).
            id: u32,
        }
        let mut works: Vec<Work> = vec![];
        // Registrations made by this group (phase B merges them into every
        // member's scope so the group is mutually visible; a member's own
        // parameter binders shadow group names, as anywhere else).
        let mut group_reg: Vec<(String, ValueInfo)> = vec![];
        // Pass 1: monomorphic member types (parameters typed in per-member
        // scopes; names registered group-wide in `scope`).
        for m in members {
            let id = self.top_values.len() as u32;
            let mut penv = scope.clone();
            let mut binders = HashSet::new();
            let mut typed_params = vec![];
            let mut pvars = vec![];
            for p in &m.params {
                let fresh = self.typer.new_var(VarKind::Ordinary);
                let tp = self.type_pattern(p, &UType::Var(fresh), &mut penv, &mut binders)?;
                let np = exhaust::normalize(p, self.env.ctor_table())?;
                if !exhaust::is_irrefutable(&mut self.typer, &tp.ty, &np) {
                    return Err(TypeError::new(
                        p.span(),
                        "refutable pattern in parameter position — `let rec` parameters must match every value of their type",
                    ));
                }
                pvars.push(tp.ty.clone());
                typed_params.push(tp);
            }
            let (ann_typed, mono_ty, unify_target) = if let Some(ann) = &m.annotation {
                let a = self.conv_type(ann)?;
                (Some(a.clone()), a.clone(), a)
            } else {
                let res = self.typer.new_var(VarKind::Ordinary);
                let mt = fold_fun(&pvars, UType::Var(res));
                (None, mt.clone(), UType::Var(res))
            };
            let vi = ValueInfo {
                scheme: Scheme::mono(mono_ty.clone()),
                kind: RefKind::TopValue,
                span: m.span,
                slot: id,
            };
            scope.insert_local(m.name.clone(), vi.clone());
            group_reg.push((m.name.clone(), vi));
            // Placeholder table entry (filled with the generalised scheme
            // after the bodies are checked; the id stays stable). The NAME
            // is the internal `{ns}_{name}` while a stdlib file loads — M3
            // mangles instance labels from it.
            let top_name = match &self.stdlib_ctx {
                Some(ctx) => stdlib::internal_name(ctx.ns, &m.name),
                None => m.name.clone(),
            };
            self.top_values.push(TopValue {
                name: top_name,
                kind: RefKind::TopValue,
                id,
                decl_idx: idx,
                scheme: Scheme::mono(mono_ty.clone()),
                span: m.span,
            });
            works.push(Work {
                binding: m.clone(),
                penv,
                typed_params,
                mono_ty,
                unify_target,
                ann_typed,
                id,
            });
        }
        // Pass 1b: merge the whole group into every member's body scope.
        for w in works.iter_mut() {
            for (name, vi) in &group_reg {
                if w.penv.lookup_value(name).is_none() {
                    w.penv.insert_local(name.clone(), vi.clone());
                }
            }
        }
        // Pass 2: bodies (monomorphic references; occurs errors inside the
        // group are classified as polymorphic recursion — F3: the
        // member-vs-RHS unification is classified too, so `let rec f x = f`
        // gets the group diagnostic as well).
        let mut typed_rs: Vec<TypedE> = vec![];
        for w in &works {
            let rhs = self
                .infer_expr(&w.binding.rhs, &w.penv, "in `let rec` body")
                .map_err(|e| self.classify_rec_error(e, group_start))?;
            self.typer
                .unify(&rhs.ty, &w.unify_target, w.binding.span, &format!("`let rec` member `{}`", w.binding.name))
                .map_err(|e| self.classify_rec_error(e, group_start))?;
            typed_rs.push(rhs);
        }
        // Generalize each member; collect the final registrations.
        let mut tbs = vec![];
        let mut ids = vec![];
        let mut registrations: Vec<(String, ValueInfo)> = vec![];
        for (i, w) in works.iter().enumerate() {
            let scheme = self.generalize(&w.mono_ty, group_start);
            self.top_values[w.id as usize].scheme = scheme.clone();
            registrations.push((
                w.binding.name.clone(),
                ValueInfo { scheme: scheme.clone(), kind: RefKind::TopValue, span: w.binding.span, slot: w.id },
            ));
            tbs.push(TypedBinding {
                name: w.binding.name.clone(),
                slot: w.id,
                mutable: false,
                params: w.typed_params.clone(),
                annotation: w.ann_typed.clone(),
                scheme,
                rhs: Box::new(typed_rs[i].clone()),
                span: w.binding.span,
            });
            ids.push(w.id);
        }
        // Drop the working clones FIRST so the root registrations hit
        // `Arc::make_mut` at refcount 1 (F2 — O(1) per declaration).
        drop(scope);
        drop(works);
        // M5: while a stdlib file loads, each member registers under its
        // internal `{ns}_{name}` global, its bare name into the file-local
        // layer, and (exported names only) as a namespace member.
        let std_ns = self.stdlib_ctx.as_ref().map(|c| c.ns);
        for (name, vi) in registrations {
            match std_ns {
                None => self.env.insert_global(name, vi),
                Some(ns) => {
                    let internal = stdlib::internal_name(ns, &name);
                    self.env.insert_global(internal, vi.clone());
                    self.env.insert_module_name(name.clone(), vi.clone());
                    if !stdlib::is_internal_helper(&name) {
                        self.env.insert_ns_member(ns, name, vi);
                    }
                }
            }
        }
        Ok(TypedDecl::LetRec { members: tbs, ids, span })
    }

    fn check_top_type(&mut self, decls: &[TypeDecl], span: Span) -> Result<TypedDecl, TypeError> {
        // Phase 1: names + reservations (so `type … and …` groups are mutual).
        for d in decls {
            if Prim::from_name(&d.name).is_some() {
                return Err(TypeError::new(d.name_span, format!("`{}` is a reserved primitive type name", d.name)));
            }
            if self.env.has_type_ctor(&d.name) {
                return Err(TypeError::new(
                    d.name_span,
                    format!("duplicate or reserved type name `{}` — type names are globally unique", d.name),
                ));
            }
        }
        let mut seen = HashSet::new();
        for d in decls {
            if !seen.insert(d.name.clone()) {
                return Err(TypeError::new(d.name_span, format!("duplicate type `{}` in `type … and …` group", d.name)));
            }
        }
        let mut defs: Vec<Arc<AdtDef>> = vec![];
        let mut typed = vec![];
        for d in decls {
            let mut tyvar_names = vec![];
            let mut tvseen = HashSet::new();
            for (v, vspan) in &d.tyvars {
                if !tvseen.insert(v.clone()) {
                    return Err(TypeError::new(*vspan, format!("duplicate type variable `'{v}`")));
                }
                tyvar_names.push(v.clone());
            }
            let def = Arc::new(AdtDef {
                name: d.name.clone(),
                tyvar_names,
                ctors: std::sync::Mutex::new(vec![]),
                builtin: false,
            });
            self.env.insert_type_ctor(
                d.name.clone(),
                Arc::new(crate::types::TypeCtor {
                    def: def.clone(),
                    name: d.name.clone(),
                    arity: d.tyvars.len(),
                    span: d.span,
                }),
            );
            defs.push(def.clone());
            typed.push(TypedTypeDecl { name: d.name.clone(), tyvars: d.tyvars.iter().map(|(v, _)| v.clone()).collect(), def: def.clone(), span: d.span });
        }
        // Phase 2: constructors + field types (group-mates already registered).
        for (d, def) in decls.iter().zip(defs.iter()) {
            let tvmap: HashMap<String, u32> = d
                .tyvars
                .iter()
                .enumerate()
                .map(|(i, (v, _))| (v.clone(), i as u32))
                .collect();
            for c in &d.ctors {
                if NAMESPACES.contains(&c.name.as_str()) {
                    return Err(TypeError::new(c.name_span, format!("constructor name `{}` is a reserved namespace name", c.name)));
                }
                if self.env.has_ctor(&c.name) {
                    return Err(TypeError::new(
                        c.name_span,
                        format!("duplicate constructor `{}` — constructor names are globally unique (including the prelude's)", c.name),
                    ));
                }
                let mut fields = vec![];
                for ft in &c.fields {
                    fields.push(self.conv_field(ft, &tvmap, &d.name)?);
                }
                let info = Arc::new(CtorInfo {
                    name: c.name.clone(),
                    adt: def.clone(),
                    fields,
                    span: c.span,
                });
                self.env.insert_ctor(c.name.clone(), info.clone());
                def.ctors.lock().unwrap().push(info);
            }
        }
        Ok(TypedDecl::Type { decls: typed, span })
    }

    fn check_extern(&mut self, idx: usize, name: &str, ty: &AType, span: Span) -> Result<TypedDecl, TypeError> {
        self.check_top_name_available(name, span)?;
        let uty = self.conv_extern_type(ty)?;
        let id = self.top_values.len() as u32;
        self.top_values.push(TopValue {
            name: name.to_string(),
            kind: RefKind::Extern,
            id,
            decl_idx: idx,
            scheme: Scheme::mono(uty.clone()),
            span,
        });
        self.env.insert_global(
            name.to_string(),
            ValueInfo { scheme: Scheme::mono(uty.clone()), kind: RefKind::Extern, span, slot: id },
        );
        Ok(TypedDecl::Extern { name: name.to_string(), id, ty: uty, span })
    }

    /// `main : unit -> unit` required at top level (brief §3.2/§4): missing,
    /// mutable, extern or wrongly-typed is an error.
    fn check_main(&mut self) -> Result<(), TypeError> {
        let span = Span::default();
        let info = match self.env.lookup_value("main") {
            None => {
                return Err(TypeError::new(
                    span,
                    "missing entry point: `main : unit -> unit` must be declared at top level",
                ))
            }
            Some(i) => i.clone(),
        };
        match info.kind {
            RefKind::MutableGlobal => {
                return Err(TypeError::new(info.span, "`main` must be an immutable user binding — `let mutable main` is not allowed"))
            }
            RefKind::Extern => {
                return Err(TypeError::new(info.span, "`main` must be an immutable user binding — `extern main` is not allowed"))
            }
            _ => {}
        }
        let (ty, sub) = instantiate(&mut self.typer, &info.scheme);
        // Transfer the scheme's constraints onto the fresh variables so a
        // concrete violation is caught here too.
        for &(qv, ck) in &info.scheme.constraints {
            if let Some(&fresh) = sub.get(&qv) {
                self.typer.record_constraint(fresh, ck, info.span);
            }
        }
        let expected = UType::fun(UType::Prim(Prim::Unit), UType::Prim(Prim::Unit));
        self.typer
            .unify(&ty, &expected, info.span, "in `main`'s type — `main : unit -> unit` is required")?;
        Ok(())
    }

    /// Per-declaration finalisation: default + range-check integer-literal
    /// obligations, then resolve pending constraints (concrete violations are
    /// M2 errors; leftovers become [`ResidualConstraint`] entries for M3).
    fn finalize_decl(&mut self, decl_idx: Option<usize>) -> Result<(), TypeError> {
        let obligations = std::mem::take(&mut self.typer.int_obligations);
        for obl in &obligations {
            self.typer.check_int_obligation(obl)?;
        }
        let pending = std::mem::take(&mut self.typer.constraints);
        for c in pending {
            match self.typer.check_constraint(c.var, c.kind, c.span)? {
                ConstraintState::Satisfied => {}
                ConstraintState::Deferred => self.residuals.push(ResidualConstraint {
                    decl_idx,
                    kind: c.kind,
                    span: c.span,
                    var: c.var,
                }),
            }
        }
        Ok(())
    }

    /// Reclassify an occurs-check error inside a `let rec` group as the
    /// polymorphic-recursion diagnostic (brief §3.2).
    fn classify_rec_error(&self, e: TypeError, group_start: u32) -> TypeError {
        if let Some(v) = e.occurs_var {
            if self.typer.born(v) >= group_start {
                return TypeError::new(
                    e.span,
                    "polymorphic recursion is not supported in v1 (brief §3.2): `let rec` group members are monomorphic within the group — the recursive reference would have to instantiate at a strictly more general type (or the type would be infinitely deep)",
                );
            }
        }
        e
    }

    // -- binding inference --------------------------------------------------------

    /// Infer a `let` binding (parameters + RHS), generalize at the binding's
    /// boundary, and register it in `scope`. Top-level registration happens in
    /// the callers (duplicate/reserved checks first).
    fn infer_binding(&mut self, b: &LetBinding, scope: &mut Env, kind: RefKind) -> Result<TypedBinding, TypeError> {
        if b.mutable && kind != RefKind::TopValue {
            // `let mutable` only routes here from the top level; locals are
            // caught by the caller (infer_let_local) — defensive.
            return Err(TypeError::new(b.name_span, "`let mutable` is only allowed at top level"));
        }
        let level = self.typer.mark();
        let slot = self.next_slot;
        self.next_slot += 1;
        let mut binders = HashSet::new();
        let mut param_typed: Vec<TypedPat> = vec![];
        let mut ann_typed: Option<UType> = None;
        let (rhs, ty) = if !b.params.is_empty() {
            let mut pvars = vec![];
            for p in &b.params {
                let fresh = self.typer.new_var(VarKind::Ordinary);
                let tp = self.type_pattern(p, &UType::Var(fresh), scope, &mut binders)?;
                let np = exhaust::normalize(p, self.env.ctor_table())?;
                if !exhaust::is_irrefutable(&mut self.typer, &tp.ty, &np) {
                    return Err(TypeError::new(
                        p.span(),
                        "refutable pattern in parameter position — `let` parameters must match every value of their type (literal, constructor and cons patterns can fail; bind a variable/wildcard and match inside the body)",
                    ));
                }
                pvars.push(tp.ty.clone());
                param_typed.push(tp);
            }
            let rhs = self.infer_expr(&b.rhs, scope, "binding RHS")?;
            let ty = fold_fun(&pvars, rhs.ty.clone());
            (rhs, ty)
        } else if let Some(ann) = &b.annotation {
            let ann_ty = self.conv_type(ann)?;
            ann_typed = Some(ann_ty.clone());
            let rhs = self.infer_expr(&b.rhs, scope, "binding RHS")?;
            self.typer.unify(&rhs.ty, &ann_ty, b.span, "annotated binding")?;
            (rhs, ann_ty)
        } else {
            let rhs = self.infer_expr(&b.rhs, scope, "binding RHS")?;
            let ty = rhs.ty.clone();
            (rhs, ty)
        };
        let scheme = self.generalize(&ty, level);
        if kind == RefKind::Local {
            scope.insert_local(
                b.name.clone(),
                ValueInfo { scheme: scheme.clone(), kind: RefKind::Local, span: b.span, slot },
            );
        }
        Ok(TypedBinding {
            name: b.name.clone(),
            slot,
            mutable: b.mutable,
            params: param_typed,
            annotation: ann_typed,
            scheme,
            rhs: Box::new(rhs),
            span: b.span,
        })
    }

    // -- expressions ---------------------------------------------------------------

    /// Dispatch to per-construct inference methods.
    ///
    /// F1 (stack safety): every construct lives in its own method, so the
    /// recursion `infer_expr → construct → children` carries one construct's
    /// locals per frame instead of the whole surface's. Combined with the
    /// large-stack worker thread in [`typecheck_program`] and the ratified
    /// AST depth budget (≤ 256, brief §3.7), accepted programs typecheck in
    /// any profile. M3/M4 passes may rely on the same budget.
    fn infer_expr(&mut self, e: &Expr, env: &Env, ctx: &str) -> Result<TypedE, TypeError> {
        match e {
            Expr::Unit(span) => Ok(self.mk(TypedExpr::Unit(*span), UType::Prim(Prim::Unit))),
            Expr::Int { text, span } => self.infer_int_lit(text, *span),
            Expr::Str { value, span } => self.infer_str_lit(value, *span),
            Expr::Char { value, span } => {
                Ok(self.mk(TypedExpr::Char { value: *value, span: *span }, UType::Prim(Prim::Char)))
            }
            Expr::Bool { value, span } => {
                Ok(self.mk(TypedExpr::Bool { value: *value, span: *span }, UType::Prim(Prim::Bool)))
            }
            Expr::Var { name, span } => {
                let (ty, target) = self.resolve_value_ref(name, *span, env)?;
                Ok(self.mk(TypedExpr::Var { target, span: *span }, ty))
            }
            Expr::Ctor { name, span } => self.infer_ctor_value(name, *span),
            Expr::Qualified { module, item, span } => self.infer_qualified(module, item, *span),
            Expr::Tuple { items, span } => self.infer_tuple(items, *span, env),
            Expr::List { items, span } => self.infer_list(items, *span, env),
            Expr::Cons { head, tail, span } => self.infer_cons(head, tail, *span, env),
            Expr::App { head, args, span } => self.infer_app(head, args, *span, env, ctx),
            Expr::Unary { op, operand, span } => self.infer_unary(*op, operand, *span, env, ctx),
            Expr::Binary { op, lhs, rhs, span } => self.infer_binary(*op, lhs, rhs, *span, env, ctx),
            Expr::Assign { target, value, span } => self.infer_assign(target, value, *span, env, ctx),
            Expr::Sequence { lhs, rhs, span } => self.infer_sequence(lhs, rhs, *span, env, ctx),
            Expr::If(i) => self.infer_if(i, env, ctx),
            Expr::Match { scrutinee, arms, span } => self.infer_match(scrutinee, arms, *span, env, ctx),
            Expr::Fun { params, body, span } => self.infer_fun(params, body, *span, env),
            Expr::LetIn { binding, body, span } => self.infer_let_in(binding, body, *span, env),
            Expr::Block { bindings, body, span } => self.infer_block(bindings, body, *span, env),
            Expr::Annotated { expr, ty, span } => self.infer_annotated(expr, ty, *span, env, ctx),
        }
    }

    fn infer_int_lit(&mut self, text: &str, span: Span) -> Result<TypedE, TypeError> {
        let value = parse_int_literal(text);
        let kappa = self.typer.new_var(VarKind::Int);
        self.typer.int_obligations.push(IntObligation { value, var: kappa, span });
        Ok(self.mk(TypedExpr::Int { text: text.to_string(), value, span }, UType::Var(kappa)))
    }

    fn infer_str_lit(&mut self, value: &[u8], span: Span) -> Result<TypedE, TypeError> {
        if value.len() > MAX_CONTENT_LEN {
            return Err(TypeError::new(
                span,
                format!("string literal exceeds the {}-byte representable content ceiling", MAX_CONTENT_LEN),
            ));
        }
        Ok(self.mk(TypedExpr::Str { value: value.to_vec(), span }, UType::Prim(Prim::String)))
    }

    fn infer_tuple(&mut self, items: &[Box<Expr>], span: Span, env: &Env) -> Result<TypedE, TypeError> {
        let mut typed = vec![];
        let mut tys = vec![];
        for it in items {
            let t = self.infer_expr(it, env, "tuple element")?;
            tys.push(t.ty.clone());
            typed.push(t);
        }
        Ok(self.mk(TypedExpr::Tuple { items: typed, span }, UType::tuple(tys)))
    }

    fn infer_list(&mut self, items: &[Box<Expr>], span: Span, env: &Env) -> Result<TypedE, TypeError> {
        let elem = self.typer.new_var(VarKind::Ordinary);
        let mut typed = vec![];
        for it in items {
            let t = self.infer_expr(it, env, "list element")?;
            self.typer.unify(&t.ty, &UType::Var(elem), span, "list elements must share one type")?;
            typed.push(t);
        }
        let ty = self.list_type(UType::Var(elem));
        Ok(self.mk(TypedExpr::List { items: typed, span }, ty))
    }

    fn infer_cons(&mut self, head: &Expr, tail: &Expr, span: Span, env: &Env) -> Result<TypedE, TypeError> {
        let elem = self.typer.new_var(VarKind::Ordinary);
        let h = self.infer_expr(head, env, "cons head")?;
        self.typer.unify(&h.ty, &UType::Var(elem), span, "cons head/tail")?;
        let t = self.infer_expr(tail, env, "cons tail")?;
        let tail_ty = self.list_type(UType::Var(elem));
        self.typer.unify(&t.ty, &tail_ty, span, "cons tail must be a list")?;
        Ok(self.mk(TypedExpr::Cons { head: Box::new(h), tail: Box::new(t), span }, self.list_type(UType::Var(elem))))
    }

    fn infer_unary(&mut self, op: UnaryOp, operand: &Expr, span: Span, env: &Env, ctx: &str) -> Result<TypedE, TypeError> {
        match op {
            UnaryOp::Neg => {
                // Negative-literal special case: `- <int>` records ONE range
                // obligation for the negated value (so `-128` is a valid i8
                // while `-300` is not; huge literals fail either way). Any
                // other operand unifies into a fresh integer kind.
                if let Expr::Int { text, .. } = operand {
                    let v = parse_int_literal(text);
                    let neg = if v == i128::MAX { i128::MAX } else { -v };
                    let kappa = self.typer.new_var(VarKind::Int);
                    self.typer.int_obligations.push(IntObligation { value: neg, var: kappa, span });
                    let leaf = self.mk(
                        TypedExpr::Int { text: text.clone(), value: v, span: operand.span() },
                        UType::Var(kappa),
                    );
                    return Ok(self.mk(TypedExpr::Unary { op: UnaryOp::Neg, operand: Box::new(leaf), span }, UType::Var(kappa)));
                }
                let o = self.infer_expr(operand, env, "unary `-` operand")?;
                let kappa = self.typer.new_var(VarKind::Int);
                self.typer.unify(&o.ty, &UType::Var(kappa), span, &hint_ctx(ctx, "unary `-` requires an integer"))?;
                Ok(self.mk(TypedExpr::Unary { op: UnaryOp::Neg, operand: Box::new(o), span }, UType::Var(kappa)))
            }
            UnaryOp::Not => {
                let o = self.infer_expr(operand, env, "`not` operand")?;
                self.typer.unify(&o.ty, &UType::Prim(Prim::Bool), span, &hint_ctx(ctx, "`not : bool -> bool`"))?;
                Ok(self.mk(TypedExpr::Unary { op: UnaryOp::Not, operand: Box::new(o), span }, UType::Prim(Prim::Bool)))
            }
        }
    }

    fn infer_assign(&mut self, target: &Expr, value: &Expr, span: Span, env: &Env, ctx: &str) -> Result<TypedE, TypeError> {
        let name = match target {
            Expr::Var { name, .. } => name.clone(),
            other => {
                return Err(TypeError::new(
                    other.span(),
                    "assignment target must be a bare top-level mutable global identifier — compound targets (`(g x) <- 1`), qualified names, locals and immutable/function/extern bindings are rejected in v1",
                ))
            }
        };
        if NAMESPACES.contains(&name.as_str()) {
            return Err(TypeError::new(
                target.span(),
                format!("`{name}` is a compiler-provided namespace — qualified access only; it is not an assignable global"),
            ));
        }
        let info = match env.lookup_value(&name) {
            None => return Err(TypeError::new(target.span(), format!("unknown name `{name}`"))),
            Some(i) => i.clone(),
        };
        match info.kind {
            RefKind::MutableGlobal => {
                let v = self.infer_expr(value, env, "assignment RHS")?;
                self.typer.unify(
                    &v.ty,
                    &info.scheme.ty,
                    span,
                    &hint_ctx(ctx, &format!("assignment `{} <- …` requires the global's declared type", name)),
                )?;
                Ok(self.mk(
                    TypedExpr::Assign { global: name.clone(), global_id: info.slot, value: Box::new(v), span },
                    UType::Prim(Prim::Unit),
                ))
            }
            RefKind::Local => Err(TypeError::new(
                target.span(),
                format!("cannot assign to local binding `{name}` — only top-level `let mutable` globals are assignable in v1"),
            )),
            RefKind::TopValue => Err(TypeError::new(
                target.span(),
                format!("cannot assign to immutable binding `{name}` — only `let mutable` globals are assignable"),
            )),
            RefKind::Extern => Err(TypeError::new(target.span(), format!("cannot assign to extern `{name}`"))),
            RefKind::Builtin => Err(TypeError::new(target.span(), format!("cannot assign to builtin `{name}`"))),
            RefKind::Ctor | RefKind::NamespaceMember => {
                unreachable!("ctors/members are not in the value table")
            }
        }
    }

    fn infer_sequence(&mut self, lhs: &Expr, rhs: &Expr, span: Span, env: &Env, ctx: &str) -> Result<TypedE, TypeError> {
        let l = self.infer_expr(lhs, env, "sequence lhs")?;
        self.typer.unify(&l.ty, &UType::Prim(Prim::Unit), span, &hint_ctx(ctx, "in `e1; e2` — `e1` must have type `unit`"))?;
        let r = self.infer_expr(rhs, env, "sequence rhs")?;
        let ty = r.ty.clone();
        Ok(self.mk(TypedExpr::Sequence { lhs: Box::new(l), rhs: Box::new(r), span }, ty))
    }

    fn infer_if(&mut self, i: &IfExpr, env: &Env, ctx: &str) -> Result<TypedE, TypeError> {
        let c = self.infer_expr(&i.cond, env, "if condition")?;
        self.typer.unify(&c.ty, &UType::Prim(Prim::Bool), i.span, &hint_ctx(ctx, "if condition must be `bool`"))?;
        let thn = self.infer_expr(&i.then_branch, env, "then branch")?;
        let mut elifs = vec![];
        for (cond, br) in &i.elifs {
            let cc = self.infer_expr(cond, env, "elif condition")?;
            self.typer.unify(&cc.ty, &UType::Prim(Prim::Bool), i.span, &hint_ctx(ctx, "elif condition must be `bool`"))?;
            let bb = self.infer_expr(br, env, "elif branch")?;
            self.typer.unify(&bb.ty, &thn.ty, i.span, &hint_ctx(ctx, "if/elif branches must share one type"))?;
            elifs.push((cc, bb));
        }
        let els = self.infer_expr(&i.else_branch, env, "else branch")?;
        self.typer.unify(&els.ty, &thn.ty, i.span, &hint_ctx(ctx, "if/else branches must share one type"))?;
        let ty = thn.ty.clone();
        Ok(self.mk(
            TypedExpr::If(Box::new(TypedIf { cond: c, then_branch: thn, elifs, else_branch: els, span: i.span })),
            ty,
        ))
    }

    fn infer_match(&mut self, scrutinee: &Expr, arms: &[Arm], span: Span, env: &Env, ctx: &str) -> Result<TypedE, TypeError> {
        if arms.is_empty() {
            return Err(TypeError::new(span, "a `match` needs at least one arm"));
        }
        let scr = self.infer_expr(scrutinee, env, "match scrutinee")?;
        // Phase 1: type every arm pattern (this also resolves the scrutinee
        // type for exhaustiveness — every non-catch-all shape constrains it).
        let mut nps: Vec<NP> = vec![];
        let mut typed_pats: Vec<TypedPat> = vec![];
        let mut arm_envs: Vec<Env> = vec![];
        for arm in arms {
            let mut aenv = env.clone();
            let mut binders = HashSet::new();
            let tp = self.type_pattern(&arm.pat, &scr.ty, &mut aenv, &mut binders)?;
            let np = exhaust::normalize(&arm.pat, self.env.ctor_table())?;
            nps.push(np);
            typed_pats.push(tp);
            arm_envs.push(aenv);
        }
        exhaust::check_exhaustive(&mut self.typer, &scr.ty, &nps, span)?;
        // Redundant-pattern warnings (non-fatal; arm spans).
        for j in 1..nps.len() {
            if exhaust::is_redundant(&nps[j], &nps[..j]) {
                self.warnings.push(Warning {
                    kind: "redundant-pattern",
                    span: arms[j].span(),
                    msg: "this pattern is redundant — an earlier arm already covers everything it matches".to_string(),
                });
            }
        }
        // Phase 2: bodies (all arms share one type).
        let mut typed_arms: Vec<TypedArm> = vec![];
        let mut body_ty: Option<UType> = None;
        for (i, arm) in arms.iter().enumerate() {
            let b = self.infer_expr(&arm.body, &arm_envs[i], "match arm body")?;
            match &body_ty {
                None => body_ty = Some(b.ty.clone()),
                Some(t0) => self.typer.unify(&b.ty, t0, arm.span(), &hint_ctx(ctx, "all match arms must share one type"))?,
            }
            typed_arms.push(TypedArm { pat: typed_pats[i].clone(), body: b, span: arm.span() });
        }
        let ty = body_ty.unwrap();
        Ok(self.mk(TypedExpr::Match { scrutinee: Box::new(scr), arms: typed_arms, span }, ty))
    }

    fn infer_fun(&mut self, params: &[APat], body: &Expr, span: Span, env: &Env) -> Result<TypedE, TypeError> {
        let mut fenv = env.clone();
        let mut typed_params = vec![];
        let mut pvars = vec![];
        let mut binders = HashSet::new();
        for p in params {
            let fresh = self.typer.new_var(VarKind::Ordinary);
            let tp = self.type_pattern(p, &UType::Var(fresh), &mut fenv, &mut binders)?;
            let np = exhaust::normalize(p, self.env.ctor_table())?;
            if !exhaust::is_irrefutable(&mut self.typer, &tp.ty, &np) {
                return Err(TypeError::new(
                    p.span(),
                    "refutable pattern in `fun` parameter position — parameters must match every value of their type",
                ));
            }
            pvars.push(tp.ty.clone());
            typed_params.push(tp);
        }
        let b = self.infer_expr(body, &fenv, "fun body")?;
        let ty = fold_fun(&pvars, b.ty.clone());
        Ok(self.mk(TypedExpr::Fun { params: typed_params, body: Box::new(b), span }, ty))
    }

    fn infer_let_in(&mut self, binding: &LetBinding, body: &Expr, span: Span, env: &Env) -> Result<TypedE, TypeError> {
        let mut benv = env.clone();
        self.check_not_local_mutable(binding)?;
        let tb = self.infer_binding(binding, &mut benv, RefKind::Local)?;
        let b = self.infer_expr(body, &benv, "let-in body")?;
        let ty = b.ty.clone();
        Ok(self.mk(TypedExpr::LetIn { binding: tb, body: Box::new(b), span }, ty))
    }

    fn infer_block(&mut self, bindings: &[LetBinding], body: &Expr, span: Span, env: &Env) -> Result<TypedE, TypeError> {
        let mut benv = env.clone();
        let mut tbs = vec![];
        for binding in bindings {
            self.check_not_local_mutable(binding)?;
            let tb = self.infer_binding(binding, &mut benv, RefKind::Local)?;
            tbs.push(tb);
        }
        let b = self.infer_expr(body, &benv, "block body")?;
        let ty = b.ty.clone();
        Ok(self.mk(TypedExpr::Block { bindings: tbs, body: Box::new(b), span }, ty))
    }

    fn infer_annotated(&mut self, expr: &Expr, ty: &AType, span: Span, env: &Env, ctx: &str) -> Result<TypedE, TypeError> {
        let ann = self.conv_type(ty)?;
        let e2 = self.infer_expr(expr, env, "annotated expression")?;
        self.typer.unify(&e2.ty, &ann, span, &hint_ctx(ctx, "annotation mismatch"))?;
        Ok(self.mk(TypedExpr::Annotated { expr: Box::new(e2), ann: ann.clone(), span }, ann))
    }

    fn check_not_local_mutable(&self, b: &LetBinding) -> Result<(), TypeError> {
        if b.mutable {
            return Err(TypeError::new(
                b.name_span,
                format!("`let mutable` is only allowed at top level — `{}` is a local binding (v1: locals are immutable)", b.name),
            ));
        }
        Ok(())
    }

    fn mk(&self, node: TypedExpr, ty: UType) -> TypedE {
        TypedE { node, ty }
    }

    fn list_type(&self, elem: UType) -> UType {
        let def = self
            .env
            .get_type_ctor("list")
            .expect("prelude `list` always registered")
            .def
            .clone();
        UType::adt(def, vec![elem])
    }

    fn infer_app(&mut self, head: &Expr, args: &[Box<Expr>], span: Span, env: &Env, ctx: &str) -> Result<TypedE, TypeError> {
        // Constructor application: unary with tuple fields (brief §4).
        if let Expr::Ctor { name, .. } = head {
            return self.infer_ctor_app(name.as_str(), args, span, env, ctx);
        }
        let hf = self.infer_expr(head, env, "application head")?;
        let callee = match &hf.node {
            TypedExpr::Var { target, .. } => Some(target.callee()),
            // Qualified heads (`List.map f xs`, `raw.peek8 a`) carry their
            // namespace-member classification (F4).
            TypedExpr::Qualified { ns, member, .. } => {
                Some(Callee::Namespace { ns: ns.clone(), member: member.clone() })
            }
            // Computed heads (parenthesised expressions) carry no name
            // resolution — M3 dispatches on the head node itself.
            _ => None,
        };
        let mut arg_typed = vec![];
        // The head node keeps its INSTANTIATED FUNCTION TYPE (never mutated):
        // mono lowers computed heads through `lower_expr(head)` and needs the
        // full function shape there. The type currently being consumed lives
        // in the local `cur_ty`.
        let mut cur_ty = hf.ty.clone();
        for a in args {
            let tau = self.typer.new_var(VarKind::Ordinary);
            let rho = self.typer.new_var(VarKind::Ordinary);
            self.typer.unify(
                &cur_ty,
                &UType::fun(UType::Var(tau), UType::Var(rho)),
                span,
                &hint_ctx(ctx, "application — the callee must be a function"),
            )?;
            let at = self.infer_expr(a, env, "argument")?;
            self.typer.unify(&at.ty, &UType::Var(tau), span, &hint_ctx(ctx, "argument type"))?;
            arg_typed.push(at);
            cur_ty = UType::Var(rho);
        }
        let out_ty = cur_ty;
        Ok(self.mk(TypedExpr::App { head: Box::new(hf), args: arg_typed, callee, span }, out_ty))
    }

    fn infer_ctor_value(&mut self, name: &str, span: Span) -> Result<TypedE, TypeError> {
        let info = self.resolve_ctor(name, span)?;
        if !info.is_nullary() {
            return Err(TypeError::new(
                span,
                format!(
                    "constructor `{name}` takes {} field(s) — a bare non-nullary constructor is not a value in v1; apply it (e.g. `{name} e`{})",
                    info.arity(),
                    if info.arity() >= 2 { ", e2)" } else { "" }
                ),
            ));
        }
        let args: Vec<UType> = (0..info.adt.tyvar_names.len())
            .map(|_| UType::Var(self.typer.new_var(VarKind::Ordinary)))
            .collect();
        let ty = UType::adt(info.adt.clone(), args);
        Ok(self.mk(TypedExpr::Var { target: RefTarget::Ctor(info), span }, ty))
    }

    fn infer_ctor_app(&mut self, name: &str, args: &[Box<Expr>], span: Span, env: &Env, ctx: &str) -> Result<TypedE, TypeError> {
        let info = self.resolve_ctor(name, span)?;
        let k = info.arity();
        if k == 0 {
            return Err(TypeError::new(
                span,
                format!("nullary constructor `{name}` applied to {} argument(s) — it is already a value", args.len()),
            ));
        }
        if args.len() != 1 {
            return Err(TypeError::new(
                span,
                format!(
                    "constructor `{name}` takes {k} field(s) — application is unary with tuple fields: `{name} (e1, …)`"
                ),
            ));
        }
        let aargs: Vec<UType> = (0..info.adt.tyvar_names.len())
            .map(|_| UType::Var(self.typer.new_var(VarKind::Ordinary)))
            .collect();
        let field_tys = instantiate_fields(&aargs, &info.fields);
        let result_ty = UType::adt(info.adt.clone(), aargs.clone());
        let expected = if k == 1 { field_tys[0].clone() } else { UType::tuple(field_tys.clone()) };
        let at = self.infer_expr(&args[0], env, &hint_ctx(ctx, "constructor argument"))?;
        self.typer.unify(&at.ty, &expected, span, &hint_ctx(ctx, &format!("constructor `{name}`")))?;
        // The head node carries the constructor's application type
        // (fields → result) so M3 sees a well-typed spine.
        let head_ty = UType::fun(expected, result_ty.clone());
        let head_node = self.mk(
            TypedExpr::Var { target: RefTarget::Ctor(info.clone()), span: args[0].span() },
            head_ty,
        );
        Ok(self.mk(
            TypedExpr::App { head: Box::new(head_node), args: vec![at], callee: Some(Callee::Ctor(info)), span },
            result_ty,
        ))
    }

    /// Resolve a constructor name (namespace-as-value and unknown-ctor errors).
    fn resolve_ctor(&self, name: &str, span: Span) -> Result<Arc<CtorInfo>, TypeError> {
        if NAMESPACES.contains(&name) {
            return Err(TypeError::new(
                span,
                format!("`{name}` is a compiler-provided namespace — qualified access only (e.g. `{name}.member`); it is not a value or constructor"),
            ));
        }
        self.env
            .get_ctor(name)
            .ok_or_else(|| TypeError::new(span, format!("unknown constructor `{name}`")))
    }

    fn infer_qualified(&mut self, module: &str, item: &str, span: Span) -> Result<TypedE, TypeError> {
        let ns = match self.env.ns_members(module) {
            Some(n) => n,
            None => {
                return Err(TypeError::new(
                    span,
                    format!(
                        "unknown namespace `{module}` — v1 provides the compiler namespaces only ({})",
                        NAMESPACES.join(", ")
                    ),
                ))
            }
        };
        let info = match ns.get(item) {
            Some(i) => i.clone(),
            None => {
                return Err(TypeError::new(span, format!("unknown member `{module}.{item}`")))
            }
        };
        let (ty, sub) = instantiate(&mut self.typer, &info.scheme);
        for &(qv, ck) in &info.scheme.constraints {
            if let Some(&fresh) = sub.get(&qv) {
                self.typer.record_constraint(fresh, ck, span);
            }
        }
        // M5: a member of a COMPILED namespace resolves to its actual
        // top-level binding (the stdlib definition carries the scheme) —
        // mono instantiates it exactly like a user function reference, so
        // instances are shared/specialized per concrete type. Only the
        // runtime-owned namespaces (`raw`, and the standalone builtin path)
        // keep the `Qualified`/`Callee::Namespace` builtin shape.
        if info.kind == RefKind::TopValue {
            let name = self.top_values[info.slot as usize].name.clone();
            return Ok(self.mk(
                TypedExpr::Var { target: RefTarget::Top { id: info.slot, name }, span },
                ty,
            ));
        }
        Ok(self.mk(
            TypedExpr::Qualified { ns: module.to_string(), member: item.to_string(), span },
            ty,
        ))
    }

    /// Resolve a value reference (locals first — `env` is the scoped
    /// environment — then the top-level table) with scheme instantiation and
    /// constraint transfer.
    fn resolve_value_ref(&mut self, name: &str, span: Span, env: &Env) -> Result<(UType, RefTarget), TypeError> {
        if NAMESPACES.contains(&name) {
            return Err(TypeError::new(
                span,
                format!("`{name}` is a compiler-provided namespace — qualified access only (e.g. `{name}.member`); it is not a value"),
            ));
        }
        let info = match env.lookup_value(name) {
            None => return Err(TypeError::new(span, format!("unknown name `{name}`"))),
            Some(i) => i.clone(),
        };
        let (ty, sub) = instantiate(&mut self.typer, &info.scheme);
        for &(qv, ck) in &info.scheme.constraints {
            if let Some(&fresh) = sub.get(&qv) {
                self.typer.record_constraint(fresh, ck, span);
            }
        }
        let target = match info.kind {
            RefKind::Local => RefTarget::Local { slot: info.slot },
            RefKind::TopValue => RefTarget::Top { id: info.slot, name: name.to_string() },
            RefKind::MutableGlobal => RefTarget::MutableGlobal { id: info.slot, name: name.to_string() },
            RefKind::Extern => RefTarget::Extern { id: info.slot, name: name.to_string() },
            RefKind::Builtin => RefTarget::Builtin { name: name.to_string() },
            RefKind::Ctor | RefKind::NamespaceMember => {
                unreachable!("ctors/members live outside the value table")
            }
        };
        Ok((ty, target))
    }

    fn infer_binary(&mut self, op: BinOp, lhs: &Expr, rhs: &Expr, span: Span, env: &Env, ctx: &str) -> Result<TypedE, TypeError> {
        use BinOp::*;
        let hint = |s: &str| hint_ctx(ctx, s);
        match op {
            Add | Sub | Mul | Div | Mod | Land | Lor | Lxor | Lsl | Lsr | Asr => {
                // One shared integer kind for operands and result (brief §3.1:
                // operators are not width-polymorphic; unresolved kinds
                // default to i8 at the binding boundary).
                let kappa = self.typer.new_var(VarKind::Int);
                let l = self.infer_expr(lhs, env, "left operand")?;
                self.typer.unify(&l.ty, &UType::Var(kappa), span, &hint(&format!("in `{}` — operands must be integers", op.symbol())))?;
                let r = self.infer_expr(rhs, env, "right operand")?;
                self.typer.unify(&r.ty, &UType::Var(kappa), span, &hint(&format!("in `{}` — operands must be integers", op.symbol())))?;
                Ok(self.mk(
                    TypedExpr::Binary { op, lhs: Box::new(l), rhs: Box::new(r), span },
                    UType::Var(kappa),
                ))
            }
            Eq | Ne => {
                let l = self.infer_expr(lhs, env, "left operand")?;
                let r = self.infer_expr(rhs, env, "right operand")?;
                self.typer.unify(&l.ty, &r.ty, span, &hint(&format!("in `{}` — both sides must share one type", op.symbol())))?;
                let u = self.typer.resolve(&l.ty);
                // Concrete violations fire now (even with free variables
                // elsewhere); free-variable parts become pending constraints
                // resolved at declaration finalisation / M3.
                self.typer.check_eq_safe_concrete(&u, span)?;
                let mut free = vec![];
                self.free_vars_of(&u, &mut free);
                for v in free {
                    self.typer.record_constraint(v, ConstraintKind::EqSafe, span);
                }
                Ok(self.mk(TypedExpr::Binary { op, lhs: Box::new(l), rhs: Box::new(r), span }, UType::Prim(Prim::Bool)))
            }
            Lt | Le | Gt | Ge => {
                let l = self.infer_expr(lhs, env, "left operand")?;
                let r = self.infer_expr(rhs, env, "right operand")?;
                self.typer.unify(&l.ty, &r.ty, span, &hint(&format!("in `{}` — both sides must share one type", op.symbol())))?;
                let u = self.typer.resolve(&l.ty);
                let mut free = vec![];
                self.free_vars_of(&u, &mut free);
                if free.is_empty() {
                    // Concrete: only integers, char and string are ordered.
                    self.typer.check_ordered_concrete(&u, span)?;
                } else {
                    for v in free {
                        self.typer.record_constraint(v, ConstraintKind::Ordered, span);
                    }
                }
                Ok(self.mk(TypedExpr::Binary { op, lhs: Box::new(l), rhs: Box::new(r), span }, UType::Prim(Prim::Bool)))
            }
            And | Or => {
                let l = self.infer_expr(lhs, env, "left operand")?;
                self.typer.unify(&l.ty, &UType::Prim(Prim::Bool), span, &hint(&format!("`{}` operates on `bool`", op.symbol())))?;
                let r = self.infer_expr(rhs, env, "right operand")?;
                self.typer.unify(&r.ty, &UType::Prim(Prim::Bool), span, &hint(&format!("`{}` operates on `bool`", op.symbol())))?;
                Ok(self.mk(TypedExpr::Binary { op, lhs: Box::new(l), rhs: Box::new(r), span }, UType::Prim(Prim::Bool)))
            }
            Pipe => {
                // `x |> f` = `f x`.
                let l = self.infer_expr(lhs, env, "`|>` left operand")?;
                let r = self.infer_expr(rhs, env, "`|>` right operand")?;
                let rho = self.typer.new_var(VarKind::Ordinary);
                self.typer.unify(
                    &r.ty,
                    &UType::fun(l.ty.clone(), UType::Var(rho)),
                    span,
                    &hint("`|>` — the right operand must be a function of the left operand's type"),
                )?;
                Ok(self.mk(TypedExpr::Binary { op, lhs: Box::new(l), rhs: Box::new(r), span }, UType::Var(rho)))
            }
        }
    }

    // -- patterns ------------------------------------------------------------------

    /// Type a pattern against `expected`, binding its variables into `env`
    /// and rejecting duplicate binders within the pattern.
    ///
    /// F1 (stack safety): each pattern form is its own small method — the
    /// recursion `type_pattern → form → children` carries one form's locals
    /// per frame (same discipline as [`Self::infer_expr`]).
    fn type_pattern(&mut self, pat: &APat, expected: &UType, env: &mut Env, binders: &mut HashSet<String>) -> Result<TypedPat, TypeError> {
        let span = pat.span();
        let (node, ty): (TPat, UType) = match pat {
            APat::Wild(_) => (TPat::Wild(span), expected.clone()),
            APat::Var { name, .. } => {
                let slot = self.bind_binder(name, expected.clone(), env, binders, span)?;
                (TPat::Var { name: name.clone(), slot, span }, expected.clone())
            }
            APat::Int { text, .. } => self.tp_int(text, expected, span)?,
            APat::Char { value, .. } => {
                self.typer.unify(expected, &UType::Prim(Prim::Char), span, "char literal pattern")?;
                (TPat::Char { value: *value, span }, UType::Prim(Prim::Char))
            }
            APat::Str { value, .. } => self.tp_str(value, expected, span)?,
            APat::Bool { value, .. } => {
                self.typer.unify(expected, &UType::Prim(Prim::Bool), span, "bool literal pattern")?;
                (TPat::Bool { value: *value, span }, UType::Prim(Prim::Bool))
            }
            APat::Unit(_) => {
                self.typer.unify(expected, &UType::Prim(Prim::Unit), span, "unit pattern")?;
                (TPat::Unit(span), UType::Prim(Prim::Unit))
            }
            APat::Ctor { name, args, .. } => self.tp_ctor(name, args, expected, env, binders, span)?,
            APat::Tuple { items, .. } => self.tp_tuple(items, expected, env, binders, span)?,
            APat::List { items, .. } => self.tp_list(items, expected, env, binders, span)?,
            APat::Cons { head, tail, .. } => self.tp_cons(head, tail, expected, env, binders, span)?,
            APat::As { pat: inner, name, .. } => self.tp_as(inner, name, expected, env, binders, span)?,
            APat::Annotated { pat: inner, ty, .. } => self.tp_annotated(inner, ty, expected, env, binders, span)?,
        };
        Ok(TypedPat { node, ty })
    }

    fn tp_int(&mut self, text: &str, expected: &UType, span: Span) -> Result<(TPat, UType), TypeError> {
        let value = parse_int_literal(text);
        let kappa = self.typer.new_var(VarKind::Int);
        self.typer.int_obligations.push(IntObligation { value, var: kappa, span });
        self.typer.unify(&UType::Var(kappa), expected, span, "integer literal pattern")?;
        Ok((TPat::LitInt { text: text.to_string(), value, span }, UType::Var(kappa)))
    }

    fn tp_str(&mut self, value: &[u8], expected: &UType, span: Span) -> Result<(TPat, UType), TypeError> {
        if value.len() > MAX_CONTENT_LEN {
            return Err(TypeError::new(span, format!("string literal exceeds the {}-byte representable content ceiling", MAX_CONTENT_LEN)));
        }
        self.typer.unify(expected, &UType::Prim(Prim::String), span, "string literal pattern")?;
        Ok((TPat::Str { value: value.to_vec(), span }, UType::Prim(Prim::String)))
    }

    fn tp_ctor(&mut self, name: &str, args: &[APat], expected: &UType, env: &mut Env, binders: &mut HashSet<String>, span: Span) -> Result<(TPat, UType), TypeError> {
        let info = self.resolve_ctor(name, span)?;
        let k = info.arity();
        // Same surface validation as `exhaust::normalize` (defensive
        // duplication kept in sync by tests).
        let field_pats: Vec<&APat> = match (k, args.len()) {
            (0, 0) => vec![],
            (1, 1) => vec![&args[0]],
            (n, 1) if n >= 2 => match &args[0] {
                APat::Tuple { items, .. } if items.len() == n => items.iter().collect(),
                _ => return Err(TypeError::new(span, format!("constructor `{name}` takes {n} fields — apply it as `{name} (p1, …)`"))),
            },
            (n, 0) if n >= 1 => {
                return Err(TypeError::new(
                    span,
                    format!(
                        "constructor `{name}` takes {n} field(s) — a bare constructor with fields is rejected in this position; apply it in parentheses: `({name} …)`"
                    ),
                ))
            }
            (0, n) => return Err(TypeError::new(span, format!("nullary constructor `{name}` applied to {n} argument(s)"))),
            (n, m) => return Err(TypeError::new(span, format!("constructor `{name}` takes {n} field(s), got {m} argument group(s)"))),
        };
        let mut aargs: Vec<UType> = Vec::with_capacity(info.adt.tyvar_names.len());
        for _ in 0..info.adt.tyvar_names.len() {
            aargs.push(UType::Var(self.typer.new_var(VarKind::Ordinary)));
        }
        let pat_ty = UType::adt(info.adt.clone(), aargs.clone());
        self.typer.unify(&pat_ty, expected, span, &format!("constructor pattern `{name}`"))?;
        let field_tys = instantiate_fields(&aargs, &info.fields);
        let mut typed_args = vec![];
        for (i, fp) in field_pats.iter().enumerate() {
            let fty = field_tys.get(i).cloned().unwrap_or(UType::Prim(Prim::Unit));
            typed_args.push(self.type_pattern(fp, &fty, env, binders)?);
        }
        Ok((TPat::Ctor { ctor: info, args: typed_args, span }, pat_ty))
    }

    fn tp_tuple(&mut self, items: &[APat], expected: &UType, env: &mut Env, binders: &mut HashSet<String>, span: Span) -> Result<(TPat, UType), TypeError> {
        let mut fresh: Vec<UType> = Vec::with_capacity(items.len());
        for _ in items.iter() {
            fresh.push(UType::Var(self.typer.new_var(VarKind::Ordinary)));
        }
        self.typer.unify(expected, &UType::tuple(fresh.clone()), span, "tuple pattern")?;
        let mut typed = vec![];
        for (it, fty) in items.iter().zip(fresh.iter()) {
            typed.push(self.type_pattern(it, fty, env, binders)?);
        }
        Ok((TPat::Tuple { items: typed, span }, UType::tuple(fresh)))
    }

    fn tp_list(&mut self, items: &[APat], expected: &UType, env: &mut Env, binders: &mut HashSet<String>, span: Span) -> Result<(TPat, UType), TypeError> {
        let elem = self.typer.new_var(VarKind::Ordinary);
        let list_ty = self.list_type(UType::Var(elem));
        self.typer.unify(expected, &list_ty, span, "list pattern")?;
        let mut typed = vec![];
        for it in items {
            typed.push(self.type_pattern(it, &UType::Var(elem), env, binders)?);
        }
        Ok((TPat::List { items: typed, span }, list_ty))
    }

    fn tp_cons(&mut self, head: &APat, tail: &APat, expected: &UType, env: &mut Env, binders: &mut HashSet<String>, span: Span) -> Result<(TPat, UType), TypeError> {
        let elem = self.typer.new_var(VarKind::Ordinary);
        let list_ty = self.list_type(UType::Var(elem));
        self.typer.unify(expected, &list_ty, span, "cons pattern")?;
        let h = self.type_pattern(head, &UType::Var(elem), env, binders)?;
        let t = self.type_pattern(tail, &list_ty, env, binders)?;
        Ok((TPat::Cons { head: Box::new(h), tail: Box::new(t), span }, list_ty))
    }

    fn tp_as(&mut self, inner: &APat, name: &str, expected: &UType, env: &mut Env, binders: &mut HashSet<String>, span: Span) -> Result<(TPat, UType), TypeError> {
        let tp = self.type_pattern(inner, expected, env, binders)?;
        let slot = self.bind_binder(name, tp.ty.clone(), env, binders, span)?;
        let as_ty = tp.ty.clone();
        Ok((TPat::As { pat: Box::new(tp), name: name.to_string(), slot, span }, as_ty))
    }

    fn tp_annotated(&mut self, inner: &APat, ty: &AType, expected: &UType, env: &mut Env, binders: &mut HashSet<String>, span: Span) -> Result<(TPat, UType), TypeError> {
        let ann = self.conv_type(ty)?;
        let tp = self.type_pattern(inner, expected, env, binders)?;
        self.typer.unify(&tp.ty, &ann, span, "pattern annotation")?;
        Ok((TPat::Annotated { pat: Box::new(tp), ann: ann.clone(), span }, ann))
    }



    /// Bind a pattern variable, returning the inference-assigned local slot
    /// id (M3 handoff: the id is retained on [`TPat::Var`] / [`TPat::As`] so
    /// monomorphization can map [`RefTarget::Local`] references to binders).
    fn bind_binder(&mut self, name: &str, ty: UType, env: &mut Env, binders: &mut HashSet<String>, span: Span) -> Result<u32, TypeError> {
        if !binders.insert(name.to_string()) {
            return Err(TypeError::new(span, format!("duplicate binder `{name}` in pattern")));
        }
        let slot = self.next_slot;
        self.next_slot += 1;
        env.insert_local(
            name.to_string(),
            ValueInfo { scheme: Scheme::mono(ty), kind: RefKind::Local, span, slot },
        );
        Ok(slot)
    }

    // -- type conversion ---------------------------------------------------------------

    /// Convert an annotation/declaration type to a [`UType`]. Annotation type
    /// variables are ordinary variables scoped to this annotation (fresh per
    /// annotation, named per declaration for diagnostics) — no rigid skolems,
    /// no higher-rank (brief §3.1).
    fn conv_type(&mut self, t: &AType) -> Result<UType, TypeError> {
        let mut tvmap: HashMap<String, u32> = HashMap::new();
        self.conv_type_inner(t, &mut tvmap)
    }

    fn conv_type_inner(&mut self, t: &AType, tvmap: &mut HashMap<String, u32>) -> Result<UType, TypeError> {
        match t {
            AType::Var { name, span } => {
                if let Some(&id) = tvmap.get(name) {
                    return Ok(UType::Var(id));
                }
                let id = self.typer.new_var_named(VarKind::Ordinary, name);
                tvmap.insert(name.clone(), id);
                let _ = span;
                Ok(UType::Var(id))
            }
            AType::Con { name, args, span } => {
                if let Some(p) = Prim::from_name(name) {
                    if !args.is_empty() {
                        return Err(TypeError::new(*span, format!("primitive type `{name}` takes no type arguments")));
                    }
                    return Ok(UType::Prim(p));
                }
                let tc = match self.env.get_type_ctor(name) {
                    Some(c) => c,
                    None => {
                        return Err(TypeError::new(*span, format!("unknown type `{name}`")))
                    }
                };
                if args.len() != tc.arity {
                    return Err(TypeError::new(
                        *span,
                        format!("type `{name}` takes {} type argument(s), got {}", tc.arity, args.len()),
                    ));
                }
                let mut uargs = vec![];
                for a in args {
                    uargs.push(self.conv_type_inner(a, tvmap)?);
                }
                Ok(UType::adt(tc.def.clone(), uargs))
            }
            AType::Tuple { items, .. } => {
                let mut out = vec![];
                for it in items {
                    out.push(self.conv_type_inner(it, tvmap)?);
                }
                Ok(UType::tuple(out))
            }
            AType::Fun { arg, res, .. } => {
                let a = self.conv_type_inner(arg, tvmap)?;
                let r = self.conv_type_inner(res, tvmap)?;
                Ok(UType::fun(a, r))
            }
        }
    }

    /// Convert a type-declaration field type to a schematic [`crate::types::SchField`].
    fn conv_field(&mut self, t: &AType, tvmap: &HashMap<String, u32>, decl_name: &str) -> Result<crate::types::SchField, TypeError> {
        use crate::types::SchField;
        match t {
            AType::Var { name, span } => match tvmap.get(name) {
                Some(&i) => Ok(SchField::Slot(i)),
                None => Err(TypeError::new(*span, format!("unbound type variable `'{name}` in `type {decl_name}`"))),
            },
            AType::Con { name, args, span } => {
                if let Some(p) = Prim::from_name(name) {
                    if !args.is_empty() {
                        return Err(TypeError::new(*span, format!("primitive type `{name}` takes no type arguments")));
                    }
                    return Ok(SchField::Prim(p));
                }
                let tc = match self.env.get_type_ctor(name) {
                    Some(c) => c,
                    None => return Err(TypeError::new(*span, format!("unknown type `{name}` in `type {decl_name}` — a forward reference to a later type declaration is not allowed"))),
                };
                if args.len() != tc.arity {
                    return Err(TypeError::new(*span, format!("type `{name}` takes {} type argument(s), got {}", tc.arity, args.len())));
                }
                let mut subs = vec![];
                for a in args {
                    subs.push(self.conv_field(a, tvmap, decl_name)?);
                }
                Ok(SchField::Adt(tc.def.clone(), subs))
            }
            AType::Tuple { items, .. } => {
                let mut out = vec![];
                for it in items {
                    out.push(self.conv_field(it, tvmap, decl_name)?);
                }
                Ok(SchField::Tuple(out))
            }
            AType::Fun { arg, res, .. } => {
                let a = self.conv_field(arg, tvmap, decl_name)?;
                let r = self.conv_field(res, tvmap, decl_name)?;
                Ok(SchField::Fun(Box::new(a), Box::new(r)))
            }
        }
    }

    /// Extern signatures: scalar-only (i8 u8 i16 u16 i32 u32 char bool unit),
    /// curried arrow chains of scalars allowed; anything else (arrow-as-parameter,
    /// tuple/ADT/string/bytes/list/file/type-variable) is an error. Monomorphic.
    fn conv_extern_type(&mut self, t: &AType) -> Result<UType, TypeError> {
        let span = t.span();
        match t {
            AType::Fun { arg, res, .. } => {
                // Parameters must be scalars; the result may continue the
                // curried arrow chain (brief §3.4: arrow-as-parameter is an
                // error).
                let a = self.conv_extern_scalar(arg)?;
                let r = self.conv_extern_type(res)?;
                Ok(UType::fun(a, r))
            }
            AType::Var { .. } => Err(TypeError::new(span, "extern types are monomorphic — type variables are not allowed")),
            AType::Tuple { .. } => Err(TypeError::new(span, "tuple types are not allowed in extern signatures — extern types are scalar only")),
            AType::Con { name, args, .. } => {
                if !args.is_empty() {
                    return Err(TypeError::new(span, format!("type `{name}` takes type arguments — extern types are scalar only")));
                }
                match Prim::from_name(name) {
                    Some(p @ (Prim::I8 | Prim::I16 | Prim::I32 | Prim::U8 | Prim::U16 | Prim::U32 | Prim::Char | Prim::Bool | Prim::Unit)) => Ok(UType::Prim(p)),
                    Some(other) => Err(TypeError::new(span, format!("`{}` is not a scalar type — extern signatures accept i8 u8 i16 u16 i32 u32 char bool unit only", other.name()))),
                    None => Err(TypeError::new(span, format!("`{name}` is not a scalar type — extern signatures accept i8 u8 i16 u16 i32 u32 char bool unit only"))),
                }
            }
        }
    }

    /// An extern parameter position: scalar only (an arrow there is the
    /// rejected "arrow-as-parameter" shape).
    fn conv_extern_scalar(&mut self, t: &AType) -> Result<UType, TypeError> {
        match t {
            AType::Fun { .. } => Err(TypeError::new(
                t.span(),
                "arrow types are not allowed as extern parameters — extern signatures are curried chains of scalars (e.g. `u8 -> u16 -> unit`)",
            )),
            other => self.conv_extern_type(other),
        }
    }

    // -- generalization ------------------------------------------------------------------

    /// Generalize a binding type at its boundary: default integer kinds to
    /// `i8`, quantify the variables born inside the binding (level-based —
    /// outer-scope variables stay monomorphic), and move the constraints on
    /// quantified variables onto the scheme (the M2→M3 constraint interface).
    fn generalize(&mut self, ty: &UType, level: u32) -> Scheme {
        self.typer.default_ints_in(ty);
        let rty = self.typer.resolve(ty);
        let mut quant = vec![];
        // A closed type has no free variables — nothing to quantify (F2:
        // O(1) via the closed cache on deep chain types).
        if !self.typer.is_closed(&rty) {
            let mut seen = HashSet::new();
            self.collect_quantified(&rty, level, &mut quant, &mut seen);
        }
        let quant_repr: Vec<u32> = quant.iter().map(|v| self.typer.find(*v)).collect();
        // Move the constraints on quantified variables onto the scheme.
        // (Copy the var ids out first: the closure must not borrow
        // `self.typer` while `constraints` is borrowed.)
        let cvars: Vec<u32> = self.typer.constraints.iter().map(|c| c.var).collect();
        let reps: Vec<u32> = cvars.iter().map(|v| self.typer.find(*v)).collect();
        let mut scheme_constraints = vec![];
        let mut kept = vec![];
        for (c, rv) in self.typer.constraints.drain(..).zip(reps) {
            if quant_repr.contains(&rv) {
                scheme_constraints.push((rv, c.kind));
            } else {
                kept.push(c);
            }
        }
        self.typer.constraints = kept;
        Scheme { ty: rty, quantified: quant_repr, constraints: scheme_constraints }
    }

    /// Collect the free variable representatives born at/after `level`
    /// (share-aware: each distinct node visited once — F2).
    fn collect_quantified(&mut self, ty: &UType, level: u32, out: &mut Vec<u32>, seen: &mut HashSet<usize>) {
        if let Some(ptr) = UType::node_ptr(ty) {
            if !seen.insert(ptr) {
                return;
            }
        }
        match ty {
            UType::Var(id) => {
                let r = self.typer.find(*id);
                if self.typer.born(r) >= level && !out.contains(&r) {
                    out.push(r);
                }
            }
            UType::Prim(_) => {}
            UType::Adt(_, args) | UType::Tuple(args) => {
                for a in args.iter() {
                    self.collect_quantified(a, level, out, seen);
                }
            }
            UType::Fun(f) => {
                self.collect_quantified(&f.arg, level, out, seen);
                self.collect_quantified(&f.res, level, out, seen);
            }
        }
    }

    // -- small helpers ---------------------------------------------------------------------

    /// Deeply resolve every type in the typed AST (the M2→M3 handoff
    /// finalisation): bound chains — integer-kind defaults, concrete
    /// unifications — collapse to concrete primitives; only free variables
    /// (scheme-quantified ids) remain as [`UType::Var`]. Recursion is safe:
    /// accepted programs have AST nesting depth ≤ 256 (brief §3.7).
    fn resolve_typed(&mut self, decls: &mut [TypedDecl]) {
        for d in decls.iter_mut() {
            match d {
                TypedDecl::Let { b, .. } => self.resolve_binding(b),
                TypedDecl::LetRec { members, .. } => {
                    for b in members.iter_mut() {
                        self.resolve_binding(b);
                    }
                }
                TypedDecl::Type { .. } => {}
                TypedDecl::Extern { ty, .. } => {
                    let t = ty.clone();
                    *ty = self.typer.resolve(&t);
                }
            }
        }
    }

    fn resolve_binding(&mut self, b: &mut TypedBinding) {
        self.resolve_expr(&mut b.rhs);
        for p in b.params.iter_mut() {
            self.resolve_pat(p);
        }
        if let Some(a) = b.annotation.clone() {
            b.annotation = Some(self.typer.resolve(&a));
        }
        // The scheme body was resolved at generalisation time; its quantified
        // variable ids are the M3 instantiation interface — leave them.
    }

    fn resolve_pat(&mut self, tp: &mut TypedPat) {
        tp.ty = self.typer.resolve(&tp.ty);
        match &mut tp.node {
            TPat::Ctor { args, .. } => {
                for a in args.iter_mut() {
                    self.resolve_pat(a);
                }
            }
            TPat::Tuple { items, .. } | TPat::List { items, .. } => {
                for a in items.iter_mut() {
                    self.resolve_pat(a);
                }
            }
            TPat::Cons { head, tail, .. } => {
                self.resolve_pat(head);
                self.resolve_pat(tail);
            }
            TPat::As { pat, .. } => self.resolve_pat(pat),
            TPat::Annotated { pat, ann, .. } => {
                self.resolve_pat(pat);
                let a = ann.clone();
                *ann = self.typer.resolve(&a);
            }
            _ => {}
        }
    }

    fn resolve_expr(&mut self, te: &mut TypedE) {
        te.ty = self.typer.resolve(&te.ty);
        match &mut te.node {
            TypedExpr::Tuple { items, .. } | TypedExpr::List { items, .. } => {
                for i in items.iter_mut() {
                    self.resolve_expr(i);
                }
            }
            TypedExpr::App { head, args, .. } => {
                self.resolve_expr(head);
                for a in args.iter_mut() {
                    self.resolve_expr(a);
                }
            }
            TypedExpr::Cons { head, tail, .. } => {
                self.resolve_expr(head);
                self.resolve_expr(tail);
            }
            TypedExpr::Unary { operand, .. } => self.resolve_expr(operand),
            TypedExpr::Binary { lhs, rhs, .. } => {
                self.resolve_expr(lhs);
                self.resolve_expr(rhs);
            }
            TypedExpr::Assign { value, .. } => self.resolve_expr(value),
            TypedExpr::Sequence { lhs, rhs, .. } => {
                self.resolve_expr(lhs);
                self.resolve_expr(rhs);
            }
            TypedExpr::If(ti) => {
                self.resolve_expr(&mut ti.cond);
                self.resolve_expr(&mut ti.then_branch);
                self.resolve_expr(&mut ti.else_branch);
                for (c, b) in ti.elifs.iter_mut() {
                    self.resolve_expr(c);
                    self.resolve_expr(b);
                }
            }
            TypedExpr::Match { scrutinee, arms, .. } => {
                self.resolve_expr(scrutinee);
                for arm in arms.iter_mut() {
                    self.resolve_pat(&mut arm.pat);
                    self.resolve_expr(&mut arm.body);
                }
            }
            TypedExpr::Fun { params, body, .. } => {
                for p in params.iter_mut() {
                    self.resolve_pat(p);
                }
                self.resolve_expr(body);
            }
            TypedExpr::LetIn { binding, body, .. } => {
                self.resolve_binding(binding);
                self.resolve_expr(body);
            }
            TypedExpr::Block { bindings, body, .. } => {
                for b in bindings.iter_mut() {
                    self.resolve_binding(b);
                }
                self.resolve_expr(body);
            }
            TypedExpr::Annotated { expr, ann, .. } => {
                self.resolve_expr(expr);
                let a = ann.clone();
                *ann = self.typer.resolve(&a);
            }
            _ => {}
        }
    }

    fn first_free_var(&mut self, ty: &UType) -> Option<u32> {
        let mut out = vec![];
        self.free_vars_of(ty, &mut out);
        out.into_iter().next()
    }

    /// Collect the free variable representatives of a type (share-aware —
    /// F2: bindings are followed, each distinct node visited once).
    fn free_vars_of(&mut self, ty: &UType, out: &mut Vec<u32>) {
        let mut seen = HashSet::new();
        self.free_vars_walk(ty, out, &mut seen);
    }

    fn free_vars_walk(&mut self, ty: &UType, out: &mut Vec<u32>, seen: &mut HashSet<usize>) {
        if let Some(ptr) = UType::node_ptr(ty) {
            if !seen.insert(ptr) {
                return;
            }
        }
        match ty {
            UType::Var(id) => {
                let r = self.typer.find(*id);
                if !out.contains(&r) {
                    out.push(r);
                }
            }
            UType::Prim(_) => {}
            UType::Adt(_, args) | UType::Tuple(args) => {
                for a in args.iter() {
                    self.free_vars_walk(a, out, seen);
                }
            }
            UType::Fun(f) => {
                self.free_vars_walk(&f.arg, out, seen);
                self.free_vars_walk(&f.res, out, seen);
            }
        }
    }
}

fn fold_fun(params: &[UType], res: UType) -> UType {
    let mut t = res;
    for p in params.iter().rev() {
        t = UType::fun(p.clone(), t);
    }
    t
}

fn hint_ctx(ctx: &str, s: &str) -> String {
    if ctx.is_empty() {
        s.to_string()
    } else {
        format!("{s} ({ctx})")
    }
}
// ---------------------------------------------------------------------------
// Unit tests (the acceptance suite proper lives in tests/typecheck.rs)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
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

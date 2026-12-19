use std::sync::Arc;

use crate::ast::{BinOp, UnaryOp};
use crate::span::Span;
use crate::types::{AdtDef, ConstraintKind, CtorInfo, RefKind, Scheme, UType};
use crate::unify::Typer;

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
/// (see [`super::typecheck_program`]) so debug-build frame sizes cannot overflow.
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
    pub(super) typer: Typer,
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

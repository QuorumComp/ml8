//! ml8 abstract syntax tree (M1, IMPLEMENTATION-PLAN task 5): spans on every
//! v1 form — top-level decls (`let`, `let rec … and …`, `type … [and …]`,
//! `let mutable`, `extern`), expressions, patterns and types.
//!
//! The AST is owned (no source lifetime): identifier text and string-literal
//! content are copied out of the token stream by the parser actions.
//!
//! Surface notes pinned by the M1 spike (see the report / DESIGN-BRIEF §4):
//! - Layout blocks are explicit [`Expr::Block`] nodes (`BlkOpen … BlkClose`).
//! - Constructor application in expressions is a general [`Expr::App`] with a
//!   [`Expr::Ctor`] head (`B (e1, e2)` = App{Ctor B, \[Tuple\]}); M2 classifies.
//! - `fun p1 p2 -> e` carries both parameter patterns in one [`Expr::Fun`]
//!   (the multi-param sugar the plan allows).
//! - `if … elif … else …` keeps its `elif` chain explicit in [`Expr::If`].
//! - Parameter-position patterns ([`Pattern`]) exclude bare constructor
//!   application (`Some x` as a bare parameter would be ambiguous with two
//!   parameters); parenthesised `(Some x)` is fine. Match-pattern positions
//!   allow the greedy bare application form.
//! - M1 follow-up ratifications (M2 handoff): patterns also include the unit
//!   literal `()` ([`Pattern::Unit`]) and negative integer literals
//!   (`-1`, [`Pattern::Int`] with a `-`-prefixed text whose span covers the
//!   minus); `let … in`/`if`/`fun`/`match` are expression-level (TopE) forms
//!   with greedy tails (a trailing `;` attaches to the innermost tail).
//!
//! **Nesting bound:** accepted programs have AST nesting depth ≤
//! [`MAX_NESTING_DEPTH`] (256), enforced iteratively by [`check_nesting_depth`]
//! at the parse entry (deeper input is a clean diagnostic, never a crash).
//! Later passes (M2–M4) may rely on this bound for recursion or must be
//! iterative themselves.

use crate::span::Span;

/// A whole parsed source file: top-level declarations in source order.
pub type Program = Vec<Decl>;

// ---------------------------------------------------------------------------
// Types
// ---------------------------------------------------------------------------

/// Types (DESIGN-BRIEF §4): primitives/named types with postfix application,
/// type variables, tuples, functions. Parentheses are grouping only and do
/// not produce a node.
#[derive(Clone, Debug)]
pub enum Type {
    /// Type variable `'a`.
    Var { name: String, span: Span },
    /// Named type with postfix application arguments: `i8`, `string`,
    /// `list 'a`, `result 'a 'e`.
    Con { name: String, args: Vec<Type>, span: Span },
    /// Tuple type `a * b * …`.
    Tuple { items: Vec<Type>, span: Span },
    /// Function type `a -> b` (right-associative).
    Fun { arg: Box<Type>, res: Box<Type>, span: Span },
}

// ---------------------------------------------------------------------------
// Patterns
// ---------------------------------------------------------------------------

/// Patterns (DESIGN-BRIEF §3.2/§4): variables, `_`, literal patterns
/// (unit `()`, int — including negative `-1` — char, string, bool), tuples,
/// constructor application, list/cons, nested patterns, `as`, annotations.
/// No or-patterns/guards in v1.
#[derive(Clone, Debug)]
pub enum Pattern {
    Wild(Span),
    Var { name: String, span: Span },
    /// Integer literal pattern. `text` is the digit text, prefixed with `-`
    /// for negative literals (`-` immediately followed by an integer
    /// literal; the span covers the minus). M2 range-checks the value.
    Int { text: String, span: Span },
    Char { value: u8, span: Span },
    Str { value: Vec<u8>, span: Span },
    Bool { value: bool, span: Span },
    /// Unit literal pattern `()` (M1 follow-up ratification; additive).
    Unit(Span),
    /// Constructor pattern: `None` (0 args), `Some p` (1 arg, greedy),
    /// `B (p1, p2)` (1 arg = tuple). M2 validates arity against the decl.
    Ctor { name: String, args: Vec<Pattern>, span: Span },
    Tuple { items: Vec<Pattern>, span: Span },
    List { items: Vec<Pattern>, span: Span },
    Cons { head: Box<Pattern>, tail: Box<Pattern>, span: Span },
    As { pat: Box<Pattern>, name: String, span: Span },
    Annotated { pat: Box<Pattern>, ty: Box<Type>, span: Span },
}

// ---------------------------------------------------------------------------
// Expressions
// ---------------------------------------------------------------------------

/// Binary operators of the §4 precedence table (levels that share an AST
/// node; associativity/level are the parser's business).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Land,
    Lor,
    Lxor,
    Lsl,
    Lsr,
    Asr,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And, // &&
    Or,  // ||
    Pipe, // |>
}

impl BinOp {
    pub fn symbol(&self) -> &'static str {
        match self {
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::Mul => "*",
            BinOp::Div => "/",
            BinOp::Mod => "mod",
            BinOp::Land => "land",
            BinOp::Lor => "lor",
            BinOp::Lxor => "lxor",
            BinOp::Lsl => "lsl",
            BinOp::Lsr => "lsr",
            BinOp::Asr => "asr",
            BinOp::Eq => "=",
            BinOp::Ne => "<>",
            BinOp::Lt => "<",
            BinOp::Le => "<=",
            BinOp::Gt => ">",
            BinOp::Ge => ">=",
            BinOp::And => "&&",
            BinOp::Or => "||",
            BinOp::Pipe => "|>",
        }
    }
}

/// Prefix operators: unary minus and `not`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum UnaryOp {
    Neg,
    Not,
}

/// One `| pattern -> body` arm of a `match`.
#[derive(Clone, Debug)]
pub struct Arm {
    pub pat: Pattern,
    pub body: Expr,
    pub span: Span,
}

/// A `let` binding (top-level, `let rec` group member, block item, or
/// explicit `in` binding). `mutable` is parsed wherever `let mutable`
/// appears; M2 enforces that it is only valid at top level and that its
/// `: t` annotation is required (brief §3.3/§4).
#[derive(Clone, Debug)]
pub struct LetBinding {
    pub mutable: bool,
    pub name: String,
    pub name_span: Span,
    /// Function-abbreviation parameters (patterns); empty for value bindings.
    pub params: Vec<Pattern>,
    pub annotation: Option<Box<Type>>,
    pub rhs: Expr,
    /// Span of the whole `let … = rhs` (excludes any trailing `in`).
    pub span: Span,
}

/// `if c then t elif … else e`.
#[derive(Clone, Debug)]
pub struct IfExpr {
    pub cond: Box<Expr>,
    pub then_branch: Box<Expr>,
    pub elifs: Vec<(Box<Expr>, Box<Expr>)>,
    pub else_branch: Box<Expr>,
    pub span: Span,
}

/// Expressions (DESIGN-BRIEF §3.2/§4).
#[derive(Clone, Debug)]
pub enum Expr {
    Unit(Span),
    Int { text: String, span: Span },
    Str { value: Vec<u8>, span: Span },
    Char { value: u8, span: Span },
    Bool { value: bool, span: Span },
    Var { name: String, span: Span },
    /// Bare uppercase reference (constructor or, misused, a namespace name —
    /// M2 validates).
    Ctor { name: String, span: Span },
    /// Qualified access `Module.name` / `raw.peek8` (v1: compiler-provided
    /// namespaces only; M2 validates the list).
    Qualified { module: String, item: String, span: Span },
    Tuple { items: Vec<Box<Expr>>, span: Span },
    /// List literal `[e1; e2]` (empty for `[]`).
    List { items: Vec<Box<Expr>>, span: Span },
    /// Application; head is a Var/Ctor/Qualified/etc., args are atoms.
    App { head: Box<Expr>, args: Vec<Box<Expr>>, span: Span },
    /// Cons `e1 :: e2` (right-associative at the parser level).
    Cons { head: Box<Expr>, tail: Box<Expr>, span: Span },
    /// Prefix `-` / `not` (unary level; operand includes applications).
    Unary { op: UnaryOp, operand: Box<Expr>, span: Span },
    Binary { op: BinOp, lhs: Box<Expr>, rhs: Box<Expr>, span: Span },
    /// Assignment `g <- e` (target must be a bare top-level mutable global —
    /// M2 enforces; result type `unit`). Non-associative.
    Assign { target: Box<Expr>, value: Box<Expr>, span: Span },
    /// Sequencing `e1; e2` (requires `e1 : unit` — M2).
    Sequence { lhs: Box<Expr>, rhs: Box<Expr>, span: Span },
    If(IfExpr),
    Match { scrutinee: Box<Expr>, arms: Vec<Arm>, span: Span },
    /// `fun p1 … pn -> e` (n ≥ 1; multi-param sugar over nested lambdas).
    Fun { params: Vec<Pattern>, body: Box<Expr>, span: Span },
    /// Explicit `let … in …`.
    LetIn { binding: Box<LetBinding>, body: Box<Expr>, span: Span },
    /// Layout block: `BlkOpen` bindings* body `BlkClose`.
    Block { bindings: Vec<LetBinding>, body: Box<Expr>, span: Span },
    /// Annotation `(e : t)`.
    Annotated { expr: Box<Expr>, ty: Box<Type>, span: Span },
}

// ---------------------------------------------------------------------------
// Declarations
// ---------------------------------------------------------------------------

/// One constructor alternative of a type declaration: `A` (nullary) or
/// `B of i8 * string` (fields split from the tuple type).
#[derive(Clone, Debug)]
pub struct CtorDef {
    pub name: String,
    pub name_span: Span,
    pub fields: Vec<Type>,
    pub span: Span,
}

/// `type name 'tyvars… = Ctor | Ctor of …`.
#[derive(Clone, Debug)]
pub struct TypeDecl {
    pub name: String,
    pub name_span: Span,
    pub tyvars: Vec<(String, Span)>,
    pub ctors: Vec<CtorDef>,
    pub span: Span,
}

/// Top-level declaration (DESIGN-BRIEF §4): `let`, `let rec … and …`,
/// `type … [and …]`, `extern name : type`.
#[derive(Clone, Debug)]
pub enum Decl {
    Let(LetBinding),
    /// `let rec … and …` group — functions only (M2 enforces), mutually in
    /// scope within the group.
    LetRec { members: Vec<LetBinding>, span: Span },
    /// `type … [and …]` group.
    Type { decls: Vec<TypeDecl>, span: Span },
    Extern { name: String, ty: Box<Type>, span: Span },
}

// ---------------------------------------------------------------------------
// Span accessors (diagnostics; M2 reports spans on every node)
// ---------------------------------------------------------------------------

impl Type {
    pub fn span(&self) -> Span {
        match self {
            Type::Var { span, .. } => *span,
            Type::Con { span, .. } => *span,
            Type::Tuple { span, .. } => *span,
            Type::Fun { span, .. } => *span,
        }
    }
}

impl Pattern {
    pub fn span(&self) -> Span {
        match self {
            Pattern::Wild(s) => *s,
            Pattern::Var { span, .. } => *span,
            Pattern::Int { span, .. } => *span,
            Pattern::Char { span, .. } => *span,
            Pattern::Str { span, .. } => *span,
            Pattern::Bool { span, .. } => *span,
            Pattern::Unit(s) => *s,
            Pattern::Ctor { span, .. } => *span,
            Pattern::Tuple { span, .. } => *span,
            Pattern::List { span, .. } => *span,
            Pattern::Cons { span, .. } => *span,
            Pattern::As { span, .. } => *span,
            Pattern::Annotated { span, .. } => *span,
        }
    }
}

impl Arm {
    pub fn span(&self) -> Span {
        self.span
    }
}

impl IfExpr {
    pub fn span(&self) -> Span {
        self.span
    }
}

impl Expr {
    pub fn span(&self) -> Span {
        match self {
            Expr::Unit(s) => *s,
            Expr::Int { span, .. } => *span,
            Expr::Str { span, .. } => *span,
            Expr::Char { span, .. } => *span,
            Expr::Bool { span, .. } => *span,
            Expr::Var { span, .. } => *span,
            Expr::Ctor { span, .. } => *span,
            Expr::Qualified { span, .. } => *span,
            Expr::Tuple { span, .. } => *span,
            Expr::List { span, .. } => *span,
            Expr::App { span, .. } => *span,
            Expr::Cons { span, .. } => *span,
            Expr::Unary { span, .. } => *span,
            Expr::Binary { span, .. } => *span,
            Expr::Assign { span, .. } => *span,
            Expr::Sequence { span, .. } => *span,
            Expr::If(i) => i.span,
            Expr::Match { span, .. } => *span,
            Expr::Fun { span, .. } => *span,
            Expr::LetIn { span, .. } => *span,
            Expr::Block { span, .. } => *span,
            Expr::Annotated { span, .. } => *span,
        }
    }
}

impl LetBinding {
    pub fn span(&self) -> Span {
        self.span
    }
}

impl CtorDef {
    pub fn span(&self) -> Span {
        self.span
    }
}

impl TypeDecl {
    pub fn span(&self) -> Span {
        self.span
    }
}

impl Decl {
    pub fn span(&self) -> Span {
        match self {
            Decl::Let(b) => b.span,
            Decl::LetRec { span, .. } => *span,
            Decl::Type { span, .. } => *span,
            Decl::Extern { span, .. } => *span,
        }
    }
}

// ---------------------------------------------------------------------------
// Nesting-depth guard (M1 follow-up ratification: accepted programs have AST
// nesting depth ≤ MAX_NESTING_DEPTH; deeper input is a clean diagnostic,
// never a stack-overflow crash — `dump` recursion below is only safe because
// of this bound. M2–M4 passes may rely on the bound or be iterative.)
// ---------------------------------------------------------------------------

/// Maximum accepted AST nesting depth (ratified budget). Top-level
/// declarations are depth 0; every child node increments the depth.
pub const MAX_NESTING_DEPTH: usize = 256;

/// A nesting-budget violation with the span of the first node beyond the
/// bound.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DepthError {
    pub span: Span,
    pub depth: usize,
    pub limit: usize,
}

/// One node of the iterative depth walk: a reference to any AST node plus its
/// current depth.
enum WalkNode<'a> {
    Decl(&'a Decl, usize),
    Binding(&'a LetBinding, usize),
    Arm(&'a Arm, usize),
    If(&'a IfExpr, usize),
    CtorDef(&'a CtorDef, usize),
    TypeDecl(&'a TypeDecl, usize),
    Expr(&'a Expr, usize),
    Pattern(&'a Pattern, usize),
    Type(&'a Type, usize),
}

impl<'a> WalkNode<'a> {
    fn span(&self) -> Span {
        match self {
            WalkNode::Decl(d, _) => d.span(),
            WalkNode::Binding(b, _) => b.span(),
            WalkNode::Arm(a, _) => a.span(),
            WalkNode::If(i, _) => i.span(),
            WalkNode::CtorDef(c, _) => c.span(),
            WalkNode::TypeDecl(t, _) => t.span(),
            WalkNode::Expr(e, _) => e.span(),
            WalkNode::Pattern(p, _) => p.span(),
            WalkNode::Type(t, _) => t.span(),
        }
    }

    /// The child nodes at depth+1.
    fn children(&self) -> Vec<WalkNode<'a>> {
        match self {
            WalkNode::Decl(d, k) => match d {
                Decl::Let(b) => vec![WalkNode::Binding(b, *k + 1)],
                Decl::LetRec { members, .. } => {
                    members.iter().map(|b| WalkNode::Binding(b, *k + 1)).collect()
                }
                Decl::Type { decls, .. } => {
                    decls.iter().map(|t| WalkNode::TypeDecl(t, *k + 1)).collect()
                }
                Decl::Extern { ty, .. } => vec![WalkNode::Type(ty, *k + 1)],
            },
            WalkNode::Binding(b, k) => {
                let mut v = vec![WalkNode::Expr(&b.rhs, *k + 1)];
                for p in &b.params {
                    v.push(WalkNode::Pattern(p, *k + 1));
                }
                if let Some(t) = &b.annotation {
                    v.push(WalkNode::Type(t, *k + 1));
                }
                v
            }
            WalkNode::Arm(a, k) => {
                vec![WalkNode::Pattern(&a.pat, *k + 1), WalkNode::Expr(&a.body, *k + 1)]
            }
            WalkNode::If(i, k) => {
                let mut v = vec![
                    WalkNode::Expr(&i.cond, *k + 1),
                    WalkNode::Expr(&i.then_branch, *k + 1),
                    WalkNode::Expr(&i.else_branch, *k + 1),
                ];
                for (c, b) in &i.elifs {
                    v.push(WalkNode::Expr(c, *k + 1));
                    v.push(WalkNode::Expr(b, *k + 1));
                }
                v
            }
            WalkNode::CtorDef(c, k) => {
                c.fields.iter().map(|t| WalkNode::Type(t, *k + 1)).collect()
            }
            WalkNode::TypeDecl(t, k) => {
                // Tyvars are name+span leaves (no children); ctor defs carry
                // the field types.
                t.ctors.iter().map(|c| WalkNode::CtorDef(c, *k + 1)).collect()
            }
            WalkNode::Expr(e, k) => match e {
                Expr::Unit(_)
                | Expr::Int { .. }
                | Expr::Str { .. }
                | Expr::Char { .. }
                | Expr::Bool { .. }
                | Expr::Var { .. }
                | Expr::Ctor { .. }
                | Expr::Qualified { .. } => vec![],
                Expr::Tuple { items, .. } => {
                    items.iter().map(|i| WalkNode::Expr(i, *k + 1)).collect()
                }
                Expr::List { items, .. } => {
                    items.iter().map(|i| WalkNode::Expr(i, *k + 1)).collect()
                }
                Expr::App { head, args, .. } => {
                    let mut v = vec![WalkNode::Expr(head, *k + 1)];
                    v.extend(args.iter().map(|a| WalkNode::Expr(a, *k + 1)));
                    v
                }
                Expr::Cons { head, tail, .. } => {
                    vec![WalkNode::Expr(head, *k + 1), WalkNode::Expr(tail, *k + 1)]
                }
                Expr::Unary { operand, .. } => vec![WalkNode::Expr(operand, *k + 1)],
                Expr::Binary { lhs, rhs, .. } => {
                    vec![WalkNode::Expr(lhs, *k + 1), WalkNode::Expr(rhs, *k + 1)]
                }
                Expr::Assign { target, value, .. } => {
                    vec![WalkNode::Expr(target, *k + 1), WalkNode::Expr(value, *k + 1)]
                }
                Expr::Sequence { lhs, rhs, .. } => {
                    vec![WalkNode::Expr(lhs, *k + 1), WalkNode::Expr(rhs, *k + 1)]
                }
                Expr::If(i) => vec![WalkNode::If(i, *k + 1)],
                Expr::Match { scrutinee, arms, .. } => {
                    let mut v = vec![WalkNode::Expr(scrutinee, *k + 1)];
                    v.extend(arms.iter().map(|a| WalkNode::Arm(a, *k + 1)));
                    v
                }
                Expr::Fun { params, body, .. } => {
                    let mut v = vec![WalkNode::Expr(body, *k + 1)];
                    v.extend(params.iter().map(|p| WalkNode::Pattern(p, *k + 1)));
                    v
                }
                Expr::LetIn { binding, body, .. } => {
                    vec![WalkNode::Binding(binding, *k + 1), WalkNode::Expr(body, *k + 1)]
                }
                Expr::Block { bindings, body, .. } => {
                    let mut v = vec![WalkNode::Expr(body, *k + 1)];
                    v.extend(bindings.iter().map(|b| WalkNode::Binding(b, *k + 1)));
                    v
                }
                Expr::Annotated { expr, ty, .. } => {
                    vec![WalkNode::Expr(expr, *k + 1), WalkNode::Type(ty, *k + 1)]
                }
            },
            WalkNode::Pattern(p, k) => match p {
                Pattern::Wild(_)
                | Pattern::Var { .. }
                | Pattern::Int { .. }
                | Pattern::Char { .. }
                | Pattern::Str { .. }
                | Pattern::Bool { .. }
                | Pattern::Unit(_) => vec![],
                Pattern::Ctor { args, .. } => {
                    args.iter().map(|a| WalkNode::Pattern(a, *k + 1)).collect()
                }
                Pattern::Tuple { items, .. } | Pattern::List { items, .. } => {
                    items.iter().map(|i| WalkNode::Pattern(i, *k + 1)).collect()
                }
                Pattern::Cons { head, tail, .. } => {
                    vec![WalkNode::Pattern(head, *k + 1), WalkNode::Pattern(tail, *k + 1)]
                }
                Pattern::As { pat, .. } => vec![WalkNode::Pattern(pat, *k + 1)],
                Pattern::Annotated { pat, ty, .. } => {
                    vec![WalkNode::Pattern(pat, *k + 1), WalkNode::Type(ty, *k + 1)]
                }
            },
            WalkNode::Type(t, k) => match t {
                Type::Var { .. } => vec![],
                Type::Con { args, .. } => {
                    args.iter().map(|a| WalkNode::Type(a, *k + 1)).collect()
                }
                Type::Tuple { items, .. } => {
                    items.iter().map(|i| WalkNode::Type(i, *k + 1)).collect()
                }
                Type::Fun { arg, res, .. } => {
                    vec![WalkNode::Type(arg, *k + 1), WalkNode::Type(res, *k + 1)]
                }
            },
        }
    }
}

/// Iteratively check that every node of `program` sits at depth ≤ `limit`
/// (top-level declarations are depth 0). Returns the first violation with the
/// offending node's span. Iterative on purpose: no recursion, so arbitrarily
/// deep input cannot overflow the stack here (the bound exists precisely so
/// the recursive `dump` and later passes stay safe).
pub fn check_nesting_depth(program: &[Decl], limit: usize) -> Result<(), DepthError> {
    let mut stack: Vec<WalkNode<'_>> =
        program.iter().map(|d| WalkNode::Decl(d, 0)).collect();
    while let Some(node) = stack.pop() {
        let depth = match node {
            WalkNode::Decl(_, d) => d,
            WalkNode::Binding(_, d) => d,
            WalkNode::Arm(_, d) => d,
            WalkNode::If(_, d) => d,
            WalkNode::CtorDef(_, d) => d,
            WalkNode::TypeDecl(_, d) => d,
            WalkNode::Expr(_, d) => d,
            WalkNode::Pattern(_, d) => d,
            WalkNode::Type(_, d) => d,
        };
        if depth > limit {
            return Err(DepthError { span: node.span(), depth, limit });
        }
        stack.extend(node.children());
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Dumping (s-expression form; golden tests + `ml8` binary output)
// ---------------------------------------------------------------------------

fn dump_bytes(v: &[u8]) -> String {
    let mut s = String::from("\"");
    for &b in v {
        match b {
            b'\n' => s.push_str("\\n"),
            b'\r' => s.push_str("\\r"),
            b'\t' => s.push_str("\\t"),
            b'"' => s.push_str("\\\""),
            b'\\' => s.push_str("\\\\"),
            0x20..=0x7e => s.push(b as char),
            _ => s.push_str(&format!("\\x{b:02x}")),
        }
    }
    s.push('"');
    s
}

fn dump_char(b: u8) -> String {
    match b {
        0x20..=0x7e if b != b'\'' && b != b'\\' => format!("'{}'", b as char),
        b'\'' => "'\\''".into(),
        b'\\' => "'\\\\'".into(),
        _ => format!("'\\x{b:02x}'"),
    }
}

impl Type {
    pub fn dump(&self) -> String {
        match self {
            Type::Var { name, .. } => format!("(var {name})"),
            Type::Con { name, args, .. } => {
                if args.is_empty() {
                    format!("(con {name})")
                } else {
                    let a: Vec<String> = args.iter().map(|t| t.dump()).collect();
                    format!("(con {name} {})", a.join(" "))
                }
            }
            Type::Tuple { items, .. } => {
                let a: Vec<String> = items.iter().map(|t| t.dump()).collect();
                format!("(tuple {})", a.join(" "))
            }
            Type::Fun { arg, res, .. } => format!("(-> {} {})", arg.dump(), res.dump()),
        }
    }
}

impl Pattern {
    pub fn dump(&self) -> String {
        match self {
            Pattern::Wild(_) => "(wild)".into(),
            Pattern::Var { name, .. } => format!("(var {name})"),
            Pattern::Int { text, .. } => format!("(int {text})"),
            Pattern::Char { value, .. } => format!("(char {})", dump_char(*value)),
            Pattern::Str { value, .. } => format!("(str {})", dump_bytes(value)),
            Pattern::Bool { value, .. } => format!("(bool {value})"),
            Pattern::Unit(_) => "(unit)".into(),
            Pattern::Ctor { name, args, .. } => {
                if args.is_empty() {
                    format!("(ctor {name})")
                } else {
                    let a: Vec<String> = args.iter().map(|p| p.dump()).collect();
                    format!("(ctor {name} {})", a.join(" "))
                }
            }
            Pattern::Tuple { items, .. } => {
                let a: Vec<String> = items.iter().map(|p| p.dump()).collect();
                format!("(tuple {})", a.join(" "))
            }
            Pattern::List { items, .. } => {
                if items.is_empty() {
                    "(list)".into()
                } else {
                    let a: Vec<String> = items.iter().map(|p| p.dump()).collect();
                    format!("(list {})", a.join(" "))
                }
            }
            Pattern::Cons { head, tail, .. } => format!("(:: {} {})", head.dump(), tail.dump()),
            Pattern::As { pat, name, .. } => format!("(as {} {name})", pat.dump()),
            Pattern::Annotated { pat, ty, .. } => format!("(ann {} : {})", pat.dump(), ty.dump()),
        }
    }
}

impl Expr {
    pub fn dump(&self) -> String {
        match self {
            Expr::Unit(_) => "(unit)".into(),
            Expr::Int { text, .. } => format!("(int {text})"),
            Expr::Str { value, .. } => format!("(str {})", dump_bytes(value)),
            Expr::Char { value, .. } => format!("(char {})", dump_char(*value)),
            Expr::Bool { value, .. } => format!("(bool {value})"),
            Expr::Var { name, .. } => format!("(var {name})"),
            Expr::Ctor { name, .. } => format!("(ctor {name})"),
            Expr::Qualified { module, item, .. } => format!("(qual {module}.{item})"),
            Expr::Tuple { items, .. } => {
                let a: Vec<String> = items.iter().map(|e| e.dump()).collect();
                format!("(tuple {})", a.join(" "))
            }
            Expr::List { items, .. } => {
                if items.is_empty() {
                    "(list)".into()
                } else {
                    let a: Vec<String> = items.iter().map(|e| e.dump()).collect();
                    format!("(list {})", a.join(" "))
                }
            }
            Expr::App { head, args, .. } => {
                let a: Vec<String> =
                    std::iter::once(head.dump()).chain(args.iter().map(|e| e.dump())).collect();
                format!("(app {})", a.join(" "))
            }
            Expr::Cons { head, tail, .. } => format!("(:: {} {})", head.dump(), tail.dump()),
            Expr::Unary { op, operand, .. } => {
                let sym = match op {
                    UnaryOp::Neg => "-",
                    UnaryOp::Not => "not",
                };
                format!("({sym} {})", operand.dump())
            }
            Expr::Binary { op, lhs, rhs, .. } => {
                format!("({} {} {})", op.symbol(), lhs.dump(), rhs.dump())
            }
            Expr::Assign { target, value, .. } => {
                format!("(assign {} {})", target.dump(), value.dump())
            }
            Expr::Sequence { lhs, rhs, .. } => format!("(seq {} {})", lhs.dump(), rhs.dump()),
            Expr::If(i) => {
                let mut s = format!("(if {} {}", i.cond.dump(), i.then_branch.dump());
                for (c, b) in &i.elifs {
                    s.push_str(&format!(" (elif {} {})", c.dump(), b.dump()));
                }
                s.push_str(&format!(" (else {}))", i.else_branch.dump()));
                s
            }
            Expr::Match { scrutinee, arms, .. } => {
                let a: Vec<String> = arms
                    .iter()
                    .map(|arm| format!("(arm {} {})", arm.pat.dump(), arm.body.dump()))
                    .collect();
                format!("(match {} {})", scrutinee.dump(), a.join(" "))
            }
            Expr::Fun { params, body, .. } => {
                let p: Vec<String> = params.iter().map(|p| p.dump()).collect();
                format!("(fun {} {})", p.join(" "), body.dump())
            }
            Expr::LetIn { binding, body, .. } => {
                format!("(let-in {} {})", binding.dump(), body.dump())
            }
            Expr::Block { bindings, body, .. } => {
                let b: Vec<String> = bindings.iter().map(|b| b.dump()).collect();
                let mut s = String::from("(block");
                for x in &b {
                    s.push(' ');
                    s.push_str(x);
                }
                s.push(' ');
                s.push_str(&body.dump());
                s.push(')');
                s
            }
            Expr::Annotated { expr, ty, .. } => {
                format!("(ann {} : {})", expr.dump(), ty.dump())
            }
        }
    }
}

impl LetBinding {
    pub fn dump(&self) -> String {
        let mut s = String::from("(let ");
        if self.mutable {
            s.push_str("mutable ");
        }
        s.push_str(&self.name);
        for p in &self.params {
            s.push(' ');
            s.push_str(&p.dump());
        }
        if let Some(t) = &self.annotation {
            s.push_str(" : ");
            s.push_str(&t.dump());
        }
        s.push(' ');
        s.push_str(&self.rhs.dump());
        s.push(')');
        s
    }
}

impl Decl {
    pub fn dump(&self) -> String {
        match self {
            Decl::Let(b) => b.dump(),
            Decl::LetRec { members, .. } => {
                let m: Vec<String> = members.iter().map(|b| b.dump()).collect();
                format!("(let-rec {})", m.join(" "))
            }
            Decl::Type { decls, .. } => {
                let d: Vec<String> = decls.iter().map(|t| t.dump()).collect();
                format!("(type {})", d.join(" "))
            }
            Decl::Extern { name, ty, .. } => format!("(extern {name} {})", ty.dump()),
        }
    }
}

impl TypeDecl {
    pub fn dump(&self) -> String {
        let tv: Vec<String> = self.tyvars.iter().map(|(v, _)| format!("'{v}")).collect();
        let c: Vec<String> = self.ctors.iter().map(|k| k.dump()).collect();
        let mut s = format!("(decl {}", self.name);
        if !tv.is_empty() {
            s.push(' ');
            s.push_str(&tv.join(" "));
        }
        s.push(' ');
        s.push_str(&c.join(" | "));
        s.push(')');
        s
    }
}

impl CtorDef {
    pub fn dump(&self) -> String {
        if self.fields.is_empty() {
            format!("(ctor {})", self.name)
        } else {
            let f: Vec<String> = self.fields.iter().map(|t| t.dump()).collect();
            format!("(ctor {} of {})", self.name, f.join(" * "))
        }
    }
}

/// Dump the whole program, one declaration per line. (`Program` is a type
/// alias, so this is a free function.)
pub fn dump_program(program: &[Decl]) -> String {
    program.iter().map(|d| d.dump()).collect::<Vec<_>>().join("\n")
}

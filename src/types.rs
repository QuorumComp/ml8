//! ml8 type representation, name environment and the compiler-provided
//! prelude (M2 — IMPLEMENTATION-PLAN tasks 1–2, DESIGN-BRIEF §3.1/§4/§5).
//!
//! Representation decisions (pinned, per the brief):
//! - Primitives: the six integer widths, `char`, `bool`, `unit`, `string`,
//!   `bytes`, and the opaque `file` handle (no constructors, not
//!   equality-safe, not ordered).
//! - Nominal ADTs: user `type` declarations and the prelude ADTs
//!   (`list 'a`, `option 'a`, `result 'a 'e`, `sys_error`) share one
//!   nominal representation [`AdtDef`] — identity is the `Arc<AdtDef>`.
//! - Tuples and functions are structural.
//! - **Structural sharing (M2 review F2):** [`UType`] children live behind
//!   `Arc` (tuple/ADT argument slices, function nodes), so cloning a type is
//!   O(1) and resolved types are DAGs — deep chain types (a 10k-declaration
//!   `let t_k = (t_{k-1}, …)` program, tuple-doubling chains) cost O(size)
//!   total, not O(2^size). `Arc` (not `Rc`) keeps the typed AST `Send` so
//!   the typechecker can run on a large-stack worker thread (F1).
//! - Type variables are union-find slots owned by [`crate::unify::Typer`];
//!   [`UType::Var`] carries the slot id. An **integer-kind** variable
//!   (`VarKind::Int`) is the metavariable of literals and the integer
//!   operators — only concrete integer types satisfy it, and unresolved
//!   ones default to `i8` at each let-generalization boundary (brief §3.1).
//! - Schemes: [`Scheme`] = body type + quantified variable ids + constraints
//!   carried on the quantified variables (equality-safe / ordered — brief
//!   §3.1). Constraints are checked at instantiation in M2 where the
//!   concrete type becomes known; leftover polymorphic cases are handed to
//!   M3 (`infer::TypedProgram::residual_constraints`).
//!
//! The prelude (brief §4/§5) registers, in the initial scope:
//! - the four prelude ADTs with their constructors (`[]`, `::`, `None`,
//!   `Some`, `Ok`, `Error`, the `sys_error` constructors);
//! - the 32 flat conversions (all 30 ordered integer pairs
//!   `{src}_to_{dst}` plus `char_to_u8` / `u8_to_char`) — compiler builtin
//!   values resolved by name ([`RefKind::Builtin`]);
//! - the 12 compiler-provided namespaces (`List`, `Option`, `Result`,
//!   `String`, `Bytes`, `Char`, `Print`, `Debug`, `File`, `Dir`, `Sys`,
//!   lowercase `raw`) — qualified access only; a namespace name used as a
//!   value is an error, and their members are typed as polymorphic builtin
//!   schemes (bodies land in M5; signatures are exact per brief §5/§3.4).
//!
//! (`true`/`false` are keywords and `()` the unit value — they need no
//! registration; constructor and type names are globally unique, so the
//! prelude's are reserved against user redeclaration.)

use std::collections::HashMap;
use std::sync::Arc;

use crate::span::Span;
use crate::unify::Typer;

// ---------------------------------------------------------------------------
// Primitives
// ---------------------------------------------------------------------------

/// Primitive (built-in) types (brief §3.1).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Prim {
    I8,
    I16,
    I32,
    U8,
    U16,
    U32,
    Char,
    Bool,
    Unit,
    String,
    Bytes,
    /// Opaque file handle: no constructors, not equality-safe, not ordered.
    File,
}

impl Prim {
    pub fn name(&self) -> &'static str {
        match self {
            Prim::I8 => "i8",
            Prim::I16 => "i16",
            Prim::I32 => "i32",
            Prim::U8 => "u8",
            Prim::U16 => "u16",
            Prim::U32 => "u32",
            Prim::Char => "char",
            Prim::Bool => "bool",
            Prim::Unit => "unit",
            Prim::String => "string",
            Prim::Bytes => "bytes",
            Prim::File => "file",
        }
    }

    pub fn from_name(name: &str) -> Option<Prim> {
        Some(match name {
            "i8" => Prim::I8,
            "i16" => Prim::I16,
            "i32" => Prim::I32,
            "u8" => Prim::U8,
            "u16" => Prim::U16,
            "u32" => Prim::U32,
            "char" => Prim::Char,
            "bool" => Prim::Bool,
            "unit" => Prim::Unit,
            "string" => Prim::String,
            "bytes" => Prim::Bytes,
            "file" => Prim::File,
            _ => return None,
        })
    }

    /// The six integer widths.
    pub fn is_integer(&self) -> bool {
        matches!(self, Prim::I8 | Prim::I16 | Prim::I32 | Prim::U8 | Prim::U16 | Prim::U32)
    }

    /// Inclusive range of the integer type, as `i128` bounds.
    pub fn int_range(&self) -> Option<(i128, i128)> {
        match self {
            Prim::I8 => Some((-128, 127)),
            Prim::I16 => Some((-32_768, 32_767)),
            Prim::I32 => Some((i128::from(i32::MIN), i128::from(i32::MAX))),
            Prim::U8 => Some((0, 255)),
            Prim::U16 => Some((0, 65_535)),
            Prim::U32 => Some((0, i128::from(u32::MAX))),
            _ => None,
        }
    }
}

// ---------------------------------------------------------------------------
// Unified types (shared nodes — see the module doc on F2)
// ---------------------------------------------------------------------------

/// The two halves of a function type (shared behind `Arc<UType::Fun>`).
#[derive(Clone, Debug)]
pub struct FunNode {
    pub arg: UType,
    pub res: UType,
}

/// A unified type. Type variables are union-find slots in [`Typer`]; this
/// enum is the shape language only. Structural children are `Arc`-shared:
/// cloning is O(1) and traversal must treat the tree as a DAG (share-aware
/// helpers live in [`crate::unify::Typer`]).
#[derive(Clone, Debug)]
pub enum UType {
    /// Unification variable (slot id into [`Typer`]).
    Var(u32),
    /// A primitive type.
    Prim(Prim),
    /// Nominal ADT application: `list 'a`, `option 'a`, `result 'a 'e`,
    /// a user `type`, or a prelude ADT. Identity is the [`AdtDef`].
    Adt(Arc<AdtDef>, Arc<[UType]>),
    /// Structural tuple.
    Tuple(Arc<[UType]>),
    /// Function type `a -> b`.
    Fun(Arc<FunNode>),
}

impl UType {
    pub fn var(id: u32) -> UType {
        UType::Var(id)
    }

    pub fn adt(def: Arc<AdtDef>, args: Vec<UType>) -> UType {
        UType::Adt(def, Arc::from(args))
    }

    pub fn tuple(items: Vec<UType>) -> UType {
        UType::Tuple(Arc::from(items))
    }

    pub fn fun(arg: UType, res: UType) -> UType {
        UType::Fun(Arc::new(FunNode { arg, res }))
    }

    /// Node identity for share-aware traversal caches (structural nodes
    /// only). The node is kept alive by its parents and (for closed nodes)
    /// by the Typer's arena, so these addresses are stable while any live
    /// type references the node.
    pub fn node_ptr(ty: &UType) -> Option<usize> {
        match ty {
            UType::Adt(_, args) => Some(Arc::as_ptr(args) as *const u8 as usize),
            UType::Tuple(items) => Some(Arc::as_ptr(items) as *const u8 as usize),
            UType::Fun(f) => Some(Arc::as_ptr(f) as *const u8 as usize),
            UType::Var(_) | UType::Prim(_) => None,
        }
    }
}

/// What a type variable is allowed to become (brief §3.1).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum VarKind {
    /// An ordinary inference variable.
    Ordinary,
    /// An **integer-kind** metavariable: created by integer literals and the
    /// operators `+ - * / mod land lor lxor lsl lsr asr`; only concrete
    /// integer types satisfy it; unresolved ones default to `i8` at each
    /// let-generalization boundary / top-level finalisation. Arithmetic is
    /// not width-polymorphic in v1 — annotate parameters for other widths.
    Int,
}

// ---------------------------------------------------------------------------
// Nominal ADT definitions
// ---------------------------------------------------------------------------

/// A constructor alternative, resolved against its type declaration. Field
/// types are *schematic* ([`SchField`]): leaves are tyvar slots of the
/// declaring declaration, instantiated per use site.
#[derive(Clone, Debug)]
pub struct CtorInfo {
    /// Constructor surface name: `Some`, `[]`, `::`, `Protocol`, …
    pub name: String,
    /// The declaring ADT.
    pub adt: Arc<AdtDef>,
    /// Field types, schematically. `Vec` length = declared field count.
    pub fields: Vec<SchField>,
    pub span: Span,
}

impl CtorInfo {
    /// Number of declared fields.
    pub fn arity(&self) -> usize {
        self.fields.len()
    }

    /// Whether the constructor takes fields (a bare use as a value is an
    /// error in v1 — brief §3.1).
    pub fn is_nullary(&self) -> bool {
        self.fields.is_empty()
    }
}

/// A schematic constructor-field / type-declaration body: a finite tree
/// whose leaves are tyvar slots, primitives or other ADTs (resolved by name
/// at declaration-registration time — no forward references).
#[derive(Clone, Debug)]
pub enum SchField {
    /// `'tyvar[i]` of the declaring declaration.
    Slot(u32),
    Prim(Prim),
    /// ADT application (leaves resolved against the environment at decl time).
    Adt(Arc<AdtDef>, Vec<SchField>),
    Tuple(Vec<SchField>),
    Fun(Box<SchField>, Box<SchField>),
}

/// One named type constructor in scope: `box`, `list`, `result`, …
#[derive(Clone, Debug)]
pub struct TypeCtor {
    pub def: Arc<AdtDef>,
    pub name: String,
    /// Number of type arguments the declaration takes.
    pub arity: usize,
    pub span: Span,
}

/// A nominal type definition (user `type …` or a prelude ADT).
#[derive(Debug)]
pub struct AdtDef {
    pub name: String,
    /// Declaration tyvar names (`'a`, `'e`, …), indexed by [`SchField::Slot`].
    pub tyvar_names: Vec<String>,
    /// Constructors in declaration order. `Mutex`: the ctor list is filled
    /// after the `Arc<AdtDef>` exists (each `CtorInfo` points back at it),
    /// and readers snapshot the vec before recursing (recursive ADTs
    /// re-enter). A `Mutex` (not `RefCell`) so `AdtDef` is `Sync` and
    /// `Arc<AdtDef>` is `Send` — the typed AST crosses the typechecker
    /// worker-thread boundary (F1).
    pub ctors: std::sync::Mutex<Vec<Arc<CtorInfo>>>,
    /// Compiler-provided (list/option/result/sys_error): reserved names.
    pub builtin: bool,
}

impl AdtDef {
    pub fn ctor_by_name(&self, name: &str) -> Option<Arc<CtorInfo>> {
        self.ctors.lock().unwrap().iter().find(|c| c.name == name).cloned()
    }

    /// The constructor list (a snapshot clone — safe under recursion).
    pub fn ctor_list(&self) -> Vec<Arc<CtorInfo>> {
        self.ctors.lock().unwrap().clone()
    }
}

// ---------------------------------------------------------------------------
// Schemes and constraints
// ---------------------------------------------------------------------------

/// A constraint carried on a type variable (brief §3.1): recorded when a
/// structural equality / ordering comparison touches an unresolved variable;
/// checked as soon as the variable becomes concrete, otherwise carried on the
/// scheme and — leftover — on [`crate::infer::TypedProgram::residual_constraints`]
/// for M3 to check at instantiation/monomorphization.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ConstraintKind {
    /// The type must contain no function value and no `file`.
    EqSafe,
    /// The type must be an integer, `char` or `string`.
    Ordered,
}

impl ConstraintKind {
    pub fn name(&self) -> &'static str {
        match self {
            ConstraintKind::EqSafe => "equality-safe",
            ConstraintKind::Ordered => "ordered",
        }
    }
}

/// A type scheme: a body type, the quantified (generalized) variable ids,
/// and the constraints carried on those variables.
#[derive(Clone, Debug)]
pub struct Scheme {
    pub ty: UType,
    /// Quantified variable ids (all unbound in `ty` after defaulting).
    pub quantified: Vec<u32>,
    /// `(variable id, constraint)` pairs on quantified variables — the M2→M3
    /// interface: M3 must check these at instantiation/monomorphization
    /// (leftover polymorphic cases that M2 could not resolve concretely).
    pub constraints: Vec<(u32, ConstraintKind)>,
}

impl Scheme {
    pub fn mono(ty: UType) -> Scheme {
        Scheme { ty, quantified: vec![], constraints: vec![] }
    }
}

/// How a name reference resolves (the typed-AST reference resolution for
/// M3/M4 — every reference in [`crate::infer`] is classified).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RefKind {
    /// A block-local `let` binding (slot id assigned during inference).
    Local,
    /// An immutable top-level user binding (`let` / `let rec` member).
    TopValue,
    /// A top-level `let mutable` global cell.
    MutableGlobal,
    /// An `extern` declaration (monomorphic, scalar-only).
    Extern,
    /// An ADT constructor (global, unique).
    Ctor,
    /// A member of a compiler-provided namespace (`List.map`, `raw.peek8`).
    NamespaceMember,
    /// A compiler-provided builtin value (a flat prelude conversion):
    /// resolved by name, never by a top-level id.
    Builtin,
}

/// A value binding in the environment.
#[derive(Clone)]
pub struct ValueInfo {
    pub scheme: Scheme,
    pub kind: RefKind,
    pub span: Span,
    /// Binding identity used by the typed AST: for `Local` a local slot id;
    /// for top-level kinds the program-wide `top_values` id; 0 for prelude
    /// entries that are never referenced by id.
    pub slot: u32,
}

impl ValueInfo {
    pub fn mono(ty: UType, kind: RefKind, span: Span) -> ValueInfo {
        ValueInfo { scheme: Scheme::mono(ty), kind, span, slot: 0 }
    }
}

// ---------------------------------------------------------------------------
// Environment
// ---------------------------------------------------------------------------

/// A lexical environment (M2 review F2: splitting globals from locals keeps
/// per-scope cloning O(scope size), not O(program)).
///
/// - `globals`: the top-level table (+ prelude) behind an `Arc` — cloning a
///   scope is a refcount bump; declaration-time registration uses
///   [`Env::insert_global`] (`Arc::make_mut` copies only when a scope clone
///   is still alive, and the declaration paths drop their scopes first).
/// - `locals`: the binders of the current lexical scope chain (small:
///   shadowing by overwrite; child scopes clone it).
/// - `module_names` / `intrinsics` (M5): the stdlib-loading layers. While
///   a stdlib file loads, its own top-level names resolve bare through
///   `module_names` (file-local: replaced per file, cleared before user
///   code); the reserved `__ml8_*` primitives resolve through
///   `intrinsics` (visible to every stdlib file, cleared before user code
///   — user references are name-resolution errors). Lookup order: locals →
///   module_names → intrinsics → globals.
/// - `types` / `ctors` / `namespaces` / `reserved_values`: program-global
///   tables behind `Arc` (never lexically scoped).
#[derive(Clone, Default)]
pub struct Env {
    globals: Arc<HashMap<String, ValueInfo>>,
    locals: HashMap<String, ValueInfo>,
    module_names: Arc<HashMap<String, ValueInfo>>,
    intrinsics: Arc<HashMap<String, ValueInfo>>,
    types: Arc<HashMap<String, Arc<TypeCtor>>>,
    ctors: Arc<HashMap<String, Arc<CtorInfo>>>,
    namespaces: Arc<HashMap<String, HashMap<String, ValueInfo>>>,
    reserved_values: Arc<Vec<String>>,
}

impl Env {
    pub fn new() -> Env {
        Env::default()
    }

    /// Look up a value: local binders first (shadowing), then the stdlib
    /// loading layers (M5: the current file's bare names, then the
    /// `__ml8_*` primitives), then the top-level table (+ prelude).
    pub fn lookup_value(&self, name: &str) -> Option<&ValueInfo> {
        self.locals
            .get(name)
            .or_else(|| self.module_names.get(name))
            .or_else(|| self.intrinsics.get(name))
            .or_else(|| self.globals.get(name))
    }

    /// Does the TOP-LEVEL table hold this name? (Duplicate / reservation
    /// checks: locals shadow freely, top-level names may not be redefined.)
    pub fn has_global(&self, name: &str) -> bool {
        self.globals.contains_key(name)
    }

    /// Register a top-level value (declaration phase; `Arc::make_mut`).
    pub fn insert_global(&mut self, name: String, vi: ValueInfo) {
        Arc::make_mut(&mut self.globals).insert(name, vi);
    }

    /// Bind a local (block/parameter/pattern binder).
    pub fn insert_local(&mut self, name: String, vi: ValueInfo) {
        self.locals.insert(name, vi);
    }

    /// Is `name` reserved against top-level redefinition (prelude values,
    /// the lowercase `raw` namespace)?
    pub fn is_reserved(&self, name: &str) -> bool {
        self.reserved_values.iter().any(|r| r == name)
    }

    pub fn get_type_ctor(&self, name: &str) -> Option<Arc<TypeCtor>> {
        self.types.get(name).cloned()
    }

    pub fn has_type_ctor(&self, name: &str) -> bool {
        self.types.contains_key(name)
    }

    pub fn insert_type_ctor(&mut self, name: String, tc: Arc<TypeCtor>) {
        Arc::make_mut(&mut self.types).insert(name, tc);
    }

    pub fn get_ctor(&self, name: &str) -> Option<Arc<CtorInfo>> {
        self.ctors.get(name).cloned()
    }

    pub fn has_ctor(&self, name: &str) -> bool {
        self.ctors.contains_key(name)
    }

    pub fn insert_ctor(&mut self, name: String, ci: Arc<CtorInfo>) {
        Arc::make_mut(&mut self.ctors).insert(name, ci);
    }

    /// Members of a compiler-provided namespace.
    pub fn ns_members(&self, ns: &str) -> Option<&HashMap<String, ValueInfo>> {
        self.namespaces.get(ns)
    }

    /// M5: register one member of a namespace table (the stdlib driver
    /// registers the compiled definitions' members as they load).
    pub fn insert_ns_member(&mut self, ns: &str, member: String, vi: ValueInfo) {
        Arc::make_mut(&mut self.namespaces)
            .entry(ns.to_string())
            .or_default()
            .insert(member, vi);
    }

    /// M5: the whole namespace table view (the combined-path verification
    /// snapshots it once after the stdlib load).
    pub fn namespaces_view(&self) -> &HashMap<String, HashMap<String, ValueInfo>> {
        &self.namespaces
    }

    /// The full constructor table (for the exhaustiveness normalizer).
    pub fn ctor_table(&self) -> &HashMap<String, Arc<CtorInfo>> {
        &self.ctors
    }

    /// Is `name` one of the compiler-provided namespace names?
    pub fn is_namespace_name(&self, name: &str) -> bool {
        self.namespaces.contains_key(name)
    }

    /// Insert a whole namespace table (prelude construction only).
    pub fn insert_namespace(&mut self, ns: String, members: HashMap<String, ValueInfo>) {
        Arc::make_mut(&mut self.namespaces).insert(ns, members);
    }

    /// Bind one bare name of the stdlib file currently loading (M5 — the
    /// file-local layer; the driver replaces/clears it per file).
    pub fn insert_module_name(&mut self, name: String, vi: ValueInfo) {
        Arc::make_mut(&mut self.module_names).insert(name, vi);
    }

    /// Replace the whole stdlib-file layer (empty map = no file loading).
    pub fn set_module_names(&mut self, names: HashMap<String, ValueInfo>) {
        self.module_names = Arc::new(names);
    }

    /// Replace the whole intrinsics layer (the `__ml8_*` primitives while
    /// the stdlib loads; empty before/after — user code never resolves
    /// them).
    pub fn set_intrinsics(&mut self, names: HashMap<String, ValueInfo>) {
        self.intrinsics = Arc::new(names);
    }

    /// Reserve a value name against top-level redefinition.
    pub fn reserve(&mut self, name: &str) {
        Arc::make_mut(&mut self.reserved_values).push(name.to_string());
    }

    /// Replace the whole value table (prelude construction only).
    pub fn set_globals(&mut self, globals: HashMap<String, ValueInfo>) {
        self.globals = Arc::new(globals);
    }

    /// Replace the type-constructor table (prelude construction only).
    pub fn set_types(&mut self, types: HashMap<String, Arc<TypeCtor>>) {
        self.types = Arc::new(types);
    }

    /// Replace the constructor table (prelude construction only).
    pub fn set_ctors(&mut self, ctors: HashMap<String, Arc<CtorInfo>>) {
        self.ctors = Arc::new(ctors);
    }
}

/// The 12 compiler-provided namespaces (brief §4/§5).
pub const NAMESPACES: [&str; 12] = [
    "List",
    "Option",
    "Result",
    "String",
    "Bytes",
    "Char",
    "Print",
    "Debug",
    "File",
    "Dir",
    "Sys",
    "raw",
];

// ---------------------------------------------------------------------------
// Prelude construction
// ---------------------------------------------------------------------------

/// The six integer type names, in conversion-table order.
const INT_NAMES: [&str; 6] = ["i8", "i16", "i32", "u8", "u16", "u32"];

/// Build the compiler-provided prelude: ADTs + constructors, flat
/// conversions and the namespace signature tables — the STANDALONE path:
/// every namespace table is installed as builtin targets (the M3/M4
/// `ml8_ns_*` interface). The M5 combined path uses
/// [`build_prelude_combined`]. Type variables inside scheme bodies are
/// allocated here (and never unified — prelude schemes are only ever
/// *instantiated*, never used directly).
pub fn build_prelude(typer: &mut Typer) -> Env {
    let (mut env, sigs) = build_prelude_base(typer);
    for (ns, members) in sigs {
        env.insert_namespace(ns, members);
    }
    env
}

/// M5 combined path (stdlib compiled by the same pipeline): the prelude as
/// above, but ONLY the `raw` namespace is installed for resolution — the
/// other eleven are supplied by the compiled stdlib definitions (their
/// members register as real top-level bindings). Returns the full expected
/// signature tables for [`crate::stdlib::verify_signatures`].
pub fn build_prelude_combined(typer: &mut Typer) -> (Env, HashMap<String, HashMap<String, ValueInfo>>) {
    let (mut env, sigs) = build_prelude_base(typer);
    if let Some(raw) = sigs.get("raw") {
        env.insert_namespace("raw".to_string(), raw.clone());
    }
    (env, sigs)
}

/// The prelude without any namespace installation: ADTs + constructors,
/// flat conversions, reserved names, plus the expected §5 signature tables
/// (not installed — the callers decide: [`build_prelude`] installs all,
/// [`build_prelude_combined`] installs `raw` only).
fn build_prelude_base(typer: &mut Typer) -> (Env, HashMap<String, HashMap<String, ValueInfo>>) {
    let mut env = Env::new();
    let mut globals: HashMap<String, ValueInfo> = HashMap::new();
    let mut types: HashMap<String, Arc<TypeCtor>> = HashMap::new();
    let mut ctors: HashMap<String, Arc<CtorInfo>> = HashMap::new();
    let mut reserved: Vec<String> = vec!["raw".to_string()];

    // -- prelude ADTs (brief §5) --------------------------------------------
    // `list 'a = [] | :: of 'a * 'a list` — the `::` tail field references
    // the list ADT itself; the field builder closure receives the
    // `Arc<AdtDef>` so self-reference is direct (recursion lives in the
    // Arc identity).
    make_builtin_adt(
        &mut types,
        &mut ctors,
        "list",
        vec!["a".to_string()],
        vec![
            ("[]".to_string(), Box::new(|_def| vec![])),
            (
                "::".to_string(),
                Box::new(|def| {
                    vec![SchField::Slot(0), SchField::Adt(def.clone(), vec![SchField::Slot(0)])]
                }),
            ),
        ],
    );
    make_builtin_adt(
        &mut types,
        &mut ctors,
        "option",
        vec!["a".to_string()],
        vec![
            ("None".to_string(), Box::new(|_def| vec![])),
            ("Some".to_string(), Box::new(|_def| vec![SchField::Slot(0)])),
        ],
    );
    make_builtin_adt(
        &mut types,
        &mut ctors,
        "result",
        vec!["a".to_string(), "e".to_string()],
        vec![
            ("Ok".to_string(), Box::new(|_def| vec![SchField::Slot(0)])),
            ("Error".to_string(), Box::new(|_def| vec![SchField::Slot(1)])),
        ],
    );
    make_builtin_adt(
        &mut types,
        &mut ctors,
        "sys_error",
        vec![],
        vec![
            ("Protocol".to_string(), Box::new(|_def| vec![])),
            ("Timeout".to_string(), Box::new(|_def| vec![])),
            ("NotAvailable".to_string(), Box::new(|_def| vec![])),
            ("Format".to_string(), Box::new(|_def| vec![])),
            ("TooLarge".to_string(), Box::new(|_def| vec![])),
            ("Other".to_string(), Box::new(|_def| vec![SchField::Prim(Prim::U8)])),
        ],
    );

    // -- flat conversions (brief §3.1): 30 ordered integer pairs + chars ----
    for s in INT_NAMES {
        for d in INT_NAMES {
            if s == d {
                continue;
            }
            let src = Prim::from_name(s).unwrap();
            let dst = Prim::from_name(d).unwrap();
            let name = format!("{s}_to_{d}");
            let ty = UType::fun(UType::Prim(src), UType::Prim(dst));
            globals.insert(name.clone(), ValueInfo::mono(ty, RefKind::Builtin, Span::default()));
            reserved.push(name);
        }
    }
    for (name, src, dst) in [
        ("char_to_u8", Prim::Char, Prim::U8),
        ("u8_to_char", Prim::U8, Prim::Char),
    ] {
        let ty = UType::fun(UType::Prim(src), UType::Prim(dst));
        globals.insert(name.to_string(), ValueInfo::mono(ty, RefKind::Builtin, Span::default()));
        reserved.push(name.to_string());
    }

    env.set_globals(globals);
    env.set_types(types);
    env.set_ctors(ctors);
    env.reserve_names(&reserved);

    // -- the expected §5 signature tables (not installed here) -------------
    let sigs = namespace_signatures(typer, &env);
    (env, sigs)
}

impl Env {
    fn reserve_names(&mut self, names: &[String]) {
        Arc::make_mut(&mut self.reserved_values).extend(names.iter().cloned());
    }
}

/// Build one builtin ADT and register its type constructor + constructors.
/// Each constructor's field tree is built by a closure receiving the
/// `Arc<AdtDef>` (so a constructor can reference its own ADT — `::`).
fn make_builtin_adt(
    types: &mut HashMap<String, Arc<TypeCtor>>,
    ctors: &mut HashMap<String, Arc<CtorInfo>>,
    name: &str,
    tyvars: Vec<String>,
    ctor_defs: Vec<(String, Box<dyn FnOnce(&Arc<AdtDef>) -> Vec<SchField>>)>,
) -> Arc<AdtDef> {
    let def = Arc::new(AdtDef {
        name: name.to_string(),
        tyvar_names: tyvars,
        ctors: std::sync::Mutex::new(vec![]),
        builtin: true,
    });
    for (cname, build) in ctor_defs {
        let fields = build(&def);
        let info = Arc::new(CtorInfo {
            name: cname.clone(),
            adt: def.clone(),
            fields,
            span: Span::default(),
        });
        ctors.insert(cname, info.clone());
        def.ctors.lock().unwrap().push(info);
    }
    types.insert(
        name.to_string(),
        Arc::new(TypeCtor {
            def: def.clone(),
            name: name.to_string(),
            arity: def.tyvar_names.len(),
            span: Span::default(),
        }),
    );
    def
}

// ---------------------------------------------------------------------------
// Namespace signature tables (brief §5 / §3.4 — exact member signatures)
// ---------------------------------------------------------------------------

/// A fresh ordinary variable (unnamed; diagnostics show `'_`).
fn tv(typer: &mut Typer) -> u32 {
    typer.new_var(VarKind::Ordinary)
}

/// Collect every variable id occurring in `ty` (prelude scheme bodies are
/// allocated fresh and never unified, so every variable of a prelude scheme
/// is quantified).
fn collect_vars(ty: &UType, out: &mut Vec<u32>) {
    match ty {
        UType::Var(id) => {
            if !out.contains(id) {
                out.push(*id);
            }
        }
        UType::Prim(_) => {}
        UType::Adt(_, args) | UType::Tuple(args) => {
            for a in args.iter() {
                collect_vars(a, out);
            }
        }
        UType::Fun(f) => {
            collect_vars(&f.arg, out);
            collect_vars(&f.res, out);
        }
    }
}

/// Register one namespace member with its (poly)scheme body.
fn member(ns: &mut HashMap<String, ValueInfo>, name: &str, ty: UType) {
    let mut quantified = Vec::new();
    collect_vars(&ty, &mut quantified);
    ns.insert(
        name.to_string(),
        ValueInfo {
            scheme: Scheme { ty, quantified, constraints: vec![] },
            kind: RefKind::NamespaceMember,
            span: Span::default(),
            slot: 0,
        },
    );
}

/// The expected namespace signature tables (brief §5/§3.4 — transcribed
/// exactly; arrows are right-associative throughout: `a -> b -> c` =
/// `a -> (b -> c)`). Two consumers: [`build_prelude`] installs them as the
/// standalone builtin-resolution path, and the M5 combined path verifies
/// the compiled stdlib against them ([`crate::stdlib::verify_signatures`]).
/// The ADT identities come from `env`'s prelude type table, so expected
/// and loaded schemes share the same `Arc<AdtDef>`s.
pub fn namespace_signatures(typer: &mut Typer, env: &Env) -> HashMap<String, HashMap<String, ValueInfo>> {
    let mut tables: HashMap<String, HashMap<String, ValueInfo>> = HashMap::new();
    let list = env.get_type_ctor("list").unwrap().def.clone();
    let option = env.get_type_ctor("option").unwrap().def.clone();
    let result = env.get_type_ctor("result").unwrap().def.clone();
    let sys_error = env.get_type_ctor("sys_error").unwrap().def.clone();
    // Fresh primitive UType per use (UType is not Copy; sharing is
    // irrelevant for leaves and avoids move errors).
    macro_rules! pt {
        ($p:expr) => {
            UType::Prim($p)
        };
    }
    let lst = |def: &Arc<AdtDef>, a: UType| UType::adt(def.clone(), vec![a]);

    // -- List -----------------------------------------------------------------
    {
        let mut ns: HashMap<String, ValueInfo> = HashMap::new();
        let a = tv(typer);
        let b = tv(typer);
        member(
            &mut ns,
            "map",
            UType::fun(
                UType::fun(UType::Var(a), UType::Var(b)),
                UType::fun(lst(&list, UType::Var(a)), lst(&list, UType::Var(b))),
            ),
        );
        let a = tv(typer);
        member(&mut ns, "filter", UType::fun(UType::fun(UType::Var(a), pt!(Prim::Bool)), UType::fun(lst(&list, UType::Var(a)), lst(&list, UType::Var(a)))));
        let b = tv(typer);
        let a = tv(typer);
        member(
            &mut ns,
            "fold_left",
            // ('b -> 'a -> 'b) -> 'b -> list 'a -> 'b   (right-associative!)
            UType::fun(
                UType::fun(UType::Var(b), UType::fun(UType::Var(a), UType::Var(b))),
                UType::fun(UType::Var(b), UType::fun(lst(&list, UType::Var(a)), UType::Var(b))),
            ),
        );
        let a = tv(typer);
        let b = tv(typer);
        member(
            &mut ns,
            "fold_right",
            UType::fun(
                UType::fun(UType::Var(a), UType::fun(UType::Var(b), UType::Var(b))),
                UType::fun(lst(&list, UType::Var(a)), UType::fun(UType::Var(b), UType::Var(b))),
            ),
        );
        let a = tv(typer);
        member(&mut ns, "length", UType::fun(lst(&list, UType::Var(a)), pt!(Prim::U16)));
        let a = tv(typer);
        member(&mut ns, "append", UType::fun(lst(&list, UType::Var(a)), UType::fun(lst(&list, UType::Var(a)), lst(&list, UType::Var(a)))));
        let a = tv(typer);
        member(&mut ns, "rev", UType::fun(lst(&list, UType::Var(a)), lst(&list, UType::Var(a))));
        let a = tv(typer);
        member(&mut ns, "nth", UType::fun(lst(&list, UType::Var(a)), UType::fun(pt!(Prim::U16), lst(&option, UType::Var(a)))));
        let a = tv(typer);
        member(&mut ns, "find", UType::fun(UType::fun(UType::Var(a), pt!(Prim::Bool)), UType::fun(lst(&list, UType::Var(a)), lst(&option, UType::Var(a)))));
        let a = tv(typer);
        member(&mut ns, "exists", UType::fun(UType::fun(UType::Var(a), pt!(Prim::Bool)), UType::fun(lst(&list, UType::Var(a)), pt!(Prim::Bool))));
        let a = tv(typer);
        member(&mut ns, "for_all", UType::fun(UType::fun(UType::Var(a), pt!(Prim::Bool)), UType::fun(lst(&list, UType::Var(a)), pt!(Prim::Bool))));
        tables.insert("List".to_string(), ns);
    }

    // -- Option ---------------------------------------------------------------
    {
        let mut ns: HashMap<String, ValueInfo> = HashMap::new();
        let a = tv(typer);
        let b = tv(typer);
        member(&mut ns, "map", UType::fun(UType::fun(UType::Var(a), UType::Var(b)), UType::fun(lst(&option, UType::Var(a)), lst(&option, UType::Var(b)))));
        let a = tv(typer);
        let b = tv(typer);
        member(&mut ns, "bind", UType::fun(UType::fun(UType::Var(a), lst(&option, UType::Var(b))), UType::fun(lst(&option, UType::Var(a)), lst(&option, UType::Var(b)))));
        let a = tv(typer);
        member(&mut ns, "is_some", UType::fun(lst(&option, UType::Var(a)), pt!(Prim::Bool)));
        let a = tv(typer);
        member(&mut ns, "is_none", UType::fun(lst(&option, UType::Var(a)), pt!(Prim::Bool)));
        let a = tv(typer);
        member(&mut ns, "default", UType::fun(UType::Var(a), UType::fun(lst(&option, UType::Var(a)), UType::Var(a))));
        tables.insert("Option".to_string(), ns);
    }

    // -- Result ---------------------------------------------------------------
    {
        let mut ns: HashMap<String, ValueInfo> = HashMap::new();
        let a = tv(typer);
        let b = tv(typer);
        let e = tv(typer);
        member(
            &mut ns,
            "map",
            UType::fun(
                UType::fun(UType::Var(a), UType::Var(b)),
                UType::fun(
                    UType::adt(result.clone(), vec![UType::Var(a), UType::Var(e)]),
                    UType::adt(result.clone(), vec![UType::Var(b), UType::Var(e)]),
                ),
            ),
        );
        let a = tv(typer);
        let e = tv(typer);
        let f = tv(typer);
        member(
            &mut ns,
            "map_error",
            UType::fun(
                UType::fun(UType::Var(e), UType::Var(f)),
                UType::fun(
                    UType::adt(result.clone(), vec![UType::Var(a), UType::Var(e)]),
                    UType::adt(result.clone(), vec![UType::Var(a), UType::Var(f)]),
                ),
            ),
        );
        let a = tv(typer);
        let b = tv(typer);
        let e = tv(typer);
        member(
            &mut ns,
            "bind",
            UType::fun(
                UType::fun(UType::Var(a), UType::adt(result.clone(), vec![UType::Var(b), UType::Var(e)])),
                UType::fun(
                    UType::adt(result.clone(), vec![UType::Var(a), UType::Var(e)]),
                    UType::adt(result.clone(), vec![UType::Var(b), UType::Var(e)]),
                ),
            ),
        );
        let a = tv(typer);
        let e = tv(typer);
        member(&mut ns, "is_ok", UType::fun(UType::adt(result.clone(), vec![UType::Var(a), UType::Var(e)]), pt!(Prim::Bool)));
        let a = tv(typer);
        let e = tv(typer);
        member(&mut ns, "is_error", UType::fun(UType::adt(result.clone(), vec![UType::Var(a), UType::Var(e)]), pt!(Prim::Bool)));
        tables.insert("Result".to_string(), ns);
    }

    // -- String ----------------------------------------------------------------
    {
        let mut ns: HashMap<String, ValueInfo> = HashMap::new();
        member(&mut ns, "length", UType::fun(pt!(Prim::String), pt!(Prim::U16)));
        member(&mut ns, "get", UType::fun(pt!(Prim::String), UType::fun(pt!(Prim::U16), lst(&option, pt!(Prim::Char)))));
        member(&mut ns, "concat", UType::fun(pt!(Prim::String), UType::fun(pt!(Prim::String), pt!(Prim::String))));
        member(&mut ns, "compare", UType::fun(pt!(Prim::String), UType::fun(pt!(Prim::String), pt!(Prim::I8))));
        member(&mut ns, "equal", UType::fun(pt!(Prim::String), UType::fun(pt!(Prim::String), pt!(Prim::Bool))));
        member(&mut ns, "to_bytes", UType::fun(pt!(Prim::String), pt!(Prim::Bytes)));
        member(&mut ns, "of_bytes", UType::fun(pt!(Prim::Bytes), pt!(Prim::String)));
        tables.insert("String".to_string(), ns);
    }

    // -- Bytes ------------------------------------------------------------------
    {
        let mut ns: HashMap<String, ValueInfo> = HashMap::new();
        member(&mut ns, "create", UType::fun(pt!(Prim::U16), pt!(Prim::Bytes)));
        member(&mut ns, "length", UType::fun(pt!(Prim::Bytes), pt!(Prim::U16)));
        member(&mut ns, "get", UType::fun(pt!(Prim::Bytes), UType::fun(pt!(Prim::U16), lst(&option, pt!(Prim::U8)))));
        member(&mut ns, "set", UType::fun(pt!(Prim::Bytes), UType::fun(pt!(Prim::U16), UType::fun(pt!(Prim::U8), pt!(Prim::Bool)))));
        member(&mut ns, "copy", UType::fun(pt!(Prim::Bytes), pt!(Prim::Bytes)));
        member(&mut ns, "fill", UType::fun(pt!(Prim::Bytes), UType::fun(pt!(Prim::U8), pt!(Prim::Unit))));
        tables.insert("Bytes".to_string(), ns);
    }

    // -- Char -------------------------------------------------------------------
    {
        let mut ns: HashMap<String, ValueInfo> = HashMap::new();
        member(&mut ns, "to_u8", UType::fun(pt!(Prim::Char), pt!(Prim::U8)));
        member(&mut ns, "of_u8", UType::fun(pt!(Prim::U8), pt!(Prim::Char)));
        for name in ["is_digit", "is_alpha", "is_alnum", "is_space", "is_upper", "is_lower"] {
            member(&mut ns, name, UType::fun(pt!(Prim::Char), pt!(Prim::Bool)));
        }
        tables.insert("Char".to_string(), ns);
    }

    // -- Print --------------------------------------------------------------------
    {
        let mut ns: HashMap<String, ValueInfo> = HashMap::new();
        member(&mut ns, "char", UType::fun(pt!(Prim::Char), pt!(Prim::Unit)));
        member(&mut ns, "string", UType::fun(pt!(Prim::String), pt!(Prim::Unit)));
        for (name, p) in [
            ("i8", pt!(Prim::I8)),
            ("i16", UType::Prim(Prim::I16)),
            ("i32", UType::Prim(Prim::I32)),
            ("u8", pt!(Prim::U8)),
            ("u16", pt!(Prim::U16)),
            ("u32", pt!(Prim::U32)),
        ] {
            member(&mut ns, name, UType::fun(p, pt!(Prim::Unit)));
        }
        member(&mut ns, "newline", UType::fun(pt!(Prim::Unit), pt!(Prim::Unit)));
        tables.insert("Print".to_string(), ns);
    }

    // -- Debug --------------------------------------------------------------------
    {
        let mut ns: HashMap<String, ValueInfo> = HashMap::new();
        member(&mut ns, "char", UType::fun(pt!(Prim::Char), pt!(Prim::Unit)));
        member(&mut ns, "string", UType::fun(pt!(Prim::String), pt!(Prim::Unit)));
        tables.insert("Debug".to_string(), ns);
    }

    // -- File ----------------------------------------------------------------------
    {
        let mut ns: HashMap<String, ValueInfo> = HashMap::new();
        member(&mut ns, "open", UType::fun(pt!(Prim::String), UType::adt(result.clone(), vec![pt!(Prim::File), UType::adt(sys_error.clone(), vec![])])));
        member(&mut ns, "close", UType::fun(pt!(Prim::File), pt!(Prim::Unit)));
        member(&mut ns, "read", UType::fun(pt!(Prim::File), UType::fun(pt!(Prim::U16), UType::adt(result.clone(), vec![pt!(Prim::Bytes), UType::adt(sys_error.clone(), vec![])]))));
        member(&mut ns, "read_all", UType::fun(pt!(Prim::String), UType::adt(result.clone(), vec![pt!(Prim::Bytes), UType::adt(sys_error.clone(), vec![])])));
        tables.insert("File".to_string(), ns);
    }

    // -- Dir -------------------------------------------------------------------------
    {
        let mut ns: HashMap<String, ValueInfo> = HashMap::new();
        // list : string -> result (list (string * u32 * bool)) sys_error
        let entries = UType::adt(list.clone(), vec![UType::tuple(vec![pt!(Prim::String), pt!(Prim::U32), pt!(Prim::Bool)])]);
        member(
            &mut ns,
            "list",
            UType::fun(pt!(Prim::String), UType::adt(result, vec![entries, UType::adt(sys_error, vec![])])),
        );
        tables.insert("Dir".to_string(), ns);
    }

    // -- Sys ----------------------------------------------------------------------------
    {
        let mut ns: HashMap<String, ValueInfo> = HashMap::new();
        member(&mut ns, "command_line", UType::fun(pt!(Prim::Unit), UType::adt(list.clone(), vec![pt!(Prim::String)])));
        member(&mut ns, "args", UType::fun(pt!(Prim::Unit), UType::adt(list, vec![pt!(Prim::String)])));
        member(&mut ns, "read_char", UType::fun(pt!(Prim::Unit), UType::adt(option, vec![pt!(Prim::Char)])));
        member(&mut ns, "print_error", UType::fun(pt!(Prim::U8), pt!(Prim::Unit)));
        member(&mut ns, "kernel_version", UType::fun(pt!(Prim::Unit), UType::tuple(vec![pt!(Prim::U8), pt!(Prim::U8), pt!(Prim::U8)])));
        member(&mut ns, "exit", UType::fun(pt!(Prim::Unit), pt!(Prim::Unit)));
        tables.insert("Sys".to_string(), ns);
    }

    // -- raw (lowercase; brief §3.4) ----------------------------------------------------
    {
        let mut ns: HashMap<String, ValueInfo> = HashMap::new();
        member(&mut ns, "peek8", UType::fun(pt!(Prim::U16), pt!(Prim::U8)));
        member(&mut ns, "poke8", UType::fun(pt!(Prim::U16), UType::fun(pt!(Prim::U8), pt!(Prim::Unit))));
        member(&mut ns, "addr_of", UType::fun(pt!(Prim::Bytes), pt!(Prim::U16)));
        member(&mut ns, "syscall", UType::fun(pt!(Prim::U8), UType::fun(pt!(Prim::U16), UType::fun(pt!(Prim::U16), UType::fun(pt!(Prim::U16), pt!(Prim::U16))))));
        tables.insert("raw".to_string(), ns);
    }
    tables
}

// ---------------------------------------------------------------------------
// Instantiation helpers
// ---------------------------------------------------------------------------

/// Instantiate a scheme into fresh ordinary variables (the single entry
/// point for using a polymorphic constant). Monomorphic schemes return the
/// shared body unchanged — O(1) (M2 review F2). Returns the instantiated
/// type and the old→fresh variable map (the caller transfers the scheme's
/// constraints onto the fresh variables — see `infer`).
pub fn instantiate(typer: &mut Typer, scheme: &Scheme) -> (UType, HashMap<u32, u32>) {
    let mut sub: HashMap<u32, u32> = HashMap::new();
    for &old in &scheme.quantified {
        let fresh = typer.new_var(VarKind::Ordinary);
        sub.insert(old, fresh);
    }
    if sub.is_empty() {
        // Monomorphic: share the resolved body as-is.
        return (scheme.ty.clone(), sub);
    }
    let mut memo: HashMap<usize, UType> = HashMap::new();
    let ty = typer.subst_memo(&scheme.ty, &sub, &mut memo);
    (ty, sub)
}

/// Instantiate a schematic constructor-field tree under the application
/// arguments (`Slot(i)` → `args[i]`).
pub fn instantiate_fields(args: &[UType], fields: &[SchField]) -> Vec<UType> {
    fields.iter().map(|f| instantiate_sch(args, f)).collect()
}

fn instantiate_sch(args: &[UType], f: &SchField) -> UType {
    match f {
        SchField::Slot(i) => args.get(*i as usize).cloned().unwrap_or(UType::Prim(Prim::Unit)),
        SchField::Prim(p) => UType::Prim(*p),
        SchField::Adt(d, subs) => UType::adt(
            d.clone(),
            subs.iter().map(|s| instantiate_sch(args, s)).collect(),
        ),
        SchField::Tuple(items) => UType::tuple(items.iter().map(|s| instantiate_sch(args, s)).collect()),
        SchField::Fun(a, b) => UType::fun(
            instantiate_sch(args, a),
            instantiate_sch(args, b),
        ),
    }
}
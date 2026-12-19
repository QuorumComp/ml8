//! Monomorphic Core IR — the M3a product and the M3b/M4 contract.
//!
//! [`crate::mono`] lowers the typed AST ([`crate::infer::TypedProgram`]) into a
//! [`CoreProgram`]: fully concrete types (no type variables survive), nominal
//! ADT instances with complete layout descriptors, desugared expressions
//! (annotations dropped, `|>` applied, list literals → cons/nil cells, matches →
//! explicit tag/field tests + bindings, parameter patterns destructured at
//! entry), and an evaluation order that is **explicit in the IR** so no later
//! pass can reorder effects.
//!
//! # Evaluation-order contract (pinned for M3b/M4)
//!
//! - **Let-temp chains**: every operand position that interacts with another
//!   evaluation point — application arguments, `Bin`/`Eq`/`Ord` operands,
//!   constructor/tuple fields — evaluates its non-atomic operands into fresh
//!   locals through nested [`CoreExpr::Let`] bindings, strictly left to
//!   right. Atomic operands (literals, `Unit`, local reads, immutable-global
//!   reads, nullary-constructor references) stay inline. **M4 evaluates Let
//!   bindings strictly in source order and never reorders them**; the Let
//!   chain *is* the evaluation order.
//! - Mutable-global reads are deliberately NON-atomic: they are temped in
//!   operand lists, so a read can never slide past a store (an [`Assign`])
//!   that an earlier lowering pass may have temped.
//! - [`CoreExpr::Sequence`], [`CoreExpr::If`], [`CoreExpr::ShortCircuit`] and
//!   [`CoreExpr::Match`] are control-flow nodes: their sub-expressions are
//!   evaluated by the node itself, in the written order. `ShortCircuit`
//!   (`&&`/`||`) evaluates the RHS **only when the LHS does not determine the
//!   result** — a skipped RHS performs no effects and takes no traps
//!   (brief §3.2, IMPLEMENTATION-PLAN M4 task 10).
//! - Assignment [`CoreExpr::Assign`] follows the fixed §3.3 order: the RHS is
//!   evaluated first (to an owned value), then the old cell value is released,
//!   then the new value is stored. M3a emits the value expression only;
//!   M3b's RC pass inserts the release/store sequence around it.
//!
//! # What M3b adds (closure.rs / rc.rs — IMPLEMENTED)
//!
//! M3b consumes [`CoreProgram`] (`crate::mono::lower_to_core`) and adds,
//! without reordering anything above. The public pipeline is
//! [`crate::compile_to_core`] (lower → [`crate::closure::closure_convert`] →
//! [`crate::rc::rc_pass`]); both stages are public and usable individually.
//!
//! - **Closure conversion / lambda lifting** ([`crate::closure`]): every
//!   [`CoreExpr::Lambda`] is lifted into a top-level **direct** function
//!   instance whose parameter list is `[free vars…] ++ [original params…]`
//!   (free variables keep their existing [`LocalId`]s — the lifted body's
//!   references resolve unchanged; call sites pass the free-var values as
//!   leading cells, so a **saturated use allocates no closure**). A lambda in
//!   a value position becomes [`CoreExpr::ClosureConstruct`] — a closure
//!   record (header + `code : u16` + captures packed in natural layout, brief
//!   §3.3) whose `code` is a generated **stage wrapper** (shape
//!   [`CoreFnShape::Closure`]: one parameter + the hidden env cell, §3.6).
//!   [`CoreExpr::FuncRef`] / [`CoreExpr::BuiltinRef`] / [`CoreExpr::ExternRef`]
//!   that survive as values materialise the same way (staged wrapper records);
//!   `let`-bound function refs alias away (their uses resolve to the known
//!   target), and saturated applications through such an alias stay direct.
//! - **Arity analysis**: saturated uses of statically known functions (arity ==
//!   argument count) are direct n-ary calls; partial applications and escaping
//!   functions build stage-wrapper records — `f a` of arity 2 yields a unary
//!   closure taking `b` that direct-calls `f a b`; escaping `f` yields the
//!   staged unary wrappers (`ml8_wrap_{fid}_{k}`: record `k` = the first `k`
//!   original arguments applied; the final stage direct-calls the target).
//!   Calls through locals holding closure records stay indirect
//!   ([`CoreCallee::Value`]).
//! - **Tail-call marks**: every [`CoreExpr::App`] carries a [`TailMark`] —
//!   [`TailMark::DirectTail`] (statically known target: function/builtin/extern)
//!   or [`TailMark::IndirectTail`] (closure record) when in tail position,
//!   verified through `if`, `let`, blocks/sequences and `match` arms returning
//!   tail results; everything else is [`TailMark::NonTail`]. Evaluation order
//!   is untouched (marks never reorder).
//! - **Frame-padding / ABI metadata** ([`CoreFnAbi`] on every instance, final
//!   after the RC pass): arity (parameter cells, env cell included for
//!   [`CoreFnShape::Closure`]), shape, the capture layout of stage wrappers
//!   ([`CoreCapture`] with precomputed payload offsets), `saves_hl` (the
//!   function makes at least one non-tail call), `max_out_args` — the frame
//!   padding requirement: the maximum outgoing/tail-call argument cells of any
//!   call site (32-bit args take two cells, an indirect call adds the env
//!   cell) — and `frame_cells`, a computable upper bound of the distinct local
//!   binders M4 must give DE frame cells to. M4 sizes each padded DE frame
//!   from these so tail calls are O(1) (§3.6).
//! - **RC ownership** ([`crate::rc`]): explicit [`CoreExpr::Retain`] /
//!   [`CoreExpr::Release`] / [`CoreExpr::Move`] nodes (the Move marker is
//!   transparent to emission — it documents the static transfer); move-on-last
//!   use avoids retains; retain only on aliasing/storing; static `rc = 0`
//!   values take the same ops (runtime no-ops while `rc == 0`); mutable
//!   globals are permanent roots (a heap-typed read yields an owned copy;
//!   assignment rewrites to the §3.3 order — evaluate the RHS to an owned
//!   value, release the old cell value, store the new); closures retain
//!   (or move) captures at construction and the destructor plan releases them.
//! - **Plans** ([`RcTables`]): per-ADT-instance and per-closure-shape
//!   **destructor plans** ([`DtorPlan`] — tag-dispatched field release then
//!   allocator return; single-spine loop for lists; worklist-based release
//!   drain, never depth-recursing) and the **equality plan** per
//!   [`CoreExpr::Eq`] type ([`EqPlan`] — structural, spine-iterative for
//!   lists). Ordering domains are int/char/string only (§3.1); string ordering
//!   is the unsigned-byte lexicographic loop M4 emits.
//!
//! # What M4 consumes (emit/)
//!
//! - **Layouts**: [`CoreAdt`] carries, per instantiated ADT, the tag numbers
//!   (declaration order from 0), per-constructor packed fields with pointer
//!   flags and payload offsets, payload sizes, the all-nullary *immediate*
//!   flag (value = tag byte, no heap block, no RC) and the static-block
//!   labels of nullary constructors of payload types. [`describe_layout`]
//!   gives the descriptor for every other shape (tuple/string/bytes/closure/
//!   file/unit/int widths). Block header `{rc : u16, size : u16}`, payload
//!   at +4 (brief §3.3).
//! - **Static data**: [`CoreStatic`] — string literals (`DATA_S`, `rc = 0`,
//!   deduplicated) and nullary static blocks (one per nullary constructor of
//!   a payload type).
//! - **Globals**: [`CoreGlobal`] cells (immutable value instances and mutable
//!   globals) in `BSS_S`; [`CoreProgram::inits`] is the startup order
//!   (source order); [`CoreProgram::entry`] is the `main` instance to call.
//! - **Labels**: every emitted symbol name is a deterministic mangled string
//!   (table below) — the interface to M5-compiled stdlib definitions.
//! - **Operator semantics**: arithmetic wraps mod 2^width; `/`/`mod` check
//!   the divisor and trap on zero (M4 inserts the check — IO_MATH division by
//!   zero never completes); shift counts are assumed in range (UB, no check
//!   emitted, brief §3.1); conversions widen/narrow per the source's
//!   signedness; comparisons produce `bool` 0/1; integer literals carry their
//!   concrete width and were range-checked by M2.
//! - **Matches are exhaustive** (M2 guaranteed): an arm always matches or a
//!   wildcard exists; M4 may emit an unreachable trap after the last arm but
//!   Core does not model fallthrough.
//!
//! # Mangling table (deterministic; every label stays inside the ASMotor
//! symbol charset `[A-Za-z0-9_]`)
//!
//! Two injectivity regimes, stated precisely:
//!
//! - **Escaped heads** (`ml8_fn_`, `ml8_loc_`, `ml8_glob_`, `ml8_static_`,
//!   `ml8_adt_`, `ml8_lam_`, `ml8_wrap_`): `_` in any source identifier is
//!   escaped to `__`, so mangling is injective across instances and user
//!   names (single-underscore fragments can only come from compiler-invented
//!   heads).
//! - **Raw heads** (`ml8_extern_{name}`, `ml8_ns_{Ns}_{member}`): the name /
//!   namespace / member fragments are embedded RAW (no escaping). Injectivity
//!   still holds by a different guarantee: `extern` names are globally unique
//!   (M2 duplicate check) under the reserved `ml8_extern_` prefix, and the
//!   twelve namespace names are compiler-fixed (none contains `_`) with
//!   member names unique within a namespace — so distinct entities never
//!   collide. **M5 handoff**: the ml8-source stdlib must provide definitions
//!   under exactly these raw-label forms.
//!
//! | Entity | Label |
//! |---|---|
//! | top-level function/value instance | `ml8_fn_{esc(name)}` + `_{tyargs…}` when instantiated |
//! | local instance (polymorphic local let) | `ml8_loc_{n}_{esc(name)}` + `_{tyargs…}` |
//! | lifted lambda (M3b closure conversion) | `ml8_lam_{n}_{esc(enclosing fn name)}` (`n` = lift counter, walk order) |
//! | stage wrapper (M3b arity analysis) | `ml8_wrap_{fid}_{k}` — staged unary wrapper of function instance `fid` with `k` arguments applied; `ml8_wrap_b{bid}_{k}` / `ml8_wrap_x{eid}_{k}` for builtin / extern targets |
//! | extern declaration | `ml8_extern_{name}` (raw — monomorphic, names globally unique, prefix reserved) |
//! | namespace member builtin (M5 handoff) | `ml8_ns_{Ns}_{member}` |
//! | flat conversion used as a value | `ml8_builtin_{name}` |
//! | global cell (value instance / mutable) | `ml8_glob_{esc(name)}` + `_{tyargs…}` when instantiated |
//! | string static | `ml8_str_{n}` |
//! | nullary static block | `ml8_static_{ctor_mangle}_{type_mangle}` — ctor_mangle: `[]`→`nil`, `::`→`cons`, else `esc(name)` |
//! | ADT instance info label | `ml8_adt_{type_mangle}` |
//! | destructor label (M4 emits from [`DtorPlan`]) | `ml8_dtor_{adt_mangle}` / `ml8_dtor_cl{fid}` / `ml8_dtor_seq` / `ml8_dtor_file` |
//!
//! Type mangling: primitives mangle to their names; builtin ADTs to
//! `{name}_{arg…}`; user ADTs to `u_{esc(name)}_{arg…}` (the `u_` prefix plus
//! underscore escaping keeps user names disjoint from every compiler-invented
//! head); tuples to `tuple_{field…}`; functions to `fun_{arg}_{res}`.
//!
//! **M5 handoff**: namespace members resolve to builtin targets with
//! monomorphic signatures and the labels above; the ml8-source stdlib compiled
//! in M5 must provide definitions under exactly these labels (the concrete
//! instantiation travels in the call site's argument/result types, not in the
//! label).
//!
//! # Closure ABI contract (M3b → M4, brief §3.3/§3.6)
//!
//! - **Closure record**: `header {rc : u16, size : u16}` + payload
//!   `[code : u16][captures packed in natural layout from payload+2]`. The
//!   capture layout of every record shape is the `abi.captures` list of the
//!   record's `code` function (a [`CoreFnShape::Closure`] stage wrapper);
//!   [`CoreCapture::offset`] is payload-relative (code occupies payload+0..1).
//! - **Stage wrappers** are unary: their parameter list is exactly
//!   `[env, x]` — the hidden env cell (the closure record pointer) first, then
//!   the single parameter. An indirect call through a record passes those two
//!   cells and jumps to `code`; the callee **owns** the env reference (the
//!   caller moved or retained it into the cell) and releases it like any
//!   parameter at its exit (or before its own tail jump). Captures are read
//!   from the env cell with [`CoreProject::ClosureField`].
//! - **Direct calls** to lifted lambdas / local instances pass the free-var
//!   (capture-prefix) values as leading cells — no record, no allocation.
//! - `saves_hl` / `max_out_args` / `frame_cells` on [`CoreFnAbi`] are the
//!   frame-sizing inputs: the DE frame carries params + up to `max_out_args`
//!   padding cells (tail args are written inside the frame for O(1) tail
//!   calls) + up to `frame_cells` local cells; a non-leaf (`saves_hl`) saves
//!   HL on the HL stack and restores it before returning (§3.6). These numbers
//!   are final only after [`crate::rc::rc_pass`] (the RC pass may add let
//!   temps); `rc_pass` refreshes them.

use std::collections::{HashMap, HashSet};
use std::fmt;
use std::sync::Arc;

use crate::span::Span;
use crate::types::AdtDef;

// ---------------------------------------------------------------------------
// Identifiers
// ---------------------------------------------------------------------------

pub type TypeId = u32;
pub type FnId = u32;
pub type GlobalId = u32;
pub type StaticId = u32;
pub type AdtInstId = u32;
pub type BuiltinId = u32;
pub type ExternId = u32;
pub type LocalId = u32;

// ---------------------------------------------------------------------------
// Errors
// ---------------------------------------------------------------------------

/// A monomorphization/lowering failure: a message plus the span that caused
/// it (diagnostics are positioned, like every earlier pass).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreError {
    pub span: Span,
    pub msg: String,
}

impl CoreError {
    pub fn new(span: Span, msg: impl Into<String>) -> CoreError {
        CoreError { span, msg: msg.into() }
    }
    pub(crate) fn internal(msg: impl Into<String>) -> CoreError {
        CoreError { span: Span::default(), msg: msg.into() }
    }
}

impl fmt::Display for CoreError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.msg)
    }
}

// ---------------------------------------------------------------------------
// Concrete types
// ---------------------------------------------------------------------------

/// A concrete integer type: width + signedness (brief §3.1).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum IntTy {
    I8,
    I16,
    I32,
    U8,
    U16,
    U32,
}

impl IntTy {
    /// Payload size in bytes (1/2/4, little-endian).
    pub fn size(self) -> u16 {
        match self {
            IntTy::I8 | IntTy::U8 => 1,
            IntTy::I16 | IntTy::U16 => 2,
            IntTy::I32 | IntTy::U32 => 4,
        }
    }

    pub fn signed(self) -> bool {
        matches!(self, IntTy::I8 | IntTy::I16 | IntTy::I32)
    }

    pub fn name(self) -> &'static str {
        match self {
            IntTy::I8 => "i8",
            IntTy::I16 => "i16",
            IntTy::I32 => "i32",
            IntTy::U8 => "u8",
            IntTy::U16 => "u16",
            IntTy::U32 => "u32",
        }
    }
}

/// The scalar endpoints of an explicit conversion (§3.1: the 30 ordered
/// integer pairs plus `char_to_u8`/`u8_to_char`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum CoreScalar {
    Int(IntTy),
    Char,
}

impl CoreScalar {
    pub fn name(self) -> String {
        match self {
            CoreScalar::Int(t) => t.name().to_string(),
            CoreScalar::Char => "char".to_string(),
        }
    }
}

/// Arithmetic / bitwise / shift operators at a concrete width.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum CoreBinOp {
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
}

impl CoreBinOp {
    pub fn symbol(self) -> &'static str {
        match self {
            CoreBinOp::Add => "+",
            CoreBinOp::Sub => "-",
            CoreBinOp::Mul => "*",
            CoreBinOp::Div => "/",
            CoreBinOp::Mod => "mod",
            CoreBinOp::Land => "land",
            CoreBinOp::Lor => "lor",
            CoreBinOp::Lxor => "lxor",
            CoreBinOp::Lsl => "lsl",
            CoreBinOp::Lsr => "lsr",
            CoreBinOp::Asr => "asr",
        }
    }

    /// True for `/` and `mod` — M4 must check the divisor and trap on zero.
    pub fn is_dividing(self) -> bool {
        matches!(self, CoreBinOp::Div | CoreBinOp::Mod)
    }
}

/// Ordering comparisons (§3.1: integers, `char`, `string`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum CoreOrdOp {
    Lt,
    Le,
    Gt,
    Ge,
}

impl CoreOrdOp {
    pub fn symbol(self) -> &'static str {
        match self {
            CoreOrdOp::Lt => "<",
            CoreOrdOp::Le => "<=",
            CoreOrdOp::Gt => ">",
            CoreOrdOp::Ge => ">=",
        }
    }
}

/// Short-circuit boolean operators.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum CoreLogicOp {
    And,
    Or,
}

/// The domain an ordering comparison works on (concrete, checked).
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum CoreOrdered {
    Int(IntTy),
    Char,
    String,
}

impl CoreOrdered {
    pub fn name(&self) -> String {
        match self {
            CoreOrdered::Int(t) => t.name().to_string(),
            CoreOrdered::Char => "char".to_string(),
            CoreOrdered::String => "string".to_string(),
        }
    }
}

/// A fully concrete Core type. Structural children are `Arc`-shared (the
/// interner in [`crate::mono`] guarantees pointer identity = structural
/// identity, so types are never deep-cloned and comparisons can use
/// pointer equality as a fast path).
#[derive(Clone)]
pub enum CoreType {
    Int(IntTy),
    Char,
    Bool,
    Unit,
    /// Immutable byte sequence; literals are static `rc = 0` blocks.
    String,
    /// Mutable flat byte buffer; no pointer fields.
    Bytes,
    /// Opaque kernel file handle: not equality-safe, not ordered.
    File,
    /// Nominal ADT application with concrete arguments. Identity of the ADT
    /// definition is the `Arc<AdtDef>`; arguments are the instantiation.
    Adt(Arc<AdtDef>, Arc<[CoreType]>),
    Tuple(Arc<[CoreType]>),
    Fun(Arc<CoreFunNode>),
}

/// One half of a Core function type node.
#[derive(Clone)]
pub struct CoreFunNode {
    pub arg: CoreType,
    pub res: CoreType,
}

impl CoreType {
    pub fn fun(arg: CoreType, res: CoreType) -> CoreType {
        CoreType::Fun(Arc::new(CoreFunNode { arg, res }))
    }

    pub fn tuple(items: Vec<CoreType>) -> CoreType {
        CoreType::Tuple(Arc::from(items))
    }

    pub fn adt(def: Arc<AdtDef>, args: Vec<CoreType>) -> CoreType {
        CoreType::Adt(def, Arc::from(args))
    }

    /// Is this shape an integer type?
    pub fn as_int(&self) -> Option<IntTy> {
        match self {
            CoreType::Int(t) => Some(*t),
            _ => None,
        }
    }

    /// Short human-readable name (diagnostics); ADT/tuple/fun shapes are
    /// rendered by [`describe_type`] (capped).
    pub fn simple_name(&self) -> String {
        match self {
            CoreType::Int(t) => t.name().to_string(),
            CoreType::Char => "char".into(),
            CoreType::Bool => "bool".into(),
            CoreType::Unit => "unit".into(),
            CoreType::String => "string".into(),
            CoreType::Bytes => "bytes".into(),
            CoreType::File => "file".into(),
            CoreType::Adt(def, args) => {
                if args.is_empty() {
                    def.name.clone()
                } else {
                    format!("{} …", def.name)
                }
            }
            CoreType::Tuple(_) => "tuple".into(),
            CoreType::Fun(_) => "function".into(),
        }
    }
}

/// Escape an identifier fragment for mangling: `_` → `__` (source identifiers
/// are ASCII, so the escape is unambiguous and keeps mangled labels inside the
/// ASMotor symbol charset `[A-Za-z0-9_]`). Shared by the monomorphizer and
/// closure conversion so both produce identical label fragments.
pub(crate) fn esc(name: &str) -> String {
    name.replace('_', "__")
}

/// Peel a concrete function type into its argument types and result. The
/// `what` text names the offending value in the internal-invariant message.
pub fn peel_arrow(ty: &CoreType, span: Span, what: &str) -> Result<(Vec<CoreType>, CoreType), CoreError> {
    let mut args = vec![];
    let mut cur = ty.clone();
    while let CoreType::Fun(f) = &cur {
        args.push(f.arg.clone());
        cur = f.res.clone();
    }
    if args.is_empty() {
        return Err(CoreError::new(span, format!("internal: `{what}` is not a function type")));
    }
    Ok((args, cur))
}

/// The primitive TypeIds are fixed at 0..=11 (stable across runs; structural
/// ids start after them). This table is the single source of that ordering:
/// the mono interner seeds from it and [`TypeIndex::id_of`] resolves against
/// it, so primitive identity cannot drift between passes.
pub fn primitive_types() -> [CoreType; 12] {
    [
        CoreType::Int(IntTy::I8),
        CoreType::Int(IntTy::I16),
        CoreType::Int(IntTy::I32),
        CoreType::Int(IntTy::U8),
        CoreType::Int(IntTy::U16),
        CoreType::Int(IntTy::U32),
        CoreType::Char,
        CoreType::Bool,
        CoreType::Unit,
        CoreType::String,
        CoreType::Bytes,
        CoreType::File,
    ]
}

/// The fixed interned id of a primitive type, or `None` for shaped types.
pub fn primitive_id(ty: &CoreType) -> Option<TypeId> {
    primitive_types()
        .into_iter()
        .position(|candidate| same_primitive(&candidate, ty))
        .map(|id| id as TypeId)
}

fn same_primitive(a: &CoreType, b: &CoreType) -> bool {
    match (a, b) {
        (CoreType::Int(x), CoreType::Int(y)) => x == y,
        (CoreType::Char, CoreType::Char) => true,
        (CoreType::Bool, CoreType::Bool) => true,
        (CoreType::Unit, CoreType::Unit) => true,
        (CoreType::String, CoreType::String) => true,
        (CoreType::Bytes, CoreType::Bytes) => true,
        (CoreType::File, CoreType::File) => true,
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Bounded rendering / Debug (share-aware: every visit spends budget, so a
// diagnostic never builds an unbounded string even on deep chain DAGs — the
// same discipline as `Typer::render`, M2 review F2)
// ---------------------------------------------------------------------------

/// Rendering budget (characters) for any Core type string.
pub const TYPE_DESC_CAP: i64 = 512;

/// Maximum length of a full structural mangling fragment before the interner
/// falls back to the bounded prefix + fingerprint digest (see
/// [`CoreTypeEntry::mangle`]).
pub const MANGLE_CAP: usize = 160;

/// Render a Core type for diagnostics, capped at [`TYPE_DESC_CAP`] characters.
pub fn describe_type(ty: &CoreType) -> String {
    let mut left: i64 = TYPE_DESC_CAP;
    let s = describe_b(ty, &mut left, &mut HashSet::new());
    if left <= 0 {
        format!("{s}…")
    } else {
        s
    }
}

fn describe_b(ty: &CoreType, b: &mut i64, seen: &mut HashSet<usize>) -> String {
    if *b <= 0 {
        return String::new();
    }
    // Shared-node guard: a DAG node revisited through a different path is
    // rendered once; further visits cost budget only (no output).
    if let Some(ptr) = type_node_ptr(ty) {
        if !seen.insert(ptr) {
            *b -= 1;
            return "…".to_string();
        }
    }
    *b -= 1;
    match ty {
        CoreType::Int(t) => {
            let s = t.name().to_string();
            *b -= s.len() as i64;
            s
        }
        CoreType::Char => spend("char", b),
        CoreType::Bool => spend("bool", b),
        CoreType::Unit => spend("unit", b),
        CoreType::String => spend("string", b),
        CoreType::Bytes => spend("bytes", b),
        CoreType::File => spend("file", b),
        CoreType::Adt(def, args) => {
            if args.is_empty() {
                return spend(&def.name, b);
            }
            let mut out = spend(&def.name, b);
            out.push(' ');
            *b -= 1;
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    if *b <= 0 {
                        return out;
                    }
                    out.push(' ');
                    *b -= 1;
                }
                out.push_str(&describe_atom_b(a, b, seen));
            }
            out
        }
        CoreType::Tuple(items) => {
            let mut out = String::new();
            for (i, a) in items.iter().enumerate() {
                if i > 0 {
                    if *b <= 0 {
                        return out;
                    }
                    out.push_str(" * ");
                    *b -= 3;
                }
                out.push_str(&describe_atom_b(a, b, seen));
            }
            out
        }
        CoreType::Fun(f) => {
            let mut out = describe_atom_b(&f.arg, b, seen);
            if *b <= 0 {
                return out;
            }
            out.push_str(" -> ");
            *b -= 4;
            out.push_str(&describe_b(&f.res, b, seen));
            out
        }
    }
}

fn describe_atom_b(ty: &CoreType, b: &mut i64, seen: &mut HashSet<usize>) -> String {
    let shaped = matches!(ty, CoreType::Fun(_) | CoreType::Tuple(_))
        || matches!(ty, CoreType::Adt(_, args) if !args.is_empty());
    let r = describe_b(ty, b, seen);
    if shaped && *b > 0 {
        *b -= 2;
        format!("({r})")
    } else {
        r
    }
}

fn spend(s: &str, b: &mut i64) -> String {
    *b -= s.len() as i64;
    s.to_string()
}

/// Structural-node pointer for visited-set caching (mirrors
/// [`crate::types::UType::node_ptr`]). Shared by Core's share-aware walks and
/// the mono interner so both use the same structural identity key.
pub fn type_node_ptr(ty: &CoreType) -> Option<usize> {
    match ty {
        CoreType::Adt(_, args) => Some(Arc::as_ptr(args) as *const u8 as usize),
        CoreType::Tuple(items) => Some(Arc::as_ptr(items) as *const u8 as usize),
        CoreType::Fun(f) => Some(Arc::as_ptr(f) as *const u8 as usize),
        _ => None,
    }
}

impl fmt::Debug for CoreType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Capped, share-aware rendering (never an unbounded expansion).
        write!(f, "{}", describe_type(self))
    }
}

// ---------------------------------------------------------------------------
// Constraint predicates (brief §3.1) — share-aware (visited sets)
// ---------------------------------------------------------------------------

/// Equality-safety: no function value and no `file` anywhere inside (a
/// violation makes structural `=`/`<>` a static error).
pub fn is_eq_safe(ty: &CoreType) -> bool {
    let mut seen = HashSet::new();
    eq_safe_walk(ty, &mut seen)
}

fn eq_safe_walk(ty: &CoreType, seen: &mut HashSet<usize>) -> bool {
    if let Some(ptr) = type_node_ptr(ty) {
        if !seen.insert(ptr) {
            return true;
        }
    }
    match ty {
        CoreType::Fun(_) => false,
        CoreType::File => false,
        CoreType::Int(_) | CoreType::Char | CoreType::Bool | CoreType::Unit | CoreType::String
        | CoreType::Bytes => true,
        CoreType::Adt(_, args) | CoreType::Tuple(args) => {
            args.iter().all(|a| eq_safe_walk(a, seen))
        }
    }
}

/// Ordered domain: only integer types, `char` and `string` (§3.1).
pub fn is_ordered(ty: &CoreType) -> bool {
    let mut seen = HashSet::new();
    ordered_walk(ty, &mut seen)
}

fn ordered_walk(ty: &CoreType, seen: &mut HashSet<usize>) -> bool {
    if let Some(ptr) = type_node_ptr(ty) {
        if !seen.insert(ptr) {
            return true;
        }
    }
    matches!(ty, CoreType::Int(_) | CoreType::Char | CoreType::String)
}

// ---------------------------------------------------------------------------
// Layout descriptors (brief §3.3 value-layout table)
// ---------------------------------------------------------------------------

/// One packed field of a block payload.
#[derive(Clone, Debug)]
pub struct FieldLayout {
    /// The field's concrete type.
    pub ty: CoreType,
    /// Pointer fields occupy one 2-byte cell; scalars are inline.
    pub is_pointer: bool,
    /// Byte offset of the field within the payload (after the tag byte for
    /// ADT blocks; tuples have no tag).
    pub offset: u16,
    /// Inline size in bytes: 0 (unit / all-nullary immediate), 1 (i8/u8/char/
    /// bool), 2 (i16/u16, pointers), 4 (i32/u32).
    pub size: u16,
}

/// One constructor alternative of an instantiated ADT.
#[derive(Clone, Debug)]
pub struct CtorLayout {
    /// Tag number: declaration order starting at 0 (brief §3.3).
    pub tag: u8,
    /// Surface name (`Some`, `[]` → nil, `::` → cons, …).
    pub name: String,
    /// Mangled constructor name fragment for static labels.
    pub mangle: String,
    pub nullary: bool,
    /// Packed fields in declaration order (empty for nullary).
    pub fields: Vec<FieldLayout>,
    /// Payload byte count: 1 (tag) + Σ field sizes. For an all-nullary ADT
    /// the value is an immediate tag byte and this is informational (0).
    pub payload_size: u16,
    /// `Some` when this nullary constructor of a *payload* type needs a
    /// static `rc = 0` block (e.g. `None`, `[]`); `None` for immediates and
    /// for fielded constructors.
    pub static_label: Option<String>,
}

/// An instantiated nominal ADT with its complete layout descriptor.
#[derive(Clone, Debug)]
pub struct CoreAdt {
    pub inst: AdtInstId,
    /// Definition name (nominal identity is the `Arc<AdtDef>`).
    pub def_name: String,
    pub builtin: bool,
    /// Concrete type arguments (declaration order).
    pub args: Vec<CoreType>,
    /// Info label (`ml8_adt_…`).
    pub label: String,
    /// All constructors nullary → values are immediate tag bytes: no heap
    /// block, no RC (brief §3.3).
    pub immediate: bool,
    /// Constructors in declaration order with tags from 0.
    pub ctors: Vec<CtorLayout>,
}

/// The layout descriptor of any Core type shape (the non-ADT half of the
/// table; ADT instances live in [`CoreProgram::adts`]).
#[derive(Clone, Debug)]
pub enum LayoutDesc {
    /// Unboxed integer: 1/2/4 bytes little-endian.
    Int(IntTy),
    /// One byte (0/1 for bool).
    Char,
    Bool,
    /// Zero size.
    Unit,
    /// `header + length : u16 + bytes` (no terminator). `mutable` distinguishes
    /// `bytes` (heap, RC) from `string` (immutable; literals static `rc = 0`).
    Seq { mutable: bool },
    /// Opaque pointer/handle to a heap block with the 28-byte kernel file
    /// struct (≥ $4000); RC-managed.
    File,
    /// `header + code : u16 + captured values` — the capture list is filled by
    /// M3b closure conversion.
    Closure,
    /// An ADT instance: see [`CoreAdt`] (immediate tag byte, or header + tag +
    /// packed fields).
    Adt(AdtInstId),
    /// `header + packed fields`, no tag.
    Tuple(Vec<FieldLayout>),
}

/// Maximum representable payload (`size : u16` tops out; brief §3.1/§3.3).
pub const MAX_PAYLOAD_SIZE: u32 = 65_535;

/// `(is_pointer, inline size)` of a field shape that does NOT need the ADT
/// registry: pointers (heap-block shapes) take one 2-byte cell; scalars are
/// inline; `unit` is zero bytes. ADT fields need the registry (an
/// all-nullary/immediate ADT is one inline byte, anything else a pointer
/// cell), so [`describe_layout`] / [`field_layouts`] take a resolver that
/// answers those from the program's [`CoreAdt`] table; returns `None` for
/// `Adt` shapes.
pub fn static_field_shape(ty: &CoreType) -> Option<(bool, u16)> {
    match ty {
        CoreType::Int(t) => Some((false, t.size())),
        CoreType::Char | CoreType::Bool => Some((false, 1)),
        CoreType::Unit => Some((false, 0)),
        CoreType::String | CoreType::Bytes | CoreType::File | CoreType::Fun(_) => Some((true, 2)),
        CoreType::Tuple(_) => Some((true, 2)),
        CoreType::Adt(_, _) => None,
    }
}

/// Compute the layout descriptor of a concrete type. `shape` resolves one
/// field's `(is_pointer, size)` — including ADT instances (via the
/// [`CoreAdt`] table); `adt_inst` resolves an ADT type to its instance id.
/// The mono pass supplies both from its registries; they are parameters so
/// this function stays pure and total.
pub fn describe_layout(
    ty: &CoreType,
    shape: &dyn Fn(&CoreType) -> (bool, u16),
    adt_inst: &dyn Fn(&CoreType) -> Option<AdtInstId>,
) -> LayoutDesc {
    match ty {
        CoreType::Int(t) => LayoutDesc::Int(*t),
        CoreType::Char => LayoutDesc::Char,
        CoreType::Bool => LayoutDesc::Bool,
        CoreType::Unit => LayoutDesc::Unit,
        CoreType::String => LayoutDesc::Seq { mutable: false },
        CoreType::Bytes => LayoutDesc::Seq { mutable: true },
        CoreType::File => LayoutDesc::File,
        CoreType::Fun(_) => LayoutDesc::Closure,
        CoreType::Adt(_, _) => LayoutDesc::Adt(
            adt_inst(ty).expect("ADT instance registered before layout"),
        ),
        CoreType::Tuple(items) => LayoutDesc::Tuple(field_layouts(items, shape, 0)),
    }
}

/// Packed field layouts for a sequence of types (declaration order, no
/// alignment padding — the heap is byte-granular, brief §3.3). `base` is the
/// payload-relative offset the first field starts at: 1 for ADT constructors
/// (the tag byte occupies payload+0), 0 for tuples (no tag).
pub fn field_layouts(
    items: &[CoreType],
    shape: &dyn Fn(&CoreType) -> (bool, u16),
    base: u32,
) -> Vec<FieldLayout> {
    let mut out = Vec::with_capacity(items.len());
    let mut offset: u32 = base;
    for ty in items {
        let (is_pointer, size) = shape(ty);
        out.push(FieldLayout {
            ty: ty.clone(),
            is_pointer,
            offset: offset as u16,
            size,
        });
        offset += size as u32;
    }
    out
}

// ---------------------------------------------------------------------------
// Shared iterative expression walking (M3b review F4 — deep Core chains)
// ---------------------------------------------------------------------------

/// **Core-depth limit** (backstop guard, not an overflow crutch): a flat list
/// literal `[e1; …; eN]` lowers to a right-nested cons chain N deep — the one
/// Core shape whose depth the source AST budget (≤ 256) does NOT bound. The
/// M3b walkers handle chain shapes iteratively (explicit stacks / the
/// constructor-chain fast path), but recursive DROP glue and derived
/// `Debug` formatting still cost stack per level; this limit keeps every
/// accepted program's total Core depth inside the stack a caller thread
/// (8 MiB class) can drop/print recursively. Depth beyond the limit is a
/// clean positioned diagnostic, never an abort.
///
/// **M4 inherits this discipline**: the emitter receives programs of at most
/// [`CORE_DEPTH_LIMIT`] Core depth, and any emitter structure that recurses
/// per chain level (or per node) must itself be chain-iterative or respect
/// the bound.
pub const CORE_DEPTH_LIMIT: u32 = 12_000;

/// Push a node's child expressions onto `stack` in REVERSE written order (so
/// popping yields pre-order, left-to-right — the order every order-sensitive
/// consumer (free-variable lists, plan tables, use counting) relies on).
pub(crate) fn push_children_rev<'a>(node: &'a CoreExpr, stack: &mut Vec<&'a CoreExpr>) {
    match node {
        CoreExpr::Assign { value, .. } => stack.push(value),
        CoreExpr::Let { value, body, .. } => {
            stack.push(body);
            stack.push(value);
        }
        CoreExpr::Sequence { lhs, rhs, .. } => {
            stack.push(rhs);
            stack.push(lhs);
        }
        CoreExpr::If { cond, then_branch, else_branch, .. } => {
            stack.push(else_branch);
            stack.push(then_branch);
            stack.push(cond);
        }
        CoreExpr::Match { arms, .. } => {
            for arm in arms.iter().rev() {
                stack.push(&arm.body);
            }
        }
        CoreExpr::CtorConstruct { fields, .. } | CoreExpr::TupleConstruct { fields, .. } => {
            for f in fields.iter().rev() {
                stack.push(f);
            }
        }
        CoreExpr::ClosureConstruct { captures, .. } => {
            for c in captures.iter().rev() {
                stack.push(c);
            }
        }
        CoreExpr::App { args, .. } => {
            for a in args.iter().rev() {
                stack.push(a);
            }
        }
        CoreExpr::Retain { value, .. } | CoreExpr::Release { value, .. } | CoreExpr::Move { value, .. } => {
            stack.push(value)
        }
        CoreExpr::Convert { value, .. } | CoreExpr::Not { value, .. } | CoreExpr::Neg { value, .. } => {
            stack.push(value)
        }
        CoreExpr::Bin { lhs, rhs, .. }
        | CoreExpr::ShortCircuit { lhs, rhs, .. }
        | CoreExpr::Eq { lhs, rhs, .. }
        | CoreExpr::Ord { lhs, rhs, .. } => {
            stack.push(rhs);
            stack.push(lhs);
        }
        CoreExpr::Lambda { body, .. } => stack.push(body),
        _ => {}
    }
}

/// Pre-order ITERATIVE walk of an expression tree (explicit stack — safe for
/// arbitrarily deep chains up to [`CORE_DEPTH_LIMIT`]). Visit order matches
/// the natural recursive pre-order exactly (children in written order), so
/// order-sensitive consumers stay deterministic.
pub(crate) fn walk_expr(e: &CoreExpr, f: &mut dyn FnMut(&CoreExpr)) {
    let mut stack: Vec<&CoreExpr> = vec![e];
    while let Some(node) = stack.pop() {
        f(node);
        push_children_rev(node, &mut stack);
    }
}

/// Maximum nesting depth of a Core expression tree, computed ITERATIVELY.
/// Returns `(depth, span of the first deepest node in pre-order)`; the root
/// alone has depth 1.
pub(crate) fn core_depth(e: &CoreExpr) -> (u32, Span) {
    let mut stack: Vec<(&CoreExpr, u32)> = vec![(e, 1)];
    let mut best = (1u32, e.span());
    while let Some((node, d)) = stack.pop() {
        if d > best.0 {
            best = (d, node.span());
        }
        let mut children: Vec<&CoreExpr> = vec![];
        push_children_rev(node, &mut children);
        for c in children {
            stack.push((c, d + 1));
        }
    }
    best
}

/// The [`CORE_DEPTH_LIMIT`] backstop: a positioned diagnostic instead of a
/// stack abort. `what` names the checked region (function/global) for the
/// message.
pub(crate) fn check_core_depth(root: &CoreExpr, what: &str) -> Result<(), CoreError> {
    let (depth, span) = core_depth(root);
    if depth > CORE_DEPTH_LIMIT {
        return Err(CoreError::new(
            span,
            format!(
                "core expression nesting depth {depth} exceeds the supported limit {CORE_DEPTH_LIMIT} ({what}) — \
                 flat list literals lower to right-nested cons chains, and the recursive drop/debug formatting \
                 bounds how deep a chain may grow; split the literal"
            ),
        ));
    }
    Ok(())
}

/// Right-nested `CtorConstruct` chain detection (the flat-list-literal shape).
/// Returns the spine levels `(node, chain-field position)` from the root down
/// to — but not including — the innermost constructor node; `None` when `e`
/// is not a chain root (a `CtorConstruct` with no `CtorConstruct` field). The
/// last `CtorConstruct` field of each level is the chain link (cons tails
/// sit there for list literals); other constructor fields keep ordinary
/// recursive handling.
pub(crate) fn ctor_chain_spine(e: &CoreExpr) -> Option<Vec<(&CoreExpr, usize)>> {
    let mut levels: Vec<(&CoreExpr, usize)> = vec![];
    let mut cur = e;
    loop {
        let fields = match cur {
            CoreExpr::CtorConstruct { fields, .. } => fields,
            _ => break,
        };
        match fields.iter().rposition(|f| matches!(f, CoreExpr::CtorConstruct { .. })) {
            Some(pos) => {
                levels.push((cur, pos));
                cur = &fields[pos];
            }
            None => break,
        }
    }
    if levels.is_empty() {
        None
    } else {
        Some(levels)
    }
}

// ---------------------------------------------------------------------------
// Shared type/instance lookup (M3b passes)
// ---------------------------------------------------------------------------

/// Overflow-safe payload-ceiling check (F9) for every interned TUPLE type:
/// packed field offsets are `u16`, so a tuple whose natural packed layout
/// would exceed [`MAX_PAYLOAD_SIZE`] bytes cannot be a heap block — the same
/// class of error the ADT path raises at mono time (`ensure_adt_instance`).
/// `string`/`bytes` are covered upstream (the 65,533-byte content ceiling is
/// an M2 error for literals); closure-capture layouts are checked where they
/// are computed (`crate::closure`'s wrapper capture layouts).
pub(crate) fn check_layout_ceilings(prog: &CoreProgram) -> Result<(), CoreError> {
    let idx = TypeIndex::new(&prog.types, &prog.adts);
    for entry in &prog.types {
        if let CoreType::Tuple(items) = &entry.ty {
            let mut offset: u32 = 0;
            for it in items.iter() {
                let (_is_pointer, size) = idx.field_shape(it);
                offset += size as u32;
                if offset > MAX_PAYLOAD_SIZE {
                    return Err(CoreError::new(
                        Span::default(),
                        format!(
                            "type `{}` exceeds the {MAX_PAYLOAD_SIZE}-byte block format ceiling (packed payload would be {offset} bytes)",
                            describe_type(&entry.ty)
                        ),
                    ));
                }
            }
        }
    }
    Ok(())
}

/// Structural type identity: the interner guarantees pointer identity =
/// structural identity for shaped nodes (children are interned bottom-up and
/// shared), so shaped comparison is node-pointer equality and primitives
/// compare by variant.
fn ty_same(a: &CoreType, b: &CoreType) -> bool {
    match (a, b) {
        (CoreType::Int(x), CoreType::Int(y)) => x == y,
        (CoreType::Char, CoreType::Char) => true,
        (CoreType::Bool, CoreType::Bool) => true,
        (CoreType::Unit, CoreType::Unit) => true,
        (CoreType::String, CoreType::String) => true,
        (CoreType::Bytes, CoreType::Bytes) => true,
        (CoreType::File, CoreType::File) => true,
        (CoreType::Adt(d1, a1), CoreType::Adt(d2, a2)) => {
            Arc::ptr_eq(d1, d2) && Arc::ptr_eq(a1, a2)
        }
        (CoreType::Tuple(x), CoreType::Tuple(y)) => Arc::ptr_eq(x, y),
        (CoreType::Fun(x), CoreType::Fun(y)) => Arc::ptr_eq(x, y),
        _ => false,
    }
}

/// Lookup index over a program's interned types and ADT instances, shared by
/// the M3b passes (closure capture layouts, RC plans). Shaped-type lookup is
/// O(1) by node pointer; ADT-instance lookup scans the (small) instance list
/// with pointer-equality matching.
pub struct TypeIndex<'p> {
    adts: &'p [CoreAdt],
    /// Node pointer → interned id (shaped entries only).
    ptr_id: HashMap<usize, TypeId>,
    /// Argument-count bucket → candidate ADT instance ids (matched
    /// structurally in [`TypeIndex::adt_inst`]).
    adt_candidates: HashMap<usize, Vec<AdtInstId>>,
}

impl<'p> TypeIndex<'p> {
    pub fn new(types: &'p [CoreTypeEntry], adts: &'p [CoreAdt]) -> TypeIndex<'p> {
        let mut ptr_id = HashMap::new();
        for e in types {
            if let Some(ptr) = type_node_ptr(&e.ty) {
                ptr_id.insert(ptr, e.id);
            }
        }
        let mut adt_candidates: HashMap<usize, Vec<AdtInstId>> = HashMap::new();
        for a in adts {
            adt_candidates.entry(a.args.len()).or_default().push(a.inst);
        }
        TypeIndex { adts, ptr_id, adt_candidates }
    }

    /// The interned id of a type (shaped types must have passed through the
    /// mono interner; primitives resolve by value).
    pub fn id_of(&self, ty: &CoreType) -> Option<TypeId> {
        if let Some(ptr) = type_node_ptr(ty) {
            return self.ptr_id.get(&ptr).copied();
        }
        // Primitives: the fixed ids 0..=11 owned by `crate::core`.
        primitive_id(ty)
    }

    /// The ADT instance of an instantiated ADT type (structural match: the
    /// definition name plus identical arguments).
    pub fn adt_inst(&self, ty: &CoreType) -> Option<AdtInstId> {
        let (def, args) = match ty {
            CoreType::Adt(d, a) => (d, a),
            _ => return None,
        };
        for &inst in self.adt_candidates.get(&args.len())?.iter() {
            let cand = &self.adts[inst as usize];
            if cand.def_name != def.name || cand.args.len() != args.len() {
                continue;
            }
            if cand.args.iter().zip(args.iter()).all(|(x, y)| ty_same(x, y)) {
                return Some(inst);
            }
        }
        None
    }

    /// `(is_pointer, inline size)` of one field shape, ADT-aware (an
    /// all-nullary/immediate ADT is one inline byte — the mono contract).
    pub fn field_shape(&self, ty: &CoreType) -> (bool, u16) {
        match ty {
            CoreType::Adt(_, _) => {
                let inst = self.adt_inst(ty).expect("ADT instance registered");
                if self.adts[inst as usize].immediate {
                    (false, 1)
                } else {
                    (true, 2)
                }
            }
            other => static_field_shape(other).expect("non-ADT shapes are static"),
        }
    }
}

// ---------------------------------------------------------------------------
// Core expressions
// ---------------------------------------------------------------------------

/// How an application's callee resolves in Core.
#[derive(Clone, Debug)]
pub enum CoreCallee {
    /// Direct call to a monomorphic function instance (saturated n-ary once
    /// M3b's arity analysis decides; the argument list is preserved as typed).
    Func { func: FnId },
    /// A compiler-provided namespace member (`List.map`, `raw.peek8`, …):
    /// builtin target with a monomorphic signature and the mangled label
    /// handed to M5 (§3.7; M3 design notes).
    Builtin { builtin: BuiltinId },
    /// An `extern` declaration — a hand-written ASMotor routine reached
    /// through M4's emitted ABI wrapper (brief §3.4).
    Extern { extern_id: ExternId },
    /// A computed function value held in a local (closure / indirect call —
    /// M3b refines to direct where arity analysis allows).
    Value { local: LocalId },
}

impl CoreCallee {
    /// Whether the call target is statically known (direct) — an indirect
    /// (closure-record) call goes through [`CoreCallee::Value`].
    pub fn is_direct(&self) -> bool {
        !matches!(self, CoreCallee::Value { .. })
    }
}

/// Tail-call mark on an application (M3b arity/tail analysis; brief §3.6).
///
/// M4 emits [`TailMark::DirectTail`] / [`TailMark::IndirectTail`] sites as
/// O(1) tail jumps into the current frame's padding area (args written into
/// frame cells, `LCR` SP adjust, `J` / `J (reg)` — HL untouched); a
/// [`TailMark::NonTail`] site is an ordinary call (the callee's frame is a
/// fresh allocation on top, and the caller's HL link must be saved when
/// [`CoreFnAbi::saves_hl`] is set).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TailMark {
    /// Ordinary (non-tail) call.
    NonTail,
    /// Tail call to a statically known target (function / builtin / extern).
    DirectTail,
    /// Tail call through a closure record (indirect: `J (code)` with the
    /// record pointer in the hidden env cell).
    IndirectTail,
}

/// Field projection (extraction) — used by parameter destructuring and by
/// match-step extraction.
#[derive(Clone, Debug)]
pub enum CoreProject {
    /// Field `index` of a constructor block of ADT instance `adt` (tag `tag`).
    CtorField { adt: AdtInstId, tag: u8, index: usize },
    /// Field `index` of a tuple block.
    TupleField { index: usize },
    /// Capture `index` of a closure record reached through the hidden env
    /// cell (M3b closure conversion): the target local holds the closure
    /// pointer; the capture is read at the payload offset recorded in the
    /// code function's [`CoreFnAbi::captures`] ([`CoreCapture::offset`]).
    ClosureField { index: usize },
}

/// One lowered match arm: `steps` run in order (a failed test moves to the
/// next arm); `binds` record the pattern's variable bindings (aliasing the
/// temps they name — no runtime code); then `body`. M2 guaranteed
/// exhaustiveness, so fallthrough cannot happen (M4 may trap unreachable).
#[derive(Clone, Debug)]
pub struct CoreArm {
    pub steps: Vec<CoreStep>,
    pub binds: Vec<CoreBind>,
    pub body: CoreExpr,
    pub span: Span,
}

/// A pattern-variable binding recorded on an arm (informational: the local
/// the binder names; M3b's RC pass reads liveness from these).
#[derive(Clone, Debug)]
pub struct CoreBind {
    pub name: String,
    pub local: LocalId,
    pub ty: CoreType,
    pub span: Span,
}

/// One arm step: an explicit tag/field test or a field extraction binding a
/// fresh local (M4 lowers these without any type information — every constant
/// it needs is here).
#[derive(Clone, Debug)]
pub enum CoreStep {
    /// ADT tag test (works for heap blocks and immediates alike).
    TestTag {
        value: LocalId,
        adt: AdtInstId,
        tag: u8,
        span: Span,
    },
    /// Integer literal equality at a concrete width.
    TestIntEq {
        value: LocalId,
        ty: IntTy,
        lit: i128,
        span: Span,
    },
    TestCharEq {
        value: LocalId,
        lit: u8,
        span: Span,
    },
    TestBoolEq {
        value: LocalId,
        lit: bool,
        span: Span,
    },
    /// String content equality against static data (M3b/M4 lower to the
    /// iterative equality plan).
    TestStrEq {
        value: LocalId,
        static_id: StaticId,
        len: u16,
        span: Span,
    },
    /// Extract constructor field `index` of the value into `out`.
    ExtractCtorField {
        out: LocalId,
        value: LocalId,
        adt: AdtInstId,
        tag: u8,
        index: usize,
        ty: CoreType,
        span: Span,
    },
    /// Extract tuple field `index` of the value into `out`.
    ExtractTupleField {
        out: LocalId,
        value: LocalId,
        index: usize,
        ty: CoreType,
        span: Span,
    },
}

/// A simple parameter binder (patterns are destructured into entry lets by
/// M3a, so M3b's arity analysis sees clean names). `local` is the Core local
/// the parameter's value lives in — body references resolve to it.
#[derive(Clone, Debug)]
pub struct CoreParam {
    pub name: String,
    pub local: LocalId,
    pub ty: CoreType,
    pub span: Span,
}

/// Core expressions. Every value-producing node carries its concrete type and
/// a span; evaluation order is explicit (see the module contract above).
#[derive(Clone, Debug)]
pub enum CoreExpr {
    Unit {
        ty: CoreType,
        span: Span,
    },
    /// Integer literal at a concrete width (range-checked by M2; M4 narrows).
    Int {
        value: i128,
        ty: CoreType,
        span: Span,
    },
    Char {
        value: u8,
        ty: CoreType,
        span: Span,
    },
    Bool {
        value: bool,
        ty: CoreType,
        span: Span,
    },
    /// Reference to static string data ([`CoreStatic::Str`], `rc = 0`).
    Str {
        static_id: StaticId,
        ty: CoreType,
        span: Span,
    },
    /// Local read (parameter, let temp, match binder).
    Var {
        local: LocalId,
        name: String,
        ty: CoreType,
        span: Span,
    },
    /// Global cell read (immutable value instance or mutable global). Reading
    /// a heap-typed cell yields an owned copy (RC per M3b).
    GlobalRead {
        global: GlobalId,
        ty: CoreType,
        span: Span,
    },
    /// Assignment to a top-level mutable global (`: unit`). The §3.3 fixed
    /// order — RHS evaluated first, old value released, new value stored — is
    /// completed by M3b's RC pass around this node.
    Assign {
        global: GlobalId,
        value: Box<CoreExpr>,
        ty: CoreType,
        span: Span,
    },
    /// `let` temp: the evaluation-order primitive (see the module contract).
    Let {
        local: LocalId,
        name: String,
        value: Box<CoreExpr>,
        body: Box<CoreExpr>,
        ty: CoreType,
        span: Span,
    },
    /// `e1; e2` (requires `e1 : unit` — M2 enforced); explicit in the IR.
    Sequence {
        lhs: Box<CoreExpr>,
        rhs: Box<CoreExpr>,
        ty: CoreType,
        span: Span,
    },
    If {
        cond: Box<CoreExpr>,
        then_branch: Box<CoreExpr>,
        else_branch: Box<CoreExpr>,
        ty: CoreType,
        span: Span,
    },
    /// Match lowered to explicit tests/bindings. The scrutinee always lives
    /// in a local (atomic scrutinees reference their existing local).
    Match {
        scrut: LocalId,
        arms: Vec<CoreArm>,
        ty: CoreType,
        span: Span,
    },
    /// Nullary constructor as a value: an immediate tag byte for an
    /// all-nullary ADT, or a reference to its static `rc = 0` block for a
    /// nullary constructor of a payload type (M4 decides from [`CoreAdt`]).
    CtorNullary {
        adt: AdtInstId,
        tag: u8,
        ty: CoreType,
        span: Span,
    },
    /// Constructor block: tag + packed fields (fields already evaluated —
    /// temps or inline atoms; M3b/M4 allocate with the instance layout).
    CtorConstruct {
        adt: AdtInstId,
        tag: u8,
        fields: Vec<CoreExpr>,
        ty: CoreType,
        span: Span,
    },
    /// Tuple block: packed fields, no tag.
    TupleConstruct {
        fields: Vec<CoreExpr>,
        ty: CoreType,
        span: Span,
    },
    /// Field projection of a value already in a local.
    Project {
        target: LocalId,
        kind: CoreProject,
        ty: CoreType,
        span: Span,
    },
    /// Application; arguments are temps or inline atoms in evaluation order.
    /// `tail` records the M3b tail-call analysis (brief §3.6): a marked call
    /// is emitted as an O(1) tail jump; marks never change evaluation order.
    App {
        callee: CoreCallee,
        args: Vec<CoreExpr>,
        tail: TailMark,
        ty: CoreType,
        span: Span,
    },
    /// Lambda (arity preserved: `params` is the full parameter list; M3b does
    /// closure conversion / lambda lifting / arity analysis). The body starts
    /// with the parameter-pattern destructuring lets.
    ///
    /// **M3b output invariant**: no [`CoreExpr::Lambda`] survives
    /// [`crate::closure::closure_convert`] — every lambda becomes a lifted
    /// direct function instance plus (for value uses) a
    /// [`CoreExpr::ClosureConstruct`].
    Lambda {
        params: Vec<CoreParam>,
        ret: CoreType,
        body: Box<CoreExpr>,
        ty: CoreType,
        span: Span,
    },
    /// Closure record construction (M3b closure conversion): allocates a
    /// block `header + code : u16 + captures packed` (brief §3.3) and yields
    /// its pointer. `code` is always a [`CoreFnShape::Closure`] stage wrapper
    /// whose [`CoreFnAbi::captures`] describes the expected capture layout;
    /// `captures` are the capture expressions in that order (evaluation
    /// order, left to right). The record owns one reference per capture
    /// (moved or retained here — the RC pass decides); the destructor plan
    /// releases them.
    ClosureConstruct {
        code: FnId,
        captures: Vec<CoreExpr>,
        ty: CoreType,
        span: Span,
    },
    /// RC operation (M3b RC pass): retain the value's block. A runtime
    /// no-op while `rc == 0` (static data) — the pass inserts these only for
    /// heap-typed values, where aliasing/storing creates a second owner.
    Retain {
        value: Box<CoreExpr>,
        ty: CoreType,
        span: Span,
    },
    /// RC operation (M3b RC pass): release one reference of the value's
    /// block — decrement; at zero the runtime threads the dead block onto the
    /// global worklist (its `rc` field as next pointer) and drains it
    /// iteratively using the type's [`DtorPlan`], never depth-recursing.
    /// A runtime no-op while `rc == 0`.
    Release {
        value: Box<CoreExpr>,
        ty: CoreType,
        span: Span,
    },
    /// Ownership-transfer marker (M3b RC pass): the value's reference moves
    /// into the enclosing consumer (constructor/closure field, call argument,
    /// return, let binding) — no runtime code; emission is transparent. It
    /// documents that the source local's scope-exit obligation was consumed
    /// (move-on-last-use: no retain was emitted, brief §3.3).
    Move {
        value: Box<CoreExpr>,
        ty: CoreType,
        span: Span,
    },
    /// Reference to a function instance as a value (M3b materialises a
    /// closure/reference).
    FuncRef {
        func: FnId,
        ty: CoreType,
        span: Span,
    },
    /// Reference to a builtin (namespace member or flat conversion) as a
    /// value.
    BuiltinRef {
        builtin: BuiltinId,
        ty: CoreType,
        span: Span,
    },
    /// Reference to an `extern` declaration as a value.
    ExternRef {
        extern_id: ExternId,
        ty: CoreType,
        span: Span,
    },
    /// Explicit conversion between concrete scalars (§3.1: total, no checks;
    /// widening per the source's signedness, narrowing truncates).
    Convert {
        from: CoreScalar,
        to: CoreScalar,
        value: Box<CoreExpr>,
        ty: CoreType,
        span: Span,
    },
    /// Boolean negation.
    Not {
        value: Box<CoreExpr>,
        ty: CoreType,
        span: Span,
    },
    /// Integer negation at a concrete width (wraps; `- min` → `min`).
    Neg {
        ty: CoreType,
        value: Box<CoreExpr>,
        span: Span,
    },
    /// Arithmetic / bitwise / shift at a concrete width (`ty` is the integer
    /// type). `/` and `mod`: M4 checks the divisor (zero → trap). Shifts:
    /// counts assumed in range (UB).
    Bin {
        op: CoreBinOp,
        ty: CoreType,
        lhs: Box<CoreExpr>,
        rhs: Box<CoreExpr>,
        span: Span,
    },
    /// Short-circuit `&&` / `||`: the RHS evaluates only when the LHS does not
    /// determine the result.
    ShortCircuit {
        op: CoreLogicOp,
        lhs: Box<CoreExpr>,
        rhs: Box<CoreExpr>,
        ty: CoreType,
        span: Span,
    },
    /// Structural equality (`cmp_ty` is the compared type — equality-safe,
    /// checked at instantiation and defensively here) / `<>` (`negated`).
    /// M3b/M4 lower to the structural equality plan (spine-iterative for
    /// lists, never depth-recursing).
    Eq {
        cmp_ty: CoreType,
        negated: bool,
        lhs: Box<CoreExpr>,
        rhs: Box<CoreExpr>,
        ty: CoreType,
        span: Span,
    },
    /// Ordering comparison on a concrete ordered domain.
    Ord {
        op: CoreOrdOp,
        domain: CoreOrdered,
        lhs: Box<CoreExpr>,
        rhs: Box<CoreExpr>,
        ty: CoreType,
        span: Span,
    },
}

impl CoreExpr {
    /// The concrete result type of this expression (every node carries one).
    pub fn ty(&self) -> &CoreType {
        match self {
            CoreExpr::Unit { ty, .. }
            | CoreExpr::Int { ty, .. }
            | CoreExpr::Char { ty, .. }
            | CoreExpr::Bool { ty, .. }
            | CoreExpr::Str { ty, .. }
            | CoreExpr::Var { ty, .. }
            | CoreExpr::GlobalRead { ty, .. }
            | CoreExpr::Assign { ty, .. }
            | CoreExpr::Let { ty, .. }
            | CoreExpr::Sequence { ty, .. }
            | CoreExpr::If { ty, .. }
            | CoreExpr::Match { ty, .. }
            | CoreExpr::CtorNullary { ty, .. }
            | CoreExpr::CtorConstruct { ty, .. }
            | CoreExpr::TupleConstruct { ty, .. }
            | CoreExpr::Project { ty, .. }
            | CoreExpr::App { ty, .. }
            | CoreExpr::Lambda { ty, .. }
            | CoreExpr::ClosureConstruct { ty, .. }
            | CoreExpr::Retain { ty, .. }
            | CoreExpr::Release { ty, .. }
            | CoreExpr::Move { ty, .. }
            | CoreExpr::FuncRef { ty, .. }
            | CoreExpr::BuiltinRef { ty, .. }
            | CoreExpr::ExternRef { ty, .. }
            | CoreExpr::Convert { ty, .. }
            | CoreExpr::Not { ty, .. }
            | CoreExpr::Neg { ty, .. }
            | CoreExpr::Bin { ty, .. }
            | CoreExpr::ShortCircuit { ty, .. }
            | CoreExpr::Eq { ty, .. }
            | CoreExpr::Ord { ty, .. } => ty,
        }
    }

    pub fn span(&self) -> Span {
        match self {
            CoreExpr::Unit { span, .. }
            | CoreExpr::Int { span, .. }
            | CoreExpr::Char { span, .. }
            | CoreExpr::Bool { span, .. }
            | CoreExpr::Str { span, .. }
            | CoreExpr::Var { span, .. }
            | CoreExpr::GlobalRead { span, .. }
            | CoreExpr::Assign { span, .. }
            | CoreExpr::Let { span, .. }
            | CoreExpr::Sequence { span, .. }
            | CoreExpr::If { span, .. }
            | CoreExpr::Match { span, .. }
            | CoreExpr::CtorNullary { span, .. }
            | CoreExpr::CtorConstruct { span, .. }
            | CoreExpr::TupleConstruct { span, .. }
            | CoreExpr::Project { span, .. }
            | CoreExpr::App { span, .. }
            | CoreExpr::Lambda { span, .. }
            | CoreExpr::ClosureConstruct { span, .. }
            | CoreExpr::Retain { span, .. }
            | CoreExpr::Release { span, .. }
            | CoreExpr::Move { span, .. }
            | CoreExpr::FuncRef { span, .. }
            | CoreExpr::BuiltinRef { span, .. }
            | CoreExpr::ExternRef { span, .. }
            | CoreExpr::Convert { span, .. }
            | CoreExpr::Not { span, .. }
            | CoreExpr::Neg { span, .. }
            | CoreExpr::Bin { span, .. }
            | CoreExpr::ShortCircuit { span, .. }
            | CoreExpr::Eq { span, .. }
            | CoreExpr::Ord { span, .. } => *span,
        }
    }
}

// ---------------------------------------------------------------------------
// Program-level tables
// ---------------------------------------------------------------------------

/// What a function instance is.
#[derive(Clone, Debug)]
pub enum CoreFnKind {
    /// Instance of a top-level binding.
    Top { top_id: u32 },
    /// Instance of a polymorphic local `let` (promoted to a named function).
    Local { slot: u32 },
    /// Lambda lifted by M3b closure conversion (`crate::closure`): shape
    /// [`CoreFnShape::Direct`], parameters `[free vars…] ++ [original params…]`
    /// (free vars keep their existing [`LocalId`]s — call sites pass their
    /// values as leading cells).
    Lifted { seq: u32 },
    /// Stage wrapper generated by M3b arity analysis: shape
    /// [`CoreFnShape::Closure`], parameters exactly `[env, x]` — the unary
    /// closure convention (§3.6). `seq` is the generation counter (labels).
    Wrapper { seq: u32 },
}

/// How a function instance is reached (M3b closure conversion; brief §3.6).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CoreFnShape {
    /// Ordinary n-ary function: called directly with its parameter cells
    /// (for lifted lambdas / local instances with free vars, the free-var
    /// values ride as leading cells — saturated uses allocate no closure).
    Direct,
    /// Stage wrapper reached only through a closure record: the parameter
    /// list is exactly `[env, x]` — the hidden env cell (the record pointer)
    /// first, then the single parameter. The callee owns the env reference
    /// and releases it like any parameter (or before its own tail jump).
    Closure,
}

/// One capture of a closure record (M3b closure conversion): the packed
/// layout entry of a [`CoreFnShape::Closure`] code function's record.
#[derive(Clone, Debug)]
pub struct CoreCapture {
    /// Source name of the captured value (diagnostics/debugging).
    pub name: String,
    /// Concrete type of the capture.
    pub ty: CoreType,
    /// The capture is a heap-block pointer (record-owned; the destructor
    /// releases it) — mirrors [`FieldLayout::is_pointer`].
    pub is_pointer: bool,
    /// Payload-relative byte offset: the record payload is
    /// `[code : u16][captures packed]`, so the first capture sits at +2
    /// (natural packed layout, no alignment padding — brief §3.3).
    pub offset: u16,
    /// Inline size in bytes (the [`FieldLayout::size`] convention: 0 unit /
    /// immediate, 1 byte-scalar, 2 pointers, 4 32-bit ints).
    pub size: u16,
}

/// Per-function-instance ABI facts for M4 (M3b output; the frame-padding /
/// layout interface of IMPLEMENTATION-PLAN M3 task 3 and brief §3.6).
///
/// M4 sizes each function's DE frame from these: parameter cells (`arity`
/// cells; the env cell included for [`CoreFnShape::Closure`]), tail-call
/// padding (`max_out_args` cells — the largest outgoing/tail-call argument
/// list, so tail args are written inside the current frame for O(1) tail
/// calls), and local/temp cells (`frame_cells` — an upper bound of the
/// distinct local binders; M4 may coalesce below it). `saves_hl` says whether
/// the function makes at least one non-tail call (a non-leaf saves HL on the
/// HL stack and restores it before returning).
///
/// **Finality**: [`crate::closure::closure_convert`] computes these; the RC
/// pass may add let temps and refreshes `frame_cells` (its other numbers are
/// unaffected — the RC pass adds no calls). The values are final after
/// [`crate::rc::rc_pass`].
#[derive(Clone, Debug)]
pub struct CoreFnAbi {
    /// Parameter-cell count (the hidden env cell included for
    /// [`CoreFnShape::Closure`]).
    pub arity: u16,
    /// Direct vs closure-record entry (see [`CoreFnShape`]).
    pub shape: CoreFnShape,
    /// Capture layout of the closure record this function is entered
    /// through (empty for [`CoreFnShape::Direct`] — a direct function has no
    /// record; its free vars ride as leading parameter cells). Offsets are
    /// payload-relative; `code : u16` occupies payload+0..1.
    pub captures: Vec<CoreCapture>,
    /// The function makes at least one non-tail call (HL link save needed).
    pub saves_hl: bool,
    /// Frame-padding requirement: the maximum outgoing/tail-call argument
    /// cell count over all call sites in the body (a 32-bit argument takes
    /// two cells; an indirect call adds the hidden env cell).
    pub max_out_args: u16,
    /// Upper bound of the distinct local binders (params + let binders +
    /// match-extraction outputs) the body references — the local frame/temp
    /// cell requirement, if computable (M4 may coalesce).
    pub frame_cells: u16,
}

impl CoreFnAbi {
    /// Placeholder ABI for a fresh direct instance (mono's output; M3b
    /// recomputes every field before the program leaves `closure_convert`).
    pub fn direct_placeholder(arity: usize) -> CoreFnAbi {
        CoreFnAbi {
            arity: arity as u16,
            shape: CoreFnShape::Direct,
            captures: vec![],
            saves_hl: false,
            max_out_args: 0,
            frame_cells: arity as u16,
        }
    }
}

/// A monomorphic function instance.
#[derive(Clone, Debug)]
pub struct CoreFn {
    pub id: FnId,
    /// Mangled label (see the module mangling table).
    pub label: String,
    /// Source name.
    pub name: String,
    pub kind: CoreFnKind,
    /// Simple binders (patterns destructured into the body's entry lets).
    pub params: Vec<CoreParam>,
    /// Concrete result type.
    pub ret: CoreType,
    /// Filled by the lowering worklist; always `Some` in a finished program.
    pub body: Option<Box<CoreExpr>>,
    /// The concrete instantiation arguments (scheme tyvars in declaration
    /// order) — empty for monomorphic bindings.
    pub type_args: Vec<CoreType>,
    /// Index of the owning top-level declaration (source order); for local
    /// instances, the enclosing declaration's index.
    pub decl_idx: usize,
    pub span: Span,
    /// M3b ABI / frame-padding metadata (module docs above; final after the
    /// RC pass).
    pub abi: CoreFnAbi,
}

/// A global cell: an immutable top-level value instance or a mutable global.
#[derive(Clone, Debug)]
pub struct CoreGlobal {
    pub id: GlobalId,
    /// Mangled label (BSS cell symbol).
    pub label: String,
    pub name: String,
    pub mutable: bool,
    pub ty: CoreType,
    /// Initialiser expression (closed under the instance substitution).
    pub init: Option<Box<CoreExpr>>,
    /// Owning top-level id (None for synthetic cells).
    pub top_id: Option<u32>,
    /// Source-order keys for [`CoreProgram::inits`].
    pub decl_idx: usize,
    pub seq: u32,
    pub span: Span,
}

/// Static data: string literals and nullary static blocks (`rc = 0`,
/// `DATA_S`).
#[derive(Clone, Debug)]
pub enum CoreStaticData {
    /// String literal bytes (payload after the 2-byte length field at emit).
    Str(Vec<u8>),
    /// Static block for a nullary constructor of a payload type: just the
    /// tag byte (brief §3.3 — one per nullary constructor).
    NullaryBlock { adt: AdtInstId, tag: u8 },
}

#[derive(Clone, Debug)]
pub struct CoreStatic {
    pub id: StaticId,
    pub label: String,
    pub data: CoreStaticData,
}

/// A builtin target: namespace member, flat conversion, or M5 internal
/// primitive (`__ml8_*` — reserved names available only to the stdlib
/// compilation, lowered/emitted as hand-written runtime helpers; see
/// [`crate::stdlib`] and the `emit/runtime.rs` primitive docs).
#[derive(Clone, Debug)]
pub struct CoreBuiltin {
    pub id: BuiltinId,
    /// Mangled label (`ml8_ns_{Ns}_{member}` / `ml8_builtin_{name}` /
    /// the primitive's own `__ml8_{name}`).
    pub label: String,
    /// Namespace member identity (None for a flat conversion / primitive).
    pub ns: Option<String>,
    pub member: Option<String>,
    /// Flat conversion endpoints (None for a namespace member / primitive).
    pub conv: Option<(CoreScalar, CoreScalar)>,
    /// M5 internal primitive (None of the three identities above; the
    /// label IS the runtime routine's name).
    pub primitive: bool,
    /// The concrete type first observed at a reference site (call sites carry
    /// their own argument/result types).
    pub ty: CoreType,
    pub span: Span,
}

/// An `extern` declaration (monomorphic, scalar-only — M2 enforced).
#[derive(Clone, Debug)]
pub struct CoreExtern {
    pub id: ExternId,
    pub label: String,
    pub name: String,
    /// Curried scalar chain (`u8 -> u16 -> unit` shape).
    pub ty: CoreType,
    pub span: Span,
}

/// One interned concrete type (id-indexed; mangles precomputed at intern
/// time so label building is memoised and DAG-safe).
#[derive(Clone, Debug)]
pub struct CoreTypeEntry {
    pub id: TypeId,
    pub ty: CoreType,
    /// Full mangling fragment (injective, identifier-safe). Beyond
    /// [`MANGLE_CAP`] characters the fragment becomes a bounded prefix plus
    /// `_d{fingerprint:016x}` — deep chain DAGs would otherwise mangle
    /// exponentially; the fingerprint keeps the fragment deterministic and
    /// (with overwhelming probability, 64-bit) collision-free.
    pub mangle: String,
    /// DAG-memoised structural fingerprint (the digest source above).
    pub fingerprint: u64,
}

/// How startup calls `main` (brief §3.2): directly when `main` is a function
/// instance, or through its global cell when `main` is an alias binding
/// (`let main = run` — a value holding the function).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CoreEntry {
    Func(FnId),
    Global(GlobalId),
}

// ---------------------------------------------------------------------------
// M3b RC/codegen plans (defined here as shared IR descriptors; computed and
// emitted by `crate::rc`)
// ---------------------------------------------------------------------------

/// Per-type destructor plan (M3b RC pass; brief §3.3 — release must not
/// recurse over structure depth).
///
/// The runtime protocol every plan plugs into: `release(ptr)` decrements the
/// block's `rc`; at zero the block is threaded onto the global worklist
/// **using the dead block's `rc` field as the next pointer**, and the drain
/// loop runs each block's destructor iteratively (never recursion over data
/// depth): the destructor releases the block's child pointer fields (each via
/// `release` — children land on the worklist), then returns the block itself
/// to the allocator.
#[derive(Clone, Debug)]
pub enum DtorPlan {
    /// Tag-dispatched ADT destructor: read the block's tag; for the matching
    /// constructor release exactly its pointer fields (field indices into
    /// [`CtorLayout::fields`], in packed order), then return the block to the
    /// allocator. Only the actual constructor's fields are touched.
    TagDispatch {
        /// Per constructor tag (declaration order): the payload field indices
        /// that are pointers. Empty for a nullary constructor.
        tag_fields: Vec<Vec<usize>>,
        /// Payload size written at allocation (informational for M4).
        payload_size: u16,
    },
    /// Single-spine list destructor (the loop optimisation, brief §3.3):
    /// iterate the spine — while the current block's tag is `cons_tag`,
    /// release its head fields, follow `tail_field` as the next block, and
    /// free each cell as it is passed. Never recurses per element: a
    /// 1000-node list frees in one O(n) loop.
    SpineLoop {
        cons_tag: u8,
        nil_tag: u8,
        /// Head field indices released at every cons cell (packed order).
        /// **Pre-filtered to the pointer fields only** (mirroring
        /// [`DtorPlan::TagDispatch`]): an inline head (`list i8`, a list of
        /// immediates) contributes nothing here, and the tail link never
        /// appears (it is followed, not released).
        head_fields: Vec<usize>,
        /// The tail field index followed as the next spine block.
        tail_field: usize,
        /// Payload size written at allocation (informational for M4).
        payload_size: u16,
    },
    /// Closure-record destructor: release the pointer captures (indices into
    /// the code function's [`CoreFnAbi::captures`]), then return the record
    /// to the allocator. Captures were retained (or moved) at construction;
    /// this is their single release point.
    Closure {
        /// Capture indices that are heap pointers.
        pointer_captures: Vec<usize>,
        /// Record payload size (code + packed captures).
        payload_size: u16,
    },
    /// Child-free heap shape (`string`, `bytes`, `file`): no pointer fields —
    /// the destructor only returns the block to the allocator. (`string` /
    /// `bytes` carry `length : u16` + bytes; `file` carries the 28-byte
    /// kernel struct handle — neither has pointers to release.)
    Leaf,
}

/// Structural equality plan for one [`CoreExpr::Eq`] comparison type (M3b RC
/// pass; brief §3.3 — list equality iterates the spine, never recursing per
/// element). Computed by [`crate::rc::eq_plan`]; the RC pass validates every
/// Eq node against it and records the plans in [`RcTables::eq_plans`].
///
/// Recursion here is **type-directed** (bounded by the static type depth),
/// never data-directed: the only data-shape recursion is the list spine,
/// which the [`EqPlan::ListSpine`] variant makes iterative.
#[derive(Clone, Debug)]
pub enum EqPlan {
    /// Immediate scalars (`i8..u32`, `char`, `bool`, `unit`): direct compare.
    Scalar,
    /// `string` / `bytes`: length equality, then an unsigned-byte content
    /// loop (iterative; no terminator).
    Seq,
    /// Tuple: per-field plans in packed order.
    Tuple(Vec<EqPlan>),
    /// ADT instance: tag dispatch; on equal tags, the matched constructor's
    /// per-field plans in packed order.
    Adt {
        inst: AdtInstId,
        /// Per constructor tag (declaration order): field plans.
        tag_fields: Vec<Vec<EqPlan>>,
    },
    /// List: simultaneous spine iteration — on equal `cons` tags compare the
    /// head fields with `elem` and follow both tails in the same loop; equal
    /// `nil` tags end true; mixed tags end false. Never recurses per element.
    ListSpine {
        inst: AdtInstId,
        nil_tag: u8,
        cons_tag: u8,
        /// Head-field plan (the element type's plan — itself spine-iterative
        /// for nested lists).
        elem: Box<EqPlan>,
    },
    /// The comparison re-enters the same ADT instance at this point (a
    /// self- or mutually-recursive shape such as `type tree = Leaf | Node of
    /// tree * i8`): the plan structure is finite because M4 emits one
    /// equality routine per such instance (`ml8_eq_{type_mangle}`) and the
    /// recursive field calls it. Runtime recursion depth equals the DATA
    /// depth — a documented limitation (bounded by the kernel stack, §3.4)
    /// for non-list shapes; list shapes are [`EqPlan::ListSpine`] and
    /// iterate.
    Recursive { inst: AdtInstId },
    /// A shape equality cannot be decided (function values, `file`): a static
    /// error upstream (equality-safety, brief §3.1) — the RC pass treats this
    /// as an internal invariant break.
    Impossible,
}

/// The M3b RC pass output tables carried on [`CoreProgram`] (final after
/// [`crate::rc::rc_pass`]; empty in [`crate::mono::lower_to_core`]'s output).
#[derive(Clone, Debug, Default)]
pub struct RcTables {
    /// Per-ADT-instance destructor plan (indexed by [`AdtInstId`]; `None`
    /// for an all-nullary *immediate* instance — a tag byte has no block and
    /// no RC, brief §3.3).
    pub adt_dtors: Vec<Option<DtorPlan>>,
    /// Per closure-code-function destructor plan (indexed by [`FnId`];
    /// `Some` exactly for the [`CoreFnShape::Closure`] stage wrappers — the
    /// records they are entered through).
    pub closure_dtors: Vec<Option<DtorPlan>>,
    /// `string` / `bytes` destructor: child-free (header + length + bytes —
    /// no pointer fields), so the destructor only returns the block to the
    /// allocator ([`DtorPlan::Leaf`]).
    pub seq_dtor: Option<DtorPlan>,
    /// `file` destructor: the 28-byte kernel struct handle has no ml8-owned
    /// pointer children ([`DtorPlan::Leaf`]).
    pub file_dtor: Option<DtorPlan>,
    /// One equality plan per [`CoreExpr::Eq`] node, in pre-order walk order
    /// of the final IR (function bodies then global initialisers, creation
    /// order) — M4 zips its own walk against this list (or recomputes via
    /// [`crate::rc::eq_plan`], the same pure function).
    pub eq_plans: Vec<EqPlan>,
    /// Whether a concrete type is heap-pointer-bearing (needs RC ops). The
    /// pure predicate lives in [`crate::rc::needs_rc`]; this table records
    /// the per-interned-type verdict (indexed by [`TypeId`]) so M4 never
    /// recomputes it.
    pub needs_rc: Vec<bool>,
}

/// A whole monomorphized program — the M3b input and the M4 layout/static/
/// label source.
#[derive(Clone, Debug)]
pub struct CoreProgram {
    /// Interned types, id-indexed (creation order).
    pub types: Vec<CoreTypeEntry>,
    /// Instantiated ADTs with layouts, inst-id-indexed (creation order).
    pub adts: Vec<CoreAdt>,
    /// Global cells, id-indexed (creation order).
    pub globals: Vec<CoreGlobal>,
    /// Static data, id-indexed (first-reference order).
    pub statics: Vec<CoreStatic>,
    /// Monomorphic function instances, id-indexed (creation order; bodies
    /// filled — `None` only for an in-progress lowering, which never escapes
    /// `lower_to_core`).
    pub functions: Vec<CoreFn>,
    /// Referenced builtin targets, id-indexed (first-reference order).
    pub builtins: Vec<CoreBuiltin>,
    /// Extern declarations, id-indexed (declaration order).
    pub externs: Vec<CoreExtern>,
    /// Startup initialiser order: global-cell ids, source order of the owning
    /// declaration, creation order within a declaration (functions emit code
    /// only; brief §3.5).
    pub inits: Vec<GlobalId>,
    /// The `main` instance to call at startup (`unit -> unit`).
    pub entry: Option<CoreEntry>,
    /// Non-fatal diagnostics carried through from M2 (redundant patterns…).
    pub warnings: Vec<crate::infer::Warning>,
    /// M3b RC/codegen tables (destructor plans, equality plans, RC verdicts).
    /// Empty in [`crate::mono::lower_to_core`]'s output; filled by
    /// [`crate::rc::rc_pass`] — final in the [`crate::compile_to_core`]
    /// product.
    pub rc: RcTables,
}

impl CoreProgram {
    /// Look up a function instance.
    pub fn fn_at(&self, id: FnId) -> &CoreFn {
        &self.functions[id as usize]
    }

    /// Look up a global cell.
    pub fn global_at(&self, id: GlobalId) -> &CoreGlobal {
        &self.globals[id as usize]
    }

    /// Look up an instantiated ADT.
    pub fn adt_at(&self, id: AdtInstId) -> &CoreAdt {
        &self.adts[id as usize]
    }

    /// Look up static data.
    pub fn static_at(&self, id: StaticId) -> &CoreStatic {
        &self.statics[id as usize]
    }

    /// Look up a builtin target.
    pub fn builtin_at(&self, id: BuiltinId) -> &CoreBuiltin {
        &self.builtins[id as usize]
    }

    /// Look up an interned type entry.
    pub fn type_at(&self, id: TypeId) -> &CoreTypeEntry {
        &self.types[id as usize]
    }
}
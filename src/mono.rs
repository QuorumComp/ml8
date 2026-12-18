//! Monomorphization + lowering: [`crate::infer::TypedProgram`] →
//! [`crate::core::CoreProgram`] (M3a — IMPLEMENTATION-PLAN M3 tasks 1–2,
//! DESIGN-BRIEF §3.5/§3.7).
//!
//! # Algorithm
//!
//! 1. **Declaration walk (source order)**: register top-level binding info
//!    (scheme, function-form classification), pre-register `extern`s, and
//!    emit the unconditional roots: every `let mutable` global and every
//!    monomorphic non-function value binding becomes a global cell whose
//!    initialiser is queued (brief §3.5 — top-level initialisers/globals are
//!    evaluated in source order; function definitions emit code only).
//! 2. **Entry**: `main`'s instance is created by matching its scheme against
//!    `unit -> unit` (M2 already enforced the shape) — a function instance
//!    when `main` is syntactically a function, otherwise a global cell
//!    (an alias binding such as `let main = run`).
//! 3. **Worklist (FIFO)**: function bodies and global initialisers are
//!    lowered from a queue, so call chains between top-level functions never
//!    stack-overflow (depth per item = its own AST nesting, ≤ 256 — the
//!    ratified budget). Records are created before bodies are lowered, so
//!    recursion and mutual recursion reference stable ids/labels.
//! 4. **Instantiation on reach**: a reference to a polymorphic (or function-
//!    form) top-level binding matches the use-site type against the binding's
//!    scheme, yielding concrete type arguments; the instance key is
//!    `(definition, concrete type args)` — **instances are shared across call
//!    sites** of the same key and **unused instances are never emitted**.
//!    Local polymorphic `let`s get the same treatment per slot: the rest of
//!    the scope is scanned for uses, one local instance per distinct concrete
//!    type (function-form → a named record `ml8_loc_…`; value-form → a hoisted
//!    temp at the binding position); zero-use polymorphic locals emit nothing.
//! 5. **Lowering**: expressions desugar per the [`crate::core`] contract —
//!    annotations dropped, `|>` applied, list literals → cons/nil cells,
//!    matches → explicit tag/field tests + bindings, parameter patterns
//!    destructured into entry lets, operators/conversions made concrete,
//!    multi-operand positions evaluated through explicit let-temp chains.
//!
//! # Constraint enforcement (brief §3.1; the M2→M3 handoff)
//!
//! Equality-safe / ordered constraints are enforced at every instantiation:
//! - [`crate::types::Scheme::constraints`] on the scheme being instantiated
//!   are checked against the concrete argument types;
//! - [`crate::infer::ResidualConstraint`] entries (the M2 leftovers) are
//!   checked whenever their variable is concretised by an instantiation —
//!   the residual's own span is the diagnostic span;
//! - [`crate::core::is_eq_safe`] / [`crate::core::is_ordered`] are re-checked
//!   defensively where `=`/`<>`/`< <= > >=` are lowered (a violation there is
//!   an internal invariant break, reported with the node's span).
//!
//! A variable that M2 left free *and* unconstrained (an escaping witness —
//! e.g. `List.nth [] 0` matched without pinning the element type) is
//! concretised by a deterministic default: `i8` when an Ordered constraint is
//! recorded on it, `unit` otherwise — both satisfy every recorded constraint,
//! which is verified at default time. The default is memoised per variable,
//! so one program lowers identically every run.
//!
//! # Monomorphization decisions (recorded)
//!
//! - **Function-form vs value binding**: a top-level/local binding is
//!   *function-form* when it has parameters or its RHS is syntactically a
//!   `fun` (let-rec members always are — M2 enforces). Function-form
//!   bindings emit code when reached (never a startup initialiser); every
//!   other binding is a *value*: monomorphic ones are unconditional roots
//!   (their initialiser runs in source order even when unused), polymorphic
//!   ones emit one global-cell instance per concrete type actually used.
//! - **Consequence (plan M3 design notes, brief §3.5)**: an effectful
//!   polymorphic top-level initialiser is **not a guaranteed feature** —
//!   whether its effects run depends on which instances get emitted. The
//!   same caveat applies to zero-use polymorphic local `let`s (omitted).
//! - **Mangling** (deterministic, identifier-safe `[A-Za-z0-9_]` — the
//!   ASMotor symbol charset; `_` in source identifiers escapes to `__`, and
//!   user ADT types carry a `u_` prefix, so labels are injective across
//!   instances and user names). Full table in [`crate::core`]. Beyond
//!   [`crate::core::MANGLE_CAP`] characters a type fragment becomes a bounded
//!   prefix + 64-bit structural fingerprint digest (deep chain DAGs would
//!   otherwise mangle exponentially); instance *keys* use exact interned type
//!   ids, never fragments, so sharing is unaffected.
//! - **Namespace members are builtin targets** (§3.7, M3 design notes):
//!   `List.map` / `raw.peek8` / … lower to `CoreCallee::Builtin` with the
//!   monomorphic label `ml8_ns_{Ns}_{member}`; the concrete instantiation
//!   travels in the call site's argument/result types. **M5 handoff**: the
//!   ml8-source stdlib must provide definitions under exactly these labels
//!   (until then the runtime/hand-written stubs own them). Flat conversions
//!   applied to an argument lower to concrete [`crate::core::CoreExpr::Convert`]
//!   nodes (M4 lowers them as primitives); a conversion used as a bare value
//!   becomes `ml8_builtin_{name}`.
//! - **Arity is preserved**: applications keep their typed argument list
//!   (saturated n-ary calls stay n-ary; partial applications stay partial);
//!   M3b's arity analysis decides direct n-ary calls vs wrapper closures.
//!   Tail positions, frame padding and closure conversion are M3b's; M3a
//!   pins only evaluation order and shapes. Every [`CoreExpr::App`] this pass
//!   emits carries the placeholder [`TailMark::NonTail`] and every
//!   [`CoreFn`] the placeholder ABI — [`crate::closure::closure_convert`]
//!   recomputes both over the whole program.
//! - **Determinism**: every table is a `Vec` in creation/walk order; hash
//!   maps are lookup-only; the worklist is FIFO; ids are sequential. The same
//!   input lowers to a byte-identical [`CoreProgram`] (Debug-comparable).
//!
//! # Stack discipline (F4 — corrected)
//!
//! Lowering recurses once per SOURCE AST nesting level (≤ 256, the M1 guard)
//! and once per type-DAG level; it runs on a scoped 32 MiB worker (the same
//! pattern and constant as [`crate::infer::typecheck_program`]). The source
//! bound does NOT bound the Core output: a flat list literal lowers to a
//! right-nested cons chain whose depth equals the item count — `lower_list`
//! builds it iteratively (this pass never recurses into the chain), but the
//! downstream M3b passes must handle chain depth iteratively, and they
//! enforce [`crate::core::CORE_DEPTH_LIMIT`] up front as a positioned
//! backstop. Deep-chain programs therefore reach mono fine and are rejected
//! (cleanly) past the limit.

use std::collections::{HashMap, VecDeque};
use std::sync::Arc;

use crate::ast::{BinOp as ABinOp, UnaryOp};
use crate::core::{
    AdtInstId, BuiltinId, CoreAdt, CoreArm, CoreBind, CoreBinOp, CoreBuiltin, CoreCallee,
    CoreEntry, CoreError, CoreExpr, CoreExtern, CoreFn, CoreFnAbi, CoreFnKind, CoreGlobal,
    CoreLogicOp, CoreOrdered, CoreOrdOp, CoreParam, CoreProgram, CoreProject, CoreScalar,
    CoreStatic, CoreStaticData, CoreStep, CoreType, CoreTypeEntry, CtorLayout, ExternId, FnId,
    GlobalId, IntTy, LocalId, MANGLE_CAP, MAX_PAYLOAD_SIZE, RcTables, StaticId, TailMark, TypeId,
    describe_type, field_layouts, is_eq_safe, is_ordered, static_field_shape,
};
use crate::infer::{
    Callee, RefTarget, TypedArm, TypedBinding, TypedDecl, TypedE, TypedExpr, TypedIf, TypedPat,
    TypedProgram, TPat, TYPECHECK_STACK_SIZE,
};
use crate::span::Span;
use crate::types::{AdtDef, ConstraintKind, CtorInfo, Prim, RefKind, Scheme, SchField, UType};

// ---------------------------------------------------------------------------
// Mangling helpers (pure)
// ---------------------------------------------------------------------------

/// Escape an identifier fragment for mangling: `_` → `__` (source identifiers
/// are ASCII, so the escape is unambiguous and keeps mangled labels inside
/// the ASMotor symbol charset `[A-Za-z0-9_]`).
fn esc(name: &str) -> String {
    name.replace('_', "__")
}

/// Constructor-name fragment for static labels: the surface operators `[]`
/// and `::` mangle to `nil`/`cons`; everything else is escaped.
fn ctor_mangle(name: &str) -> String {
    match name {
        "[]" => "nil".to_string(),
        "::" => "cons".to_string(),
        other => esc(other),
    }
}

/// Parse a flat prelude conversion name (§3.1: the 30 ordered integer pairs
/// plus `char_to_u8`/`u8_to_char`) into its concrete endpoints.
fn parse_conversion(name: &str) -> Option<(CoreScalar, CoreScalar)> {
    let int = |s: &str| -> Option<IntTy> {
        Some(match s {
            "i8" => IntTy::I8,
            "i16" => IntTy::I16,
            "i32" => IntTy::I32,
            "u8" => IntTy::U8,
            "u16" => IntTy::U16,
            "u32" => IntTy::U32,
            _ => return None,
        })
    };
    if name == "char_to_u8" {
        return Some((CoreScalar::Char, CoreScalar::Int(IntTy::U8)));
    }
    if name == "u8_to_char" {
        return Some((CoreScalar::Int(IntTy::U8), CoreScalar::Char));
    }
    let (s, d) = name.split_once("_to_")?;
    let src = int(s)?;
    let dst = int(d)?;
    Some((CoreScalar::Int(src), CoreScalar::Int(dst)))
}

/// Deterministic FNV-1a (64-bit) — the fingerprint source for bounded mangles.
struct Fnv(u64);

impl Fnv {
    fn new() -> Fnv {
        Fnv(0xcbf2_9ce4_8422_2325)
    }
    fn byte(&mut self, b: u8) {
        self.0 ^= b as u64;
        self.0 = self.0.wrapping_mul(0x100_0000_01b3);
    }
    fn u64le(&mut self, v: u64) {
        for i in 0..8 {
            self.byte(((v >> (i * 8)) & 0xff) as u8);
        }
    }
    fn finish(self) -> u64 {
        self.0
    }
}

// ---------------------------------------------------------------------------
// The type interner
// ---------------------------------------------------------------------------

// Fixed ids for the primitive shapes (stable across runs; structural ids
// start after them).
const PRIM_I8: TypeId = 0;
const PRIM_I16: TypeId = 1;
const PRIM_I32: TypeId = 2;
const PRIM_U8: TypeId = 3;
const PRIM_U16: TypeId = 4;
const PRIM_U32: TypeId = 5;
const PRIM_CHAR: TypeId = 6;
const PRIM_BOOL: TypeId = 7;
const PRIM_UNIT: TypeId = 8;
const PRIM_STRING: TypeId = 9;
const PRIM_BYTES: TypeId = 10;
const PRIM_FILE: TypeId = 11;

fn prim_core(p: Prim) -> CoreType {
    match p {
        Prim::I8 => CoreType::Int(IntTy::I8),
        Prim::I16 => CoreType::Int(IntTy::I16),
        Prim::I32 => CoreType::Int(IntTy::I32),
        Prim::U8 => CoreType::Int(IntTy::U8),
        Prim::U16 => CoreType::Int(IntTy::U16),
        Prim::U32 => CoreType::Int(IntTy::U32),
        Prim::Char => CoreType::Char,
        Prim::Bool => CoreType::Bool,
        Prim::Unit => CoreType::Unit,
        Prim::String => CoreType::String,
        Prim::Bytes => CoreType::Bytes,
        Prim::File => CoreType::File,
    }
}

fn prim_id(ty: &CoreType) -> Option<TypeId> {
    match ty {
        CoreType::Int(IntTy::I8) => Some(PRIM_I8),
        CoreType::Int(IntTy::I16) => Some(PRIM_I16),
        CoreType::Int(IntTy::I32) => Some(PRIM_I32),
        CoreType::Int(IntTy::U8) => Some(PRIM_U8),
        CoreType::Int(IntTy::U16) => Some(PRIM_U16),
        CoreType::Int(IntTy::U32) => Some(PRIM_U32),
        CoreType::Char => Some(PRIM_CHAR),
        CoreType::Bool => Some(PRIM_BOOL),
        CoreType::Unit => Some(PRIM_UNIT),
        CoreType::String => Some(PRIM_STRING),
        CoreType::Bytes => Some(PRIM_BYTES),
        CoreType::File => Some(PRIM_FILE),
        _ => None,
    }
}

/// Structural interner: pointer identity = structural identity. Children are
/// interned bottom-up, so a node's key is `(kind, adt def ptr, child type
/// ids)` — two structurally equal nodes always collide on the key and share
/// one canonical entry (the M2 closed-node-cache discipline, one level down:
/// deep chain DAGs are interned in O(distinct nodes), never O(expanded)).
struct Interner {
    entries: Vec<CoreTypeEntry>,
    by_key: HashMap<(u8, usize, Vec<TypeId>), TypeId>,
    ptr_id: HashMap<usize, TypeId>,
}

fn node_ptr(ty: &CoreType) -> Option<usize> {
    match ty {
        CoreType::Adt(_, args) => Some(Arc::as_ptr(args) as *const u8 as usize),
        CoreType::Tuple(items) => Some(Arc::as_ptr(items) as *const u8 as usize),
        CoreType::Fun(f) => Some(Arc::as_ptr(f) as *const u8 as usize),
        _ => None,
    }
}

impl Interner {
    fn new() -> Interner {
        let mut entries = Vec::with_capacity(12);
        for p in [
            Prim::I8,
            Prim::I16,
            Prim::I32,
            Prim::U8,
            Prim::U16,
            Prim::U32,
            Prim::Char,
            Prim::Bool,
            Prim::Unit,
            Prim::String,
            Prim::Bytes,
            Prim::File,
        ] {
            let ty = prim_core(p);
            let mut h = Fnv::new();
            h.byte(match p {
                Prim::I8 => 0,
                Prim::I16 => 1,
                Prim::I32 => 2,
                Prim::U8 => 3,
                Prim::U16 => 4,
                Prim::U32 => 5,
                Prim::Char => 6,
                Prim::Bool => 7,
                Prim::Unit => 8,
                Prim::String => 9,
                Prim::Bytes => 10,
                Prim::File => 11,
            });
            let fp = h.finish();
            let mangle = ty.simple_name();
            entries.push(CoreTypeEntry {
                id: entries.len() as TypeId,
                ty,
                mangle,
                fingerprint: fp,
            });
        }
        debug_assert_eq!(entries.len() as TypeId, PRIM_FILE + 1);
        Interner { entries, by_key: HashMap::new(), ptr_id: HashMap::new() }
    }

    /// Intern one concrete type. Children MUST already be interned (the
    /// conversion walks bottom-up). Returns the canonical type (children
    /// Arc-shared — never a deep clone).
    fn intern(&mut self, ty: CoreType) -> CoreType {
        if prim_id(&ty).is_some() {
            return ty;
        }
        let (kind, adt_ptr, child_ids, head, child_fps) = match &ty {
            CoreType::Adt(def, args) => {
                let ids: Vec<TypeId> = args.iter().map(|a| self.id_of(a)).collect();
                let fps: Vec<u64> = ids.iter().map(|&i| self.entries[i as usize].fingerprint).collect();
                let head = if def.builtin {
                    def.name.clone()
                } else {
                    format!("u_{}", esc(&def.name))
                };
                (0u8, Arc::as_ptr(def) as *const u8 as usize, ids, head, fps)
            }
            CoreType::Tuple(items) => {
                let ids: Vec<TypeId> = items.iter().map(|a| self.id_of(a)).collect();
                let fps: Vec<u64> = ids.iter().map(|&i| self.entries[i as usize].fingerprint).collect();
                (1u8, 0usize, ids, "tuple".to_string(), fps)
            }
            CoreType::Fun(f) => {
                let a = self.id_of(&f.arg);
                let r = self.id_of(&f.res);
                (2u8, 0usize, vec![a, r], "fun".to_string(),
                 vec![self.entries[a as usize].fingerprint, self.entries[r as usize].fingerprint])
            }
            _ => unreachable!("primitives returned above"),
        };
        let key = (kind, adt_ptr, child_ids.clone());
        if let Some(&id) = self.by_key.get(&key) {
            return self.entries[id as usize].ty.clone();
        }
        // Fingerprint (DAG-memoised: children's fingerprints are O(1)
        // lookups). Seeded DETERMINISTICALLY — never by pointer addresses
        // (which vary across runs): an ADT contributes its head fragment,
        // derived from its globally-unique name.
        let mut h = Fnv::new();
        h.byte(kind);
        for b in head.as_bytes() {
            h.byte(*b);
        }
        h.byte(0xff);
        for &fp in &child_fps {
            h.u64le(fp);
        }
        let fp = h.finish();
        // Mangle: full structural fragment when it fits the cap, else a
        // bounded prefix + fingerprint digest (child fragments are already
        // bounded, so building the candidate is O(children × cap) — never
        // exponential, even on chain DAGs).
        let candidate = if child_ids.is_empty() {
            head.clone()
        } else {
            let mut s = head.clone();
            for &cid in &child_ids {
                s.push('_');
                s.push_str(&self.entries[cid as usize].mangle);
            }
            s
        };
        let mangle = if candidate.len() <= MANGLE_CAP {
            candidate
        } else {
            let cut = candidate.char_indices().nth(48).map(|(i, _)| i).unwrap_or(candidate.len());
            format!("{}_d{:016x}", &candidate[..cut], fp)
        };
        let id = self.entries.len() as TypeId;
        if let Some(ptr) = node_ptr(&ty) {
            self.ptr_id.insert(ptr, id);
        }
        self.entries.push(CoreTypeEntry { id, ty: ty.clone(), mangle, fingerprint: fp });
        self.by_key.insert(key, id);
        ty
    }

    /// The interned id of a type (must have passed through [`Interner::intern`]).
    fn id_of(&self, ty: &CoreType) -> TypeId {
        if let Some(id) = prim_id(ty) {
            return id;
        }
        let ptr = node_ptr(ty).expect("structural type has a node pointer");
        *self.ptr_id.get(&ptr).expect("type not interned")
    }

    /// The mangled fragment of a type.
    fn mangle_of(&self, ty: &CoreType) -> String {
        self.entries[self.id_of(ty) as usize].mangle.clone()
    }
}

// ---------------------------------------------------------------------------
// Lowering context
// ---------------------------------------------------------------------------

/// A pending let-temp (operand evaluation made explicit).
struct PendingLet {
    local: LocalId,
    name: String,
    value: CoreExpr,
    span: Span,
}

/// Fold pending lets around a body: the FIRST pending let is outermost, so
/// evaluation proceeds in collection (source left-to-right) order. Every Let
/// in the chain carries the body's type (a let evaluates to its body's value).
fn wrap_lets(lets: Vec<PendingLet>, body: CoreExpr, ty: CoreType) -> CoreExpr {
    let mut acc = body;
    for p in lets.into_iter().rev() {
        acc = CoreExpr::Let {
            local: p.local,
            name: p.name,
            value: Box::new(p.value),
            body: Box::new(acc),
            ty: ty.clone(),
            span: p.span,
        };
    }
    acc
}

/// Where a monomorphized instance landed.
#[derive(Clone, Copy, Debug)]
enum InstRef {
    /// A top-level function instance.
    TopFn(FnId),
    /// A top-level value instance (global cell).
    TopValue(GlobalId),
    /// A local function instance (named record).
    LocFn(FnId),
    /// A local value instance (hoisted temp local).
    LocValue(LocalId),
}

/// Per-top-binding facts collected in the declaration walk.
#[derive(Clone)]
struct TopInfo<'p> {
    id: u32,
    name: String,
    kind: RefKind,
    decl_idx: usize,
    /// Function-form: parameters or a syntactic `fun` RHS (let-rec members
    /// always are — M2 enforces). Function-form bindings emit code when
    /// reached; every other binding is a value.
    form_is_function: bool,
    scheme: Scheme,
    binding: Option<&'p TypedBinding>,
    span: Span,
}

/// What a local slot resolves to while lowering a body.
#[derive(Clone)]
enum SlotInfo {
    /// A monomorphic binding (or a parameter/binder): one local.
    Mono { local: LocalId, name: String },
    /// A polymorphic local `let`: instances keyed by concrete arg ids.
    /// `binding` is the owning binding (`Rc` — cheap to carry through the
    /// cloned-slot reads): instance creation needs the RHS/parameter shape,
    /// and the re-entrant prescan registration (F2) creates late-concretised
    /// instances for enclosing poly slots while an instance initializer
    /// lowers under an extended sigma.
    Poly {
        scheme: Scheme,
        instances: HashMap<Vec<TypeId>, InstRef>,
        name: String,
        binding: std::rc::Rc<TypedBinding>,
    },
}

struct LowerEnv {
    slots: HashMap<u32, SlotInfo>,
    undo: Vec<(u32, Option<SlotInfo>)>,
}

impl LowerEnv {
    fn new() -> LowerEnv {
        LowerEnv { slots: HashMap::new(), undo: vec![] }
    }
    fn mark(&self) -> usize {
        self.undo.len()
    }
    fn bind(&mut self, slot: u32, info: SlotInfo) {
        let old = self.slots.insert(slot, info);
        self.undo.push((slot, old));
    }
    fn rollback(&mut self, mark: usize) {
        while self.undo.len() > mark {
            let (slot, old) = self.undo.pop().expect("undo log balanced");
            match old {
                Some(o) => {
                    self.slots.insert(slot, o);
                }
                None => {
                    self.slots.remove(&slot);
                }
            }
        }
    }
    fn get(&self, slot: u32) -> Result<SlotInfo, CoreError> {
        self.slots.get(&slot).cloned().ok_or_else(|| {
            CoreError::new(Span::default(), format!("internal: local slot {slot} referenced unbound"))
        })
    }
    /// Every bound polymorphic slot except `skip`, in deterministic slot-id
    /// order (HashMap iteration must never leak into output order).
    fn poly_slots(&self, skip: u32) -> Vec<(u32, Scheme, String, std::rc::Rc<TypedBinding>)> {
        let mut out: Vec<(u32, Scheme, String, std::rc::Rc<TypedBinding>)> = self
            .slots
            .iter()
            .filter(|(k, _)| **k != skip)
            .filter_map(|(k, v)| match v {
                SlotInfo::Poly { scheme, name, binding, .. } => {
                    Some((*k, scheme.clone(), name.clone(), binding.clone()))
                }
                _ => None,
            })
            .collect();
        out.sort_by_key(|(k, _, _, _)| *k);
        out
    }
    /// Remove a poly slot's instance map (so `env` can be passed to the
    /// recursive instance creation without a borrow conflict); put it back
    /// with [`LowerEnv::put_poly_instances`].
    fn take_poly_instances(&mut self, slot: u32) -> Option<HashMap<Vec<TypeId>, InstRef>> {
        match self.slots.get_mut(&slot) {
            Some(SlotInfo::Poly { instances, .. }) => Some(std::mem::take(instances)),
            _ => None,
        }
    }
    fn put_poly_instances(&mut self, slot: u32, map: HashMap<Vec<TypeId>, InstRef>) {
        if let Some(SlotInfo::Poly { instances, .. }) = self.slots.get_mut(&slot) {
            *instances = map;
        }
    }
}

/// A queued body/initialiser lowering (FIFO — call chains stay flat).
enum WorkItem {
    FnBody(FnId),
    GlobalInit(GlobalId),
}

type Sigma = HashMap<u32, CoreType>;

pub struct MonoCtx<'p> {
    prog: &'p TypedProgram,
    interner: Interner,
    // -- output tables (creation order; ids are indices) -------------------
    pub functions: Vec<CoreFn>,
    pub globals: Vec<CoreGlobal>,
    pub statics: Vec<CoreStatic>,
    pub builtins: Vec<CoreBuiltin>,
    pub externs: Vec<CoreExtern>,
    pub adts: Vec<CoreAdt>,
    // -- registries (lookup only; never iterated for output) ---------------
    top_info: Vec<Option<TopInfo<'p>>>,
    fn_by_key: HashMap<(u32, Vec<TypeId>), FnId>,
    global_by_key: HashMap<(u32, Vec<TypeId>), GlobalId>,
    adt_by_key: HashMap<(usize, Vec<TypeId>), AdtInstId>,
    static_by_str: HashMap<Vec<u8>, StaticId>,
    static_by_nullary: HashMap<(AdtInstId, u8), StaticId>,
    builtin_by_label: HashMap<String, BuiltinId>,
    extern_by_top: HashMap<u32, ExternId>,
    /// Monomorphic top-level globals created during the declaration walk.
    mono_globals: HashMap<u32, GlobalId>,
    // -- constraints --------------------------------------------------------
    residuals: &'p [crate::infer::ResidualConstraint],
    // -- per-instance state --------------------------------------------------
    sigma: Sigma,
    escaped: HashMap<u32, CoreType>,
    fn_sigma: HashMap<FnId, Sigma>,
    global_sigma: HashMap<GlobalId, Sigma>,
    // -- queues / counters ----------------------------------------------------
    worklist: VecDeque<WorkItem>,
    next_local: LocalId,
    next_seq: u32,
    next_loc_label: u32,
    /// Declaration index of the body currently being lowered (local
    /// instances record it for ordering/debug).
    cur_decl_idx: usize,
    entry: Option<CoreEntry>,
}

impl<'p> MonoCtx<'p> {
    fn new(prog: &'p TypedProgram) -> MonoCtx<'p> {
        let top_info = vec![None; prog.top_values.len()];
        MonoCtx {
            prog,
            interner: Interner::new(),
            functions: vec![],
            globals: vec![],
            statics: vec![],
            builtins: vec![],
            externs: vec![],
            adts: vec![],
            top_info,
            fn_by_key: HashMap::new(),
            global_by_key: HashMap::new(),
            adt_by_key: HashMap::new(),
            static_by_str: HashMap::new(),
            static_by_nullary: HashMap::new(),
            builtin_by_label: HashMap::new(),
            extern_by_top: HashMap::new(),
            mono_globals: HashMap::new(),
            residuals: &prog.residual_constraints,
            sigma: Sigma::new(),
            escaped: HashMap::new(),
            fn_sigma: HashMap::new(),
            global_sigma: HashMap::new(),
            worklist: VecDeque::new(),
            next_local: 0,
            next_seq: 0,
            next_loc_label: 0,
            cur_decl_idx: 0,
            entry: None,
        }
    }

    // -- small helpers ---------------------------------------------------------

    fn fresh_local(&mut self, name: &str) -> LocalId {
        let id = self.next_local;
        self.next_local += 1;
        let _ = name;
        id
    }

    fn residuals_for(&self, var: u32) -> Vec<(ConstraintKind, Span)> {
        self.residuals
            .iter()
            .filter(|r| r.var == var)
            .map(|r| (r.kind, r.span))
            .collect()
    }

    /// Check one constraint kind against a concrete type (messages mirror
    /// M2's wording so the diagnostics are recognisably the same class).
    fn check_kind(
        &self,
        kind: ConstraintKind,
        ty: &CoreType,
        span: Span,
        what: &str,
    ) -> Result<(), CoreError> {
        match kind {
            ConstraintKind::EqSafe => {
                if is_eq_safe(ty) {
                    Ok(())
                } else {
                    Err(CoreError::new(
                        span,
                        format!(
                            "monomorphizing `{what}`: this comparison requires an equality-safe type, but `{}` contains a function value or the opaque `file` handle",
                            describe_type(ty)
                        ),
                    ))
                }
            }
            ConstraintKind::Ordered => {
                if is_ordered(ty) {
                    Ok(())
                } else {
                    Err(CoreError::new(
                        span,
                        format!(
                            "monomorphizing `{what}`: this comparison requires an ordered type (integer, `char` or `string`), but `{}` is not",
                            describe_type(ty)
                        ),
                    ))
                }
            }
        }
    }

    /// Enforce every constraint recorded on the scheme's quantified variables
    /// (scheme constraints + M2 residual leftovers) against the concrete
    /// instantiation arguments.
    fn check_instantiation(
        &self,
        scheme: &Scheme,
        args: &[CoreType],
        name: &str,
        fallback_span: Span,
    ) -> Result<(), CoreError> {
        for (q, kind) in &scheme.constraints {
            if let Some(pos) = scheme.quantified.iter().position(|&v| v == *q) {
                let span = self
                    .residuals
                    .iter()
                    .find(|r| r.var == *q)
                    .map(|r| r.span)
                    .unwrap_or(fallback_span);
                self.check_kind(*kind, &args[pos], span, name)?;
            }
        }
        for r in self.residuals {
            if let Some(pos) = scheme.quantified.iter().position(|&v| v == r.var) {
                self.check_kind(r.kind, &args[pos], r.span, name)?;
            }
        }
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// Public entry point
// ---------------------------------------------------------------------------

/// Monomorphize + lower a typechecked program into the monomorphic Core IR.
///
/// The first error wins (the pipeline's report-first-error policy); the
/// result carries M2's non-fatal warnings through. Runs on a scoped 32 MiB
/// worker — its own recursion is bounded by the source AST budget (≤ 256);
/// flat list literals lower to deep Core chains BUILT ITERATIVELY (module
/// docs, "Stack discipline") — the same pattern as
/// [`crate::infer::typecheck_program`].
pub fn lower_to_core(prog: &TypedProgram) -> Result<CoreProgram, CoreError> {
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(TYPECHECK_STACK_SIZE)
            .spawn_scoped(s, move || lower_inner(prog))
            .expect("spawn ml8 monomorphization thread")
            .join()
            .unwrap_or_else(|payload| std::panic::resume_unwind(payload))
    })
}

fn lower_inner(prog: &TypedProgram) -> Result<CoreProgram, CoreError> {
    let mut ctx = MonoCtx::new(prog);
    ctx.walk_decls()?;
    ctx.create_entry()?;
    ctx.drain_worklist()?;
    ctx.finish()
}

// ---------------------------------------------------------------------------
// Declaration walk + roots
// ---------------------------------------------------------------------------

/// Function-form classification (module docs, "Monomorphization decisions"):
/// parameters or a syntactic `fun` RHS. Let-rec members always qualify (M2
/// enforces lambda/parameter-abbreviation RHS).
fn function_form(b: &TypedBinding) -> bool {
    !b.params.is_empty() || matches!(b.rhs.node, TypedExpr::Fun { .. })
}

impl<'p> MonoCtx<'p> {
    fn walk_decls(&mut self) -> Result<(), CoreError> {
        for (idx, decl) in self.prog.decls.iter().enumerate() {
            match decl {
                TypedDecl::Let { b, id } => {
                    let tv = &self.prog.top_values[*id as usize];
                    let form = function_form(b);
                    self.top_info[*id as usize] = Some(TopInfo {
                        id: *id,
                        name: tv.name.clone(),
                        kind: tv.kind,
                        decl_idx: idx,
                        form_is_function: form,
                        scheme: tv.scheme.clone(),
                        binding: Some(b),
                        span: tv.span,
                    });
                    // Roots: mutable globals and monomorphic non-function
                    // values are unconditional (brief §3.5 — initialisers run
                    // in source order); function-form and polymorphic bindings
                    // are emitted on reach.
                    let is_root = match tv.kind {
                        RefKind::MutableGlobal => true,
                        RefKind::TopValue => !form && tv.scheme.quantified.is_empty(),
                        _ => false,
                    };
                    if is_root {
                        let ty = {
                            let mut memo = HashMap::new();
                            self.conv_walk(&tv.scheme.ty, &mut memo, tv.span)?
                        };
                        let info = self.top_info[*id as usize].clone().expect("registered above");
                        let gid = self.new_global(&info, ty, &[], Sigma::new());
                        self.mono_globals.insert(*id, gid);
                        self.global_by_key.insert((*id, vec![]), gid);
                        self.worklist.push_back(WorkItem::GlobalInit(gid));
                    }
                }
                TypedDecl::LetRec { members, ids, .. } => {
                    for (b, id) in members.iter().zip(ids.iter()) {
                        let tv = &self.prog.top_values[*id as usize];
                        self.top_info[*id as usize] = Some(TopInfo {
                            id: *id,
                            name: tv.name.clone(),
                            kind: tv.kind,
                            decl_idx: idx,
                            form_is_function: function_form(b),
                            scheme: tv.scheme.clone(),
                            binding: Some(b),
                            span: tv.span,
                        });
                        // Members emit code when reached (recursion included).
                    }
                }
                TypedDecl::Type { .. } => {
                    // ADT instances are registered on demand (unused types
                    // emit nothing).
                }
                TypedDecl::Extern { name, id, ty, span } => {
                    let ct = self.conv_top(ty, *span)?;
                    let eid = self.externs.len() as ExternId;
                    self.externs.push(CoreExtern {
                        id: eid,
                        label: format!("ml8_extern_{name}"),
                        name: name.clone(),
                        ty: ct,
                        span: *span,
                    });
                    self.extern_by_top.insert(*id, eid);
                    self.top_info[*id as usize] = Some(TopInfo {
                        id: *id,
                        name: name.clone(),
                        kind: RefKind::Extern,
                        decl_idx: idx,
                        form_is_function: false,
                        scheme: Scheme::mono(ty.clone()),
                        binding: None,
                        span: *span,
                    });
                }
            }
        }
        Ok(())
    }

    /// Create the `main` entry instance by matching its scheme against
    /// `unit -> unit` (M2 already enforced the shape).
    fn create_entry(&mut self) -> Result<(), CoreError> {
        let main_id = self
            .prog
            .top_values
            .iter()
            .position(|t| t.name == "main")
            .map(|i| i as u32)
            .ok_or_else(|| CoreError::new(Span::default(), "internal: missing entry point `main`"))?;
        let info = self
            .top_info[main_id as usize]
            .clone()
            .ok_or_else(|| CoreError::new(Span::default(), "internal: `main` has no declaration info"))?;
        let entry_ty = UType::fun(UType::Prim(Prim::Unit), UType::Prim(Prim::Unit));
        let inst = self.ensure_top_instance(main_id, &entry_ty, info.span)?;
        self.entry = Some(match inst {
            InstRef::TopFn(fid) => CoreEntry::Func(fid),
            InstRef::TopValue(gid) => CoreEntry::Global(gid),
            _ => {
                return Err(CoreError::new(
                    info.span,
                    "internal: `main` resolved to a local instance",
                ))
            }
        });
        Ok(())
    }

    fn drain_worklist(&mut self) -> Result<(), CoreError> {
        while let Some(item) = self.worklist.pop_front() {
            match item {
                WorkItem::FnBody(fid) => self.lower_top_fn_body(fid)?,
                WorkItem::GlobalInit(gid) => self.lower_global_init(gid)?,
            }
        }
        Ok(())
    }

    fn finish(&mut self) -> Result<CoreProgram, CoreError> {
        for f in &self.functions {
            if f.body.is_none() {
                return Err(CoreError::new(
                    f.span,
                    format!("internal: function `{}` was never lowered", f.name),
                ));
            }
        }
        for g in &self.globals {
            if g.init.is_none() {
                return Err(CoreError::new(
                    g.span,
                    format!("internal: global `{}` was never initialised", g.name),
                ));
            }
        }
        // Startup order: source order of the owning declaration, creation
        // order within a declaration (module docs).
        let mut init_keys: Vec<(usize, u32, GlobalId)> = self
            .globals
            .iter()
            .filter(|g| g.init.is_some())
            .map(|g| (g.decl_idx, g.seq, g.id))
            .collect();
        init_keys.sort_by_key(|&(d, s, _)| (d, s));
        Ok(CoreProgram {
            types: self.interner.entries.clone(),
            adts: std::mem::take(&mut self.adts),
            globals: std::mem::take(&mut self.globals),
            statics: std::mem::take(&mut self.statics),
            functions: std::mem::take(&mut self.functions),
            builtins: std::mem::take(&mut self.builtins),
            externs: std::mem::take(&mut self.externs),
            inits: init_keys.into_iter().map(|(_, _, id)| id).collect(),
            entry: self.entry,
            warnings: self.prog.warnings.clone(),
            // Empty until M3b: closure.rs adds the lifted instances and ABI
            // metadata; rc.rs fills the tables (destructor/equality plans).
            rc: RcTables::default(),
        })
    }

    // -- instance creation ----------------------------------------------------

    fn new_global(&mut self, info: &TopInfo<'p>, ty: CoreType, args: &[CoreType], sigma: Sigma) -> GlobalId {
        let label = if args.is_empty() {
            format!("ml8_glob_{}", esc(&info.name))
        } else {
            format!("ml8_glob_{}{}", esc(&info.name), self.label_args(args))
        };
        let seq = self.next_seq;
        self.next_seq += 1;
        let gid = self.globals.len() as GlobalId;
        self.globals.push(CoreGlobal {
            id: gid,
            label,
            name: info.name.clone(),
            mutable: info.kind == RefKind::MutableGlobal,
            ty,
            init: None,
            top_id: Some(info.id),
            decl_idx: info.decl_idx,
            seq,
            span: info.span,
        });
        self.global_sigma.insert(gid, sigma);
        gid
    }

    fn label_args(&self, args: &[CoreType]) -> String {
        if args.is_empty() {
            return String::new();
        }
        let joined = args
            .iter()
            .map(|a| self.interner.mangle_of(a))
            .collect::<Vec<_>>()
            .join("_");
        format!("_{}", joined)
    }

    /// Lookup-or-create the instance of a top-level binding at the concrete
    /// type implied by `use_ty` (the use-site type under the current
    /// substitution). Instances are shared across call sites of the same
    /// `(definition, concrete type args)` key.
    fn ensure_top_instance(
        &mut self,
        top_id: u32,
        use_ty: &UType,
        span: Span,
    ) -> Result<InstRef, CoreError> {
        let info = self
            .top_info[top_id as usize]
            .clone()
            .ok_or_else(|| CoreError::new(span, "internal: top-level binding without info"))?;
        let (args, sigma) = if info.scheme.quantified.is_empty() {
            (vec![], Sigma::new())
        } else {
            let mut binds: HashMap<u32, UType> = HashMap::new();
            self.match_scheme(&info.scheme.ty, use_ty, &mut binds, span, &info.name)?;
            let mut args = vec![];
            let mut sigma = Sigma::new();
            for &q in &info.scheme.quantified {
                let raw = binds
                    .get(&q)
                    .ok_or_else(|| CoreError::new(span, format!("internal: scheme variable of `{}` unmatched", info.name)))?;
                let c = {
                    let mut memo = HashMap::new();
                    self.conv_walk(raw, &mut memo, span)?
                };
                sigma.insert(q, c.clone());
                args.push(c);
            }
            self.check_instantiation(&info.scheme, &args, &info.name, span)?;
            (args, sigma)
        };
        let arg_ids: Vec<TypeId> = args.iter().map(|a| self.interner.id_of(a)).collect();
        let key = (top_id, arg_ids);
        if info.form_is_function {
            if let Some(&fid) = self.fn_by_key.get(&key) {
                return Ok(InstRef::TopFn(fid));
            }
            let inst_ty = {
                let mut memo = HashMap::new();
                self.conv_walk(use_ty, &mut memo, span)?
            };
            if !matches!(inst_ty, CoreType::Fun(_)) {
                return Err(CoreError::new(
                    span,
                    format!("internal: `{}` is function-form but its instance type is not a function", info.name),
                ));
            }
            let param_count = self.top_param_count(&info, span)?;
            let ret = peel_fun(&inst_ty, param_count, span, &info.name)?;
            let label = if args.is_empty() {
                format!("ml8_fn_{}", esc(&info.name))
            } else {
                format!("ml8_fn_{}{}", esc(&info.name), self.label_args(&args))
            };
            let fid = self.functions.len() as FnId;
            self.functions.push(CoreFn {
                id: fid,
                label,
                name: info.name.clone(),
                kind: CoreFnKind::Top { top_id },
                params: vec![],
                ret,
                body: None,
                type_args: args.clone(),
                decl_idx: info.decl_idx,
                span: info.span,
                // Placeholder: M3b (closure/arity analysis) recomputes the
                // full ABI — arity, shape, captures, saves_hl, frame padding.
                abi: CoreFnAbi::direct_placeholder(0),
            });
            self.fn_by_key.insert(key, fid);
            self.fn_sigma.insert(fid, sigma);
            self.worklist.push_back(WorkItem::FnBody(fid));
            Ok(InstRef::TopFn(fid))
        } else {
            if let Some(&gid) = self.global_by_key.get(&key) {
                return Ok(InstRef::TopValue(gid));
            }
            let inst_ty = {
                let mut memo = HashMap::new();
                self.conv_walk(use_ty, &mut memo, span)?
            };
            let gid = self.new_global(&info, inst_ty, &args, sigma);
            self.global_by_key.insert(key, gid);
            self.worklist.push_back(WorkItem::GlobalInit(gid));
            Ok(InstRef::TopValue(gid))
        }
    }

    fn top_param_count(&self, info: &TopInfo<'p>, span: Span) -> Result<usize, CoreError> {
        if let Some(b) = info.binding {
            if !b.params.is_empty() {
                return Ok(b.params.len());
            }
            if let TypedExpr::Fun { params, .. } = &b.rhs.node {
                return Ok(params.len());
            }
        }
        Err(CoreError::new(
            span,
            format!("internal: `{}` is function-form without parameters or a lambda RHS", info.name),
        ))
    }

    // -- worklist items ---------------------------------------------------------

    fn lower_global_init(&mut self, gid: GlobalId) -> Result<(), CoreError> {
        let (top_id, span, decl_idx) = {
            let g = &self.globals[gid as usize];
            (
                g.top_id.ok_or_else(|| CoreError::new(g.span, "internal: global without owner"))?,
                g.span,
                g.decl_idx,
            )
        };
        let info = self
            .top_info[top_id as usize]
            .clone()
            .ok_or_else(|| CoreError::new(span, "internal: global owner without info"))?;
        let binding = info
            .binding
            .ok_or_else(|| CoreError::new(span, "internal: global binding missing"))?;
        let sigma = self.global_sigma.get(&gid).cloned().unwrap_or_default();
        let saved_sigma = std::mem::replace(&mut self.sigma, sigma);
        let saved_decl = std::mem::replace(&mut self.cur_decl_idx, decl_idx);
        let mut env = LowerEnv::new();
        let expr = self.lower_expr(&binding.rhs, &mut env)?;
        self.sigma = saved_sigma;
        self.cur_decl_idx = saved_decl;
        self.globals[gid as usize].init = Some(Box::new(expr));
        Ok(())
    }

    fn lower_top_fn_body(&mut self, fid: FnId) -> Result<(), CoreError> {
        let (top_id, decl_idx, span) = {
            let f = &self.functions[fid as usize];
            match &f.kind {
                CoreFnKind::Top { top_id } => (*top_id, f.decl_idx, f.span),
                CoreFnKind::Local { .. } => {
                    return Err(CoreError::new(
                        f.span,
                        "internal: local instances are lowered inline, never queued",
                    ))
                }
                CoreFnKind::Lifted { .. } | CoreFnKind::Wrapper { .. } => {
                    return Err(CoreError::new(
                        f.span,
                        "internal: M3b-synthetic instances are never queued for mono lowering",
                    ))
                }
            }
        };
        let info = self
            .top_info[top_id as usize]
            .clone()
            .ok_or_else(|| CoreError::new(span, "internal: function owner without info"))?;
        let binding = info
            .binding
            .ok_or_else(|| CoreError::new(span, "internal: function binding missing"))?;
        let sigma = self.fn_sigma.get(&fid).cloned().unwrap_or_default();
        let saved_sigma = std::mem::replace(&mut self.sigma, sigma);
        let saved_decl = std::mem::replace(&mut self.cur_decl_idx, decl_idx);
        let fun_ty = {
            let mut memo = HashMap::new();
            self.conv_walk(&info.scheme.ty, &mut memo, span)?
        };
        let mut env = LowerEnv::new();
        let lowered = if !binding.params.is_empty() {
            self.lower_function_core(binding.params.as_slice(), &binding.rhs, &fun_ty, &mut env, span)
        } else if let TypedExpr::Fun { params, body, .. } = &binding.rhs.node {
            self.lower_function_core(params.as_slice(), body.as_ref(), &fun_ty, &mut env, span)
        } else {
            Err(CoreError::new(
                span,
                format!("internal: `{}` has no function body shape", info.name),
            ))
        };
        self.sigma = saved_sigma;
        self.cur_decl_idx = saved_decl;
        let (params, body, _ret) = lowered?;
        let rec = &mut self.functions[fid as usize];
        rec.params = params;
        rec.body = Some(Box::new(body));
        Ok(())
    }

    /// Shared function-body machinery: destructure the parameter patterns
    /// into entry lets, lower the body. Returns the simple parameter list and
    /// the body (with destructuring lets wrapped around it).
    fn lower_function_core(
        &mut self,
        param_pats: &[TypedPat],
        body_expr: &TypedE,
        fun_ty: &CoreType,
        env: &mut LowerEnv,
        span: Span,
    ) -> Result<(Vec<CoreParam>, CoreExpr, CoreType), CoreError> {
        let mut lets: Vec<PendingLet> = vec![];
        let mut params: Vec<CoreParam> = vec![];
        for (i, p) in param_pats.iter().enumerate() {
            let pspan = pat_span(p);
            let name = param_display_name(p, i);
            let local = self.fresh_local(&name);
            let pty = self.conv_top(&p.ty, pspan)?;
            params.push(CoreParam { name, local, ty: pty, span: pspan });
            self.destructure_param(p, local, env, &mut lets)?;
        }
        let ret = peel_fun(fun_ty, param_pats.len(), span, "function")?;
        let inner = self.lower_expr(body_expr, env)?;
        let body = wrap_lets(lets, inner, ret.clone());
        Ok((params, body, ret))
    }

    // -- scheme matching + conversion -------------------------------------------

    /// One-way structural match of a use-site type against a scheme body:
    /// quantified variables bind to the corresponding subtrees of `target`.
    /// (`&self`: matching is pure — conversion happens afterwards.)
    fn match_scheme(
        &self,
        body: &UType,
        target: &UType,
        binds: &mut HashMap<u32, UType>,
        span: Span,
        name: &str,
    ) -> Result<(), CoreError> {
        match (body, target) {
            (UType::Var(q), t) => {
                binds.insert(*q, t.clone());
                Ok(())
            }
            (UType::Prim(p), UType::Prim(q)) if p == q => Ok(()),
            (UType::Adt(d1, a1), UType::Adt(d2, a2)) if Arc::ptr_eq(d1, d2) && a1.len() == a2.len() => {
                for (x, y) in a1.iter().zip(a2.iter()) {
                    self.match_scheme(x, y, binds, span, name)?;
                }
                Ok(())
            }
            (UType::Tuple(x), UType::Tuple(y)) if x.len() == y.len() => {
                for (a, b) in x.iter().zip(y.iter()) {
                    self.match_scheme(a, b, binds, span, name)?;
                }
                Ok(())
            }
            (UType::Fun(f1), UType::Fun(f2)) => {
                self.match_scheme(&f1.arg, &f2.arg, binds, span, name)?;
                self.match_scheme(&f1.res, &f2.res, binds, span, name)?;
                Ok(())
            }
            _ => Err(CoreError::new(
                span,
                format!("internal: use site of `{name}` does not match its declared scheme"),
            )),
        }
    }

    /// Convert a UType under the current substitution (fresh memo per top
    /// call; shared DAG nodes convert once per call — never exponentially).
    fn conv_top(&mut self, ty: &UType, span: Span) -> Result<CoreType, CoreError> {
        let mut memo = HashMap::new();
        self.conv_walk(ty, &mut memo, span)
    }

    fn conv_walk(
        &mut self,
        ty: &UType,
        memo: &mut HashMap<usize, CoreType>,
        span: Span,
    ) -> Result<CoreType, CoreError> {
        if let Some(ptr) = UType::node_ptr(ty) {
            if let Some(c) = memo.get(&ptr) {
                return Ok(c.clone());
            }
        }
        let out = match ty {
            UType::Var(id) => self.conv_var(*id)?,
            UType::Prim(p) => self.interner.intern(prim_core(*p)),
            UType::Adt(def, args) => {
                let mut cas = Vec::with_capacity(args.len());
                for a in args.iter() {
                    cas.push(self.conv_walk(a, memo, span)?);
                }
                let ct = self.interner.intern(CoreType::adt(def.clone(), cas));
                self.ensure_adt_instance(&ct, span)?;
                ct
            }
            UType::Tuple(items) => {
                let mut cis = Vec::with_capacity(items.len());
                for a in items.iter() {
                    cis.push(self.conv_walk(a, memo, span)?);
                }
                self.interner.intern(CoreType::tuple(cis))
            }
            UType::Fun(f) => {
                let a = self.conv_walk(&f.arg, memo, span)?;
                let r = self.conv_walk(&f.res, memo, span)?;
                self.interner.intern(CoreType::fun(a, r))
            }
        };
        if let Some(ptr) = UType::node_ptr(ty) {
            memo.insert(ptr, out.clone());
        }
        Ok(out)
    }

    /// A variable under the current substitution: instance sigma → escaped
    /// default (memoised, constraint-verified — module docs).
    fn conv_var(&mut self, id: u32) -> Result<CoreType, CoreError> {
        if let Some(t) = self.sigma.get(&id) {
            return Ok(t.clone());
        }
        if let Some(t) = self.escaped.get(&id) {
            return Ok(t.clone());
        }
        let t = self.default_for_var(id)?;
        self.escaped.insert(id, t.clone());
        Ok(t)
    }

    /// The deterministic default for an escaping (never-constrained) variable:
    /// `i8` when an Ordered constraint is recorded on it, `unit` otherwise —
    /// both satisfy every recorded constraint, which is verified here.
    fn default_for_var(&mut self, var: u32) -> Result<CoreType, CoreError> {
        let entries = self.residuals_for(var);
        let has_ordered = entries.iter().any(|(k, _)| *k == ConstraintKind::Ordered);
        let ty = if has_ordered {
            CoreType::Int(IntTy::I8)
        } else {
            CoreType::Unit
        };
        for (kind, rsp) in &entries {
            self.check_kind(*kind, &ty, *rsp, "<unconstrained variable>")?;
        }
        Ok(ty)
    }
}

/// Peel `n` arrows off a concrete function type.
fn peel_fun(ty: &CoreType, n: usize, span: Span, what: &str) -> Result<CoreType, CoreError> {
    let mut cur = ty.clone();
    for i in 0..n {
        match cur {
            CoreType::Fun(f) => cur = f.res.clone(),
            other => {
                return Err(CoreError::new(
                    span,
                    format!("internal: `{what}` is not a function at argument {i}: {}", describe_type(&other)),
                ))
            }
        }
    }
    Ok(cur)
}

// ---------------------------------------------------------------------------
// Span / name helpers
// ---------------------------------------------------------------------------

fn expr_span(e: &TypedE) -> Span {
    match &e.node {
        TypedExpr::Unit(s)
        | TypedExpr::Int { span: s, .. }
        | TypedExpr::Str { span: s, .. }
        | TypedExpr::Char { span: s, .. }
        | TypedExpr::Bool { span: s, .. }
        | TypedExpr::Var { span: s, .. }
        | TypedExpr::Qualified { span: s, .. }
        | TypedExpr::Tuple { span: s, .. }
        | TypedExpr::List { span: s, .. }
        | TypedExpr::App { span: s, .. }
        | TypedExpr::Cons { span: s, .. }
        | TypedExpr::Unary { span: s, .. }
        | TypedExpr::Binary { span: s, .. }
        | TypedExpr::Assign { span: s, .. }
        | TypedExpr::Sequence { span: s, .. }
        | TypedExpr::Match { span: s, .. }
        | TypedExpr::Fun { span: s, .. }
        | TypedExpr::LetIn { span: s, .. }
        | TypedExpr::Block { span: s, .. }
        | TypedExpr::Annotated { span: s, .. } => *s,
        TypedExpr::If(i) => i.span,
    }
}

fn pat_span(p: &TypedPat) -> Span {
    match &p.node {
        TPat::Wild(s)
        | TPat::Unit(s)
        | TPat::Var { span: s, .. }
        | TPat::LitInt { span: s, .. }
        | TPat::Char { span: s, .. }
        | TPat::Str { span: s, .. }
        | TPat::Bool { span: s, .. }
        | TPat::Ctor { span: s, .. }
        | TPat::Tuple { span: s, .. }
        | TPat::List { span: s, .. }
        | TPat::Cons { span: s, .. }
        | TPat::As { span: s, .. }
        | TPat::Annotated { span: s, .. } => *s,
    }
}

fn param_display_name(p: &TypedPat, i: usize) -> String {
    match &p.node {
        TPat::Var { name, .. } => name.clone(),
        TPat::As { name, .. } => name.clone(),
        _ => format!("_p{i}"),
    }
}

fn map_binop(op: ABinOp) -> Option<CoreBinOp> {
    Some(match op {
        ABinOp::Add => CoreBinOp::Add,
        ABinOp::Sub => CoreBinOp::Sub,
        ABinOp::Mul => CoreBinOp::Mul,
        ABinOp::Div => CoreBinOp::Div,
        ABinOp::Mod => CoreBinOp::Mod,
        ABinOp::Land => CoreBinOp::Land,
        ABinOp::Lor => CoreBinOp::Lor,
        ABinOp::Lxor => CoreBinOp::Lxor,
        ABinOp::Lsl => CoreBinOp::Lsl,
        ABinOp::Lsr => CoreBinOp::Lsr,
        ABinOp::Asr => CoreBinOp::Asr,
        _ => return None,
    })
}

fn map_cmpop(op: ABinOp) -> Option<CoreOrdOp> {
    Some(match op {
        ABinOp::Lt => CoreOrdOp::Lt,
        ABinOp::Le => CoreOrdOp::Le,
        ABinOp::Gt => CoreOrdOp::Gt,
        ABinOp::Ge => CoreOrdOp::Ge,
        _ => return None,
    })
}

/// Re-synthesize an application head's full instantiated function type:
/// `A1 -> (A2 -> … -> R)`. The head node carries its own instantiated
/// function type (M2's `infer_app` keeps it unmutated — the currently
/// consumed type lives in a local there), but synthesis from the argument
/// node types plus the application's result type stays the single source for
/// use-site matching: it is uniform across named, qualified and computed
/// heads and independent of any unification-state drift on the head cell.
fn synth_head_ty(args: &[TypedE], result: &UType) -> UType {
    let mut cur = result.clone();
    for a in args.iter().rev() {
        cur = UType::fun(a.ty.clone(), cur);
    }
    cur
}

/// Peel annotation wrappers off a head node (annotations are dropped by
/// lowering, but M2 classifies an annotated head as `None` — the inner
/// reference is what resolves).
fn peel_annotated(e: &TypedE) -> &TypedE {
    let mut cur = e;
    while let TypedExpr::Annotated { expr, .. } = &cur.node {
        cur = expr;
    }
    cur
}

/// The Core type of a scalar endpoint.
fn scalar_core(s: CoreScalar) -> CoreType {
    match s {
        CoreScalar::Int(t) => CoreType::Int(t),
        CoreScalar::Char => CoreType::Char,
    }
}

// ---------------------------------------------------------------------------
// ADT instances, statics, builtins
// ---------------------------------------------------------------------------

impl<'p> MonoCtx<'p> {
    /// Register (or find) the instantiated ADT `(def, args)` with its full
    /// layout descriptor: tags in declaration order, packed fields with
    /// pointer flags/offsets, the all-nullary immediate flag, and the static
    /// `rc = 0` block labels of nullary constructors of payload types.
    fn ensure_adt_instance(&mut self, ty: &CoreType, span: Span) -> Result<AdtInstId, CoreError> {
        let (def, args): (Arc<AdtDef>, Arc<[CoreType]>) = match ty {
            CoreType::Adt(d, a) => (d.clone(), a.clone()),
            _ => {
                return Err(CoreError::new(
                    span,
                    "internal: ensure_adt_instance on a non-ADT type",
                ))
            }
        };
        let arg_ids: Vec<TypeId> = args.iter().map(|a| self.interner.id_of(a)).collect();
        let key = (Arc::as_ptr(&def) as *const u8 as usize, arg_ids);
        if let Some(&id) = self.adt_by_key.get(&key) {
            return Ok(id);
        }
        let mangle = self.interner.mangle_of(ty);
        let label = format!("ml8_adt_{mangle}");
        let ctors_snapshot = def.ctor_list();
        if ctors_snapshot.len() > 256 {
            return Err(CoreError::new(
                span,
                format!("type `{}` has more than 256 constructors", def.name),
            ));
        }
        // All-nullary → immediate tag bytes (no heap block, no RC — brief §3.3).
        let immediate = ctors_snapshot.iter().all(|c| c.is_nullary());
        let inst = self.adts.len() as AdtInstId;
        self.adts.push(CoreAdt {
            inst,
            def_name: def.name.clone(),
            builtin: def.builtin,
            args: (*args).to_vec(),
            label,
            immediate,
            ctors: vec![],
        });
        // Registered BEFORE the field computation: recursive ADTs re-enter
        // through this record (the immediate flag is arity-derived, so it is
        // already final).
        self.adt_by_key.insert(key, inst);
        let mut layouts: Vec<CtorLayout> = Vec::with_capacity(ctors_snapshot.len());
        for (tagi, ctor) in ctors_snapshot.iter().enumerate() {
            let tag = tagi as u8;
            let mut field_tys = Vec::with_capacity(ctor.fields.len());
            for f in &ctor.fields {
                field_tys.push(self.sch_to_core(&args, f, span)?);
            }
            // Offsets are payload-relative with the tag byte at payload+0.
            let fl = field_layouts(&field_tys, &|t: &CoreType| self.field_shape_of(t), 1);
            let payload: u32 = 1u32 + fl.iter().map(|f| f.size as u32).sum::<u32>();
            if payload > MAX_PAYLOAD_SIZE {
                return Err(CoreError::new(
                    span,
                    format!(
                        "type `{}` exceeds the {MAX_PAYLOAD_SIZE}-byte block format ceiling",
                        describe_type(ty)
                    ),
                ));
            }
            let nullary = ctor.fields.is_empty();
            let static_label = if nullary && !immediate {
                let sl = format!("ml8_static_{}_{}", ctor_mangle(&ctor.name), mangle);
                self.ensure_nullary_static(inst, tag, &sl)?;
                Some(sl)
            } else {
                None
            };
            layouts.push(CtorLayout {
                tag,
                name: ctor.name.clone(),
                mangle: ctor_mangle(&ctor.name),
                nullary,
                fields: fl,
                payload_size: payload as u16,
                static_label,
            });
        }
        self.adts[inst as usize].ctors = layouts;
        Ok(inst)
    }

    fn adt_inst_of(&self, ty: &CoreType) -> Option<AdtInstId> {
        let (def, args) = match ty {
            CoreType::Adt(d, a) => (d, a),
            _ => return None,
        };
        let ids: Vec<TypeId> = args.iter().map(|a| self.interner.id_of(a)).collect();
        self.adt_by_key
            .get(&(Arc::as_ptr(def) as *const u8 as usize, ids))
            .copied()
    }

    /// `(is_pointer, size)` of one field — including ADT instances (an
    /// all-nullary/immediate ADT is one inline byte).
    fn field_shape_of(&self, ty: &CoreType) -> (bool, u16) {
        match ty {
            CoreType::Adt(_, _) => {
                let inst = self
                    .adt_inst_of(ty)
                    .expect("ADT instance registered before field layout");
                if self.adts[inst as usize].immediate {
                    (false, 1)
                } else {
                    (true, 2)
                }
            }
            other => static_field_shape(other).expect("non-ADT shapes are static"),
        }
    }

    /// Instantiate a schematic constructor-field tree under the concrete
    /// arguments (mirrors [`crate::types::instantiate_fields`], producing
    /// interned Core types and registering nested ADT instances).
    fn sch_to_core(&mut self, args: &[CoreType], f: &SchField, span: Span) -> Result<CoreType, CoreError> {
        match f {
            SchField::Slot(i) => args.get(*i as usize).cloned().ok_or_else(|| {
                CoreError::new(span, "internal: schematic slot out of range")
            }),
            SchField::Prim(p) => Ok(self.interner.intern(prim_core(*p))),
            SchField::Adt(d, subs) => {
                let mut cas = Vec::with_capacity(subs.len());
                for s in subs {
                    cas.push(self.sch_to_core(args, s, span)?);
                }
                let ct = self.interner.intern(CoreType::adt(d.clone(), cas));
                self.ensure_adt_instance(&ct, span)?;
                Ok(ct)
            }
            SchField::Tuple(items) => {
                let mut cis = Vec::with_capacity(items.len());
                for s in items {
                    cis.push(self.sch_to_core(args, s, span)?);
                }
                Ok(self.interner.intern(CoreType::tuple(cis)))
            }
            SchField::Fun(a, b) => {
                let ca = self.sch_to_core(args, a, span)?;
                let cb = self.sch_to_core(args, b, span)?;
                Ok(self.interner.intern(CoreType::fun(ca, cb)))
            }
        }
    }

    /// The (instance, tag) of a constructor against its concrete result type.
    fn core_ctor_inst_tag(
        &self,
        ct: &CoreType,
        info: &Arc<CtorInfo>,
        span: Span,
    ) -> Result<(AdtInstId, u8), CoreError> {
        let def = match ct {
            CoreType::Adt(d, _) => d.clone(),
            _ => {
                return Err(CoreError::new(
                    span,
                    format!("internal: constructor `{}` applied to a non-ADT type", info.name),
                ))
            }
        };
        if !Arc::ptr_eq(&def, &info.adt) {
            return Err(CoreError::new(
                span,
                format!("internal: constructor `{}` type mismatch", info.name),
            ));
        }
        let inst = self
            .adt_inst_of(ct)
            .ok_or_else(|| CoreError::new(span, "internal: ADT instance not registered"))?;
        let tag = self.ctor_tag(&def, info, span)?;
        Ok((inst, tag))
    }

    fn ctor_tag(&self, def: &Arc<AdtDef>, info: &Arc<CtorInfo>, span: Span) -> Result<u8, CoreError> {
        let ctors = def.ctor_list();
        let pos = ctors
            .iter()
            .position(|c| Arc::ptr_eq(c, info))
            .ok_or_else(|| CoreError::new(span, "internal: constructor not in its ADT"))?;
        if pos > 255 {
            return Err(CoreError::new(span, "internal: too many constructors for a u8 tag"));
        }
        Ok(pos as u8)
    }

    fn list_inst_of(&self, ty: &CoreType, span: Span) -> Result<AdtInstId, CoreError> {
        match ty {
            CoreType::Adt(_, _) => self
                .adt_inst_of(ty)
                .ok_or_else(|| CoreError::new(span, "internal: ADT instance not registered")),
            _ => Err(CoreError::new(
                span,
                "internal: list operation on a non-list type",
            )),
        }
    }

    /// The `[]`/`::` tags of a list instance (declaration order).
    fn list_tags(&self, inst: AdtInstId, span: Span) -> Result<(u8, u8), CoreError> {
        let adt = &self.adts[inst as usize];
        let nil = adt
            .ctors
            .iter()
            .find(|c| c.name == "[]")
            .map(|c| c.tag)
            .ok_or_else(|| CoreError::new(span, "internal: list ADT without `[]`"))?;
        let cons = adt
            .ctors
            .iter()
            .find(|c| c.name == "::")
            .map(|c| c.tag)
            .ok_or_else(|| CoreError::new(span, "internal: list ADT without `::`"))?;
        Ok((nil, cons))
    }

    // -- statics ---------------------------------------------------------------

    fn ensure_str_static(&mut self, bytes: &[u8]) -> Result<StaticId, CoreError> {
        if let Some(&id) = self.static_by_str.get(bytes) {
            return Ok(id);
        }
        let id = self.statics.len() as StaticId;
        let label = format!("ml8_str_{id}");
        self.statics
            .push(CoreStatic { id, label, data: CoreStaticData::Str(bytes.to_vec()) });
        self.static_by_str.insert(bytes.to_vec(), id);
        Ok(id)
    }

    fn ensure_nullary_static(&mut self, inst: AdtInstId, tag: u8, label: &str) -> Result<StaticId, CoreError> {
        let key = (inst, tag);
        if let Some(&id) = self.static_by_nullary.get(&key) {
            return Ok(id);
        }
        let id = self.statics.len() as StaticId;
        self.statics.push(CoreStatic {
            id,
            label: label.to_string(),
            data: CoreStaticData::NullaryBlock { adt: inst, tag },
        });
        self.static_by_nullary.insert(key, id);
        Ok(id)
    }

    // -- builtins -----------------------------------------------------------------

    fn ensure_ns_builtin(&mut self, ns: &str, member: &str, ty: CoreType, span: Span) -> Result<BuiltinId, CoreError> {
        let label = format!("ml8_ns_{ns}_{member}");
        if let Some(&id) = self.builtin_by_label.get(&label) {
            return Ok(id);
        }
        let id = self.builtins.len() as BuiltinId;
        self.builtins.push(CoreBuiltin {
            id,
            label: label.clone(),
            ns: Some(ns.to_string()),
            member: Some(member.to_string()),
            conv: None,
            primitive: false,
            ty,
            span,
        });
        self.builtin_by_label.insert(label, id);
        Ok(id)
    }

    /// M5: a reserved `__ml8_*` internal primitive — the label IS the
    /// runtime routine's name (the emitter hands it a hand-written body).
    fn ensure_primitive_builtin(&mut self, name: &str, ty: CoreType, span: Span) -> Result<BuiltinId, CoreError> {
        if let Some(&id) = self.builtin_by_label.get(name) {
            return Ok(id);
        }
        let id = self.builtins.len() as BuiltinId;
        self.builtins.push(CoreBuiltin {
            id,
            label: name.to_string(),
            ns: None,
            member: None,
            conv: None,
            primitive: true,
            ty,
            span,
        });
        self.builtin_by_label.insert(name.to_string(), id);
        Ok(id)
    }

    fn ensure_conv_builtin(&mut self, name: &str, ty: CoreType, span: Span) -> Result<BuiltinId, CoreError> {
        // M5: reserved primitives share the builtin-reference path but get
        // their own runtime targets (no conversion endpoints).
        if crate::stdlib::is_primitive(name) {
            return self.ensure_primitive_builtin(name, ty, span);
        }
        let endpoints = parse_conversion(name)
            .ok_or_else(|| CoreError::new(span, format!("unknown builtin conversion `{name}`")))?;
        let label = format!("ml8_builtin_{name}");
        if let Some(&id) = self.builtin_by_label.get(&label) {
            return Ok(id);
        }
        let id = self.builtins.len() as BuiltinId;
        self.builtins.push(CoreBuiltin {
            id,
            label: label.clone(),
            ns: None,
            member: None,
            conv: Some(endpoints),
            primitive: false,
            ty,
            span,
        });
        self.builtin_by_label.insert(label, id);
        Ok(id)
    }
}

// ---------------------------------------------------------------------------
// Expression lowering
// ---------------------------------------------------------------------------

/// What an application head resolved to.
enum HeadResolution {
    Callee(CoreCallee),
    /// A flat prelude conversion applied to its single argument.
    Convert { from: CoreScalar, to: CoreScalar },
}

impl<'p> MonoCtx<'p> {
    fn lower_expr(&mut self, e: &TypedE, env: &mut LowerEnv) -> Result<CoreExpr, CoreError> {
        let span = expr_span(e);
        let ty = self.conv_top(&e.ty, span)?;
        match &e.node {
            TypedExpr::Unit(_) => Ok(CoreExpr::Unit { ty, span }),
            TypedExpr::Int { value, .. } => Ok(CoreExpr::Int { value: *value, ty, span }),
            TypedExpr::Str { value, .. } => {
                let sid = self.ensure_str_static(value)?;
                Ok(CoreExpr::Str { static_id: sid, ty, span })
            }
            TypedExpr::Char { value, .. } => Ok(CoreExpr::Char { value: *value, ty, span }),
            TypedExpr::Bool { value, .. } => Ok(CoreExpr::Bool { value: *value, ty, span }),
            TypedExpr::Var { target, .. } => self.lower_var_ref(e, target, ty, span, env),
            TypedExpr::Qualified { ns, member, .. } => {
                let bid = self.ensure_ns_builtin(ns, member, ty.clone(), span)?;
                Ok(CoreExpr::BuiltinRef { builtin: bid, ty, span })
            }
            TypedExpr::Tuple { items, .. } => {
                let mut lets = vec![];
                let mut fs = vec![];
                for it in items {
                    fs.push(self.lower_operand(it, env, &mut lets)?);
                }
                Ok(wrap_lets(lets, CoreExpr::TupleConstruct { fields: fs, ty: ty.clone(), span }, ty))
            }
            TypedExpr::List { items, .. } => self.lower_list(items, ty, span, env),
            TypedExpr::App { args, .. } => {
                let head_use = synth_head_ty(args, &e.ty);
                self.lower_app(e, ty, &head_use, env)
            }
            TypedExpr::Cons { head, tail, .. } => {
                let inst = self.list_inst_of(&ty, span)?;
                let (_, cons_tag) = self.list_tags(inst, span)?;
                let mut lets = vec![];
                let h = self.lower_operand(head, env, &mut lets)?;
                let t = self.lower_operand(tail, env, &mut lets)?;
                let c = CoreExpr::CtorConstruct { adt: inst, tag: cons_tag, fields: vec![h, t], ty: ty.clone(), span };
                Ok(wrap_lets(lets, c, ty))
            }
            TypedExpr::Unary { op, operand, .. } => self.lower_unary(*op, operand, ty, span, env),
            TypedExpr::Binary { op, lhs, rhs, .. } => self.lower_binary(*op, lhs, rhs, ty, span, env),
            TypedExpr::Assign { global, global_id, value, .. } => {
                let gid = *self.mono_globals.get(global_id).ok_or_else(|| {
                    CoreError::new(span, format!("internal: mutable global `{global}` has no cell"))
                })?;
                let v = self.lower_expr(value, env)?;
                Ok(CoreExpr::Assign { global: gid, value: Box::new(v), ty, span })
            }
            TypedExpr::Sequence { lhs, rhs, .. } => {
                let l = self.lower_expr(lhs, env)?;
                let r = self.lower_expr(rhs, env)?;
                Ok(CoreExpr::Sequence { lhs: Box::new(l), rhs: Box::new(r), ty, span })
            }
            TypedExpr::If(ti) => self.lower_if(ti, ty, span, env),
            TypedExpr::Match { scrutinee, arms, .. } => {
                self.lower_match(scrutinee, arms, ty, span, env)
            }
            TypedExpr::Fun { params, body, .. } => self.lower_lambda(params, body, &ty, span, env),
            TypedExpr::LetIn { binding, body, .. } => {
                self.lower_locals(std::slice::from_ref(binding), body, env)
            }
            TypedExpr::Block { bindings, body, .. } => self.lower_locals(bindings, body, env),
            TypedExpr::Annotated { expr, .. } => self.lower_expr(expr, env),
        }
    }

    /// One operand of a multi-evaluation-point position: atoms stay inline,
    /// everything else becomes a let-temp (the explicit evaluation-order
    /// contract — [`crate::core`]).
    fn lower_operand(&mut self, e: &TypedE, env: &mut LowerEnv, lets: &mut Vec<PendingLet>) -> Result<CoreExpr, CoreError> {
        let span = expr_span(e);
        let core = self.lower_expr(e, env)?;
        if self.is_atomic_operand(&core) {
            return Ok(core);
        }
        let local = self.fresh_local("");
        let name = format!("_t{local}");
        lets.push(PendingLet { local, name: name.clone(), value: core, span });
        let ty = self.conv_top(&e.ty, span)?;
        Ok(CoreExpr::Var { local, name, ty, span })
    }

    /// Atomic = pure and order-free (module docs): literals, unit, local
    /// reads, immutable-global reads, pure references and nullary-constructor
    /// references. Mutable-global reads are deliberately NOT atomic (a read
    /// must never slide past a temped store).
    fn is_atomic_operand(&self, core: &CoreExpr) -> bool {
        match core {
            CoreExpr::Unit { .. }
            | CoreExpr::Int { .. }
            | CoreExpr::Char { .. }
            | CoreExpr::Bool { .. }
            | CoreExpr::Str { .. }
            | CoreExpr::Var { .. }
            | CoreExpr::FuncRef { .. }
            | CoreExpr::BuiltinRef { .. }
            | CoreExpr::ExternRef { .. }
            | CoreExpr::CtorNullary { .. } => true,
            CoreExpr::GlobalRead { global, .. } => !self.globals[*global as usize].mutable,
            _ => false,
        }
    }

    fn lower_var_ref(
        &mut self,
        e: &TypedE,
        target: &RefTarget,
        ty: CoreType,
        span: Span,
        env: &mut LowerEnv,
    ) -> Result<CoreExpr, CoreError> {
        match target {
            RefTarget::Local { slot } => {
                let info = env.get(*slot)?;
                match info {
                    SlotInfo::Mono { local, name } => Ok(CoreExpr::Var { local, name, ty, span }),
                    SlotInfo::Poly { scheme, instances, name, .. } => {
                        let inst = self.resolve_poly_instance(&scheme, &instances, &e.ty, span, &name)?;
                        match inst {
                            InstRef::LocFn(fid) => Ok(CoreExpr::FuncRef { func: fid, ty, span }),
                            InstRef::LocValue(l) => Ok(CoreExpr::Var { local: l, name, ty, span }),
                            _ => Err(CoreError::new(span, "internal: unexpected local instance kind")),
                        }
                    }
                }
            }
            RefTarget::Top { id, .. } => {
                let kind = self.prog.top_values[*id as usize].kind;
                if kind == RefKind::Extern {
                    let eid = *self
                        .extern_by_top
                        .get(id)
                        .ok_or_else(|| CoreError::new(span, "internal: extern without registration"))?;
                    return Ok(CoreExpr::ExternRef { extern_id: eid, ty, span });
                }
                let inst = self.ensure_top_instance(*id, &e.ty, span)?;
                match inst {
                    InstRef::TopFn(fid) => Ok(CoreExpr::FuncRef { func: fid, ty, span }),
                    InstRef::TopValue(gid) => Ok(CoreExpr::GlobalRead { global: gid, ty, span }),
                    _ => Err(CoreError::new(span, "internal: unexpected local instance kind")),
                }
            }
            RefTarget::MutableGlobal { id, .. } => {
                let gid = *self
                    .mono_globals
                    .get(id)
                    .ok_or_else(|| CoreError::new(span, "internal: mutable global without cell"))?;
                Ok(CoreExpr::GlobalRead { global: gid, ty, span })
            }
            RefTarget::Extern { id, .. } => {
                let eid = *self
                    .extern_by_top
                    .get(id)
                    .ok_or_else(|| CoreError::new(span, "internal: extern without registration"))?;
                Ok(CoreExpr::ExternRef { extern_id: eid, ty, span })
            }
            RefTarget::Ctor(info) => {
                // A nullary constructor as a value (M2 rejects bare non-nullary).
                let (inst, tag) = self.core_ctor_inst_tag(&ty, info, span)?;
                Ok(CoreExpr::CtorNullary { adt: inst, tag, ty, span })
            }
            RefTarget::Builtin { name } => {
                let bid = self.ensure_conv_builtin(name, ty.clone(), span)?;
                Ok(CoreExpr::BuiltinRef { builtin: bid, ty, span })
            }
        }
    }

    fn lower_list(&mut self, items: &[TypedE], ty: CoreType, span: Span, env: &mut LowerEnv) -> Result<CoreExpr, CoreError> {
        let inst = self.list_inst_of(&ty, span)?;
        let (nil_tag, cons_tag) = self.list_tags(inst, span)?;
        let mut lets = vec![];
        let mut elems = Vec::with_capacity(items.len());
        for it in items {
            elems.push(self.lower_operand(it, env, &mut lets)?);
        }
        // Right-associative cons chain; elements were evaluated left to
        // right. Cells allocate innermost-first when M4 emits post-order.
        let mut cur = CoreExpr::CtorNullary { adt: inst, tag: nil_tag, ty: ty.clone(), span };
        for f in elems.into_iter().rev() {
            cur = CoreExpr::CtorConstruct { adt: inst, tag: cons_tag, fields: vec![f, cur], ty: ty.clone(), span };
        }
        Ok(wrap_lets(lets, cur, ty))
    }

    fn lower_unary(&mut self, op: UnaryOp, operand: &TypedE, ty: CoreType, span: Span, env: &mut LowerEnv) -> Result<CoreExpr, CoreError> {
        match op {
            UnaryOp::Neg => {
                // Fold a negated integer literal (M2 range-checked the negated
                // value); everything else stays an explicit Neg at the width.
                if let TypedExpr::Int { value, .. } = &operand.node {
                    let v = *value;
                    if v == i128::MIN || v == i128::MAX {
                        return Err(CoreError::new(span, "internal: out-of-range integer literal"));
                    }
                    return Ok(CoreExpr::Int { value: -v, ty, span });
                }
                if ty.as_int().is_none() {
                    return Err(CoreError::new(span, "internal: unary `-` on a non-integer"));
                }
                let v = self.lower_expr(operand, env)?;
                Ok(CoreExpr::Neg { ty, value: Box::new(v), span })
            }
            UnaryOp::Not => {
                let v = self.lower_expr(operand, env)?;
                Ok(CoreExpr::Not { value: Box::new(v), ty, span })
            }
        }
    }

    fn lower_binary(&mut self, op: ABinOp, lhs: &TypedE, rhs: &TypedE, ty: CoreType, span: Span, env: &mut LowerEnv) -> Result<CoreExpr, CoreError> {
        match op {
            ABinOp::Pipe => {
                // `x |> f` = `f x`: the left operand evaluates first (LTR).
                let mut lets = vec![];
                let l = self.lower_operand(lhs, env, &mut lets)?;
                let head_res = self.resolve_head_callee(rhs, &rhs.ty, None, &mut lets, span, env)?;
                let app = match head_res {
                    HeadResolution::Convert { from, to } => {
                        CoreExpr::Convert { from, to, value: Box::new(l), ty: ty.clone(), span }
                    }
                    HeadResolution::Callee(cs) => {
                        CoreExpr::App { callee: cs, args: vec![l], tail: TailMark::NonTail, ty: ty.clone(), span }
                    }
                };
                Ok(wrap_lets(lets, app, ty))
            }
            ABinOp::Eq | ABinOp::Ne => {
                let cmp_ty = self.conv_top(&lhs.ty, expr_span(lhs))?;
                // Defensive re-check (M2 + instantiation checks are the real
                // gates; this pins the invariant at the node).
                if !is_eq_safe(&cmp_ty) {
                    return Err(CoreError::new(
                        span,
                        format!(
                            "this comparison requires an equality-safe type, but `{}` contains a function value or the opaque `file` handle",
                            describe_type(&cmp_ty)
                        ),
                    ));
                }
                let mut lets = vec![];
                let l = self.lower_operand(lhs, env, &mut lets)?;
                let r = self.lower_operand(rhs, env, &mut lets)?;
                let eq = CoreExpr::Eq {
                    cmp_ty,
                    negated: op == ABinOp::Ne,
                    lhs: Box::new(l),
                    rhs: Box::new(r),
                    ty: CoreType::Bool,
                    span,
                };
                Ok(wrap_lets(lets, eq, CoreType::Bool))
            }
            ABinOp::Lt | ABinOp::Le | ABinOp::Gt | ABinOp::Ge => {
                let cop = map_cmpop(op).expect("comparison op");
                let dom_ty = self.conv_top(&lhs.ty, expr_span(lhs))?;
                let domain = match &dom_ty {
                    CoreType::Int(t) => CoreOrdered::Int(*t),
                    CoreType::Char => CoreOrdered::Char,
                    CoreType::String => CoreOrdered::String,
                    _ => {
                        return Err(CoreError::new(
                            span,
                            format!(
                                "this comparison requires an ordered type (integer, `char` or `string`), but `{}` is not",
                                describe_type(&dom_ty)
                            ),
                        ))
                    }
                };
                let mut lets = vec![];
                let l = self.lower_operand(lhs, env, &mut lets)?;
                let r = self.lower_operand(rhs, env, &mut lets)?;
                let ord = CoreExpr::Ord {
                    op: cop,
                    domain,
                    lhs: Box::new(l),
                    rhs: Box::new(r),
                    ty: CoreType::Bool,
                    span,
                };
                Ok(wrap_lets(lets, ord, CoreType::Bool))
            }
            ABinOp::And | ABinOp::Or => {
                // Short-circuit: the sub-expressions stay inside the node —
                // the RHS must NOT be evaluated when the LHS determines the
                // result (no effects, no traps — M4 task 10 witness).
                let lop = if op == ABinOp::And { CoreLogicOp::And } else { CoreLogicOp::Or };
                let l = self.lower_expr(lhs, env)?;
                let r = self.lower_expr(rhs, env)?;
                Ok(CoreExpr::ShortCircuit {
                    op: lop,
                    lhs: Box::new(l),
                    rhs: Box::new(r),
                    ty: CoreType::Bool,
                    span,
                })
            }
            _ => {
                // arithmetic / bitwise / shift at the concrete width
                let bop = map_binop(op)
                    .ok_or_else(|| CoreError::new(span, format!("internal: unknown operator `{}`", op.symbol())))?;
                if ty.as_int().is_none() {
                    return Err(CoreError::new(
                        span,
                        format!("internal: `{}` operand is not an integer", op.symbol()),
                    ));
                }
                let mut lets = vec![];
                let l = self.lower_operand(lhs, env, &mut lets)?;
                let r = self.lower_operand(rhs, env, &mut lets)?;
                Ok(wrap_lets(lets, CoreExpr::Bin { op: bop, ty: ty.clone(), lhs: Box::new(l), rhs: Box::new(r), span }, ty))
            }
        }
    }

    fn lower_app(
        &mut self,
        e: &TypedE,
        ty: CoreType,
        head_use: &UType,
        env: &mut LowerEnv,
    ) -> Result<CoreExpr, CoreError> {
        let span = expr_span(e);
        let (head, args, callee): (&TypedE, &[TypedE], Option<&Callee>) = match &e.node {
            TypedExpr::App { head, args, callee, .. } => (head, args, callee.as_ref()),
            _ => return Err(CoreError::new(span, "internal: lower_app on a non-application")),
        };
        // Constructor application: tag + packed fields (never a call).
        if let Some(Callee::Ctor(info)) = callee {
            return self.lower_ctor_app(info, args, ty, span, env);
        }
        let mut lets: Vec<PendingLet> = vec![];
        let head_res = self.resolve_head_callee(head, head_use, callee, &mut lets, span, env)?;
        match head_res {
            HeadResolution::Convert { from, to } => {
                if args.len() != 1 {
                    return Err(CoreError::new(
                        span,
                        format!("internal: conversion applied to {} argument(s)", args.len()),
                    ));
                }
                // Defensive endpoint check against the typed nodes.
                let arg_ty = self.conv_top(&args[0].ty, expr_span(&args[0]))?;
                let want_from = scalar_core(from);
                let want_to = scalar_core(to);
                if self.interner.id_of(&arg_ty) != self.interner.id_of(&want_from)
                    || self.interner.id_of(&ty) != self.interner.id_of(&want_to)
                {
                    return Err(CoreError::new(
                        span,
                        "internal: conversion endpoints do not match the typed application",
                    ));
                }
                let v = self.lower_operand(&args[0], env, &mut lets)?;
                let cv = CoreExpr::Convert { from, to, value: Box::new(v), ty: ty.clone(), span };
                Ok(wrap_lets(lets, cv, ty))
            }
            HeadResolution::Callee(cs) => {
                let mut arg_ops = Vec::with_capacity(args.len());
                for a in args {
                    arg_ops.push(self.lower_operand(a, env, &mut lets)?);
                }
                let app = CoreExpr::App { callee: cs, args: arg_ops, tail: TailMark::NonTail, ty: ty.clone(), span };
                Ok(wrap_lets(lets, app, ty))
            }
        }
    }

    fn lower_ctor_app(
        &mut self,
        info: &Arc<CtorInfo>,
        args: &[TypedE],
        ty: CoreType,
        span: Span,
        env: &mut LowerEnv,
    ) -> Result<CoreExpr, CoreError> {
        if args.len() != 1 {
            return Err(CoreError::new(
                span,
                format!("internal: constructor `{}` applied to {} argument group(s)", info.name, args.len()),
            ));
        }
        let (inst, tag) = self.core_ctor_inst_tag(&ty, info, span)?;
        let arity = info.arity();
        let mut lets = vec![];
        let fields: Vec<CoreExpr> = if arity <= 1 {
            vec![self.lower_operand(&args[0], env, &mut lets)?]
        } else if let TypedExpr::Tuple { items, .. } = &args[0].node {
            if items.len() != arity {
                return Err(CoreError::new(
                    span,
                    format!("internal: constructor `{}` takes {arity} field(s)", info.name),
                ));
            }
            let mut fs = Vec::with_capacity(items.len());
            for it in items {
                fs.push(self.lower_operand(it, env, &mut lets)?);
            }
            fs
        } else {
            // A tuple-typed value passed as the field bundle: extract the
            // fields from it (uniform semantics with the syntactic form).
            // The bundle must live in a local: an atom that is not already a
            // reference (e.g. an immutable-global read) is temped here.
            let bundle = self.lower_operand(&args[0], env, &mut lets)?;
            let bl = match bundle {
                CoreExpr::Var { local, .. } => local,
                other => {
                    let l = self.fresh_local("b");
                    lets.push(PendingLet {
                        local: l,
                        name: "_b".to_string(),
                        value: other,
                        span: expr_span(&args[0]),
                    });
                    l
                }
            };
            let bty = self.conv_top(&args[0].ty, expr_span(&args[0]))?;
            let items = match &bty {
                CoreType::Tuple(items) => items.clone(),
                _ => {
                    return Err(CoreError::new(
                        span,
                        format!("internal: constructor `{}` bundle is not a tuple", info.name),
                    ))
                }
            };
            if items.len() != arity {
                return Err(CoreError::new(
                    span,
                    format!("internal: constructor `{}` takes {arity} field(s)", info.name),
                ));
            }
            (0..arity)
                .map(|i| {
                    CoreExpr::Project {
                        target: bl,
                        kind: CoreProject::TupleField { index: i },
                        ty: items[i].clone(),
                        span,
                    }
                })
                .collect()
        };
        let c = CoreExpr::CtorConstruct { adt: inst, tag, fields, ty: ty.clone(), span };
        Ok(wrap_lets(lets, c, ty))
    }

    /// Resolve an application head (App callee or `|>` right operand) to a
    /// Core callee or a conversion.
    fn resolve_head_callee(
        &mut self,
        head: &TypedE,
        use_ty: &UType,
        callee: Option<&Callee>,
        lets: &mut Vec<PendingLet>,
        span: Span,
        env: &mut LowerEnv,
    ) -> Result<HeadResolution, CoreError> {
        let eff: Option<Callee> = match callee {
            Some(c) => Some(c.clone()),
            None => match &peel_annotated(head).node {
                TypedExpr::Var { target, .. } => Some(target.callee()),
                TypedExpr::Qualified { ns, member, .. } => {
                    Some(Callee::Namespace { ns: ns.clone(), member: member.clone() })
                }
                _ => None,
            },
        };
        match eff {
            Some(Callee::Top { id }) => {
                let kind = self.prog.top_values[id as usize].kind;
                match kind {
                    RefKind::Extern => Ok(HeadResolution::Callee(CoreCallee::Extern {
                        extern_id: *self
                            .extern_by_top
                            .get(&id)
                            .ok_or_else(|| CoreError::new(span, "internal: extern without registration"))?,
                    })),
                    RefKind::MutableGlobal => {
                        let gid = *self
                            .mono_globals
                            .get(&id)
                            .ok_or_else(|| CoreError::new(span, "internal: mutable global without cell"))?;
                        Ok(HeadResolution::Callee(self.global_value_callee(gid, span, lets)))
                    }
                    RefKind::TopValue => {
                        let inst = self.ensure_top_instance(id, use_ty, span)?;
                        match inst {
                            InstRef::TopFn(fid) => Ok(HeadResolution::Callee(CoreCallee::Func { func: fid })),
                            InstRef::TopValue(gid) => {
                                Ok(HeadResolution::Callee(self.global_value_callee(gid, span, lets)))
                            }
                            _ => Err(CoreError::new(span, "internal: unexpected local instance kind")),
                        }
                    }
                    _ => Err(CoreError::new(span, "internal: unexpected top-level kind in head position")),
                }
            }
            Some(Callee::MutableGlobal { id }) => {
                let gid = *self
                    .mono_globals
                    .get(&id)
                    .ok_or_else(|| CoreError::new(span, "internal: mutable global without cell"))?;
                Ok(HeadResolution::Callee(self.global_value_callee(gid, span, lets)))
            }
            Some(Callee::Extern { id }) => Ok(HeadResolution::Callee(CoreCallee::Extern {
                extern_id: *self
                    .extern_by_top
                    .get(&id)
                    .ok_or_else(|| CoreError::new(span, "internal: extern without registration"))?,
            })),
            Some(Callee::Local { slot }) => {
                let info = env.get(slot)?;
                match info {
                    SlotInfo::Mono { local, .. } => Ok(HeadResolution::Callee(CoreCallee::Value { local })),
                    SlotInfo::Poly { scheme, instances, name, .. } => {
                        let inst = self.resolve_poly_instance(&scheme, &instances, use_ty, span, &name)?;
                        match inst {
                            InstRef::LocFn(fid) => Ok(HeadResolution::Callee(CoreCallee::Func { func: fid })),
                            InstRef::LocValue(l) => Ok(HeadResolution::Callee(CoreCallee::Value { local: l })),
                            _ => Err(CoreError::new(span, "internal: unexpected local instance kind")),
                        }
                    }
                }
            }
            Some(Callee::Namespace { ns, member }) => {
                let hty = self.conv_top(use_ty, span)?;
                let bid = self.ensure_ns_builtin(&ns, &member, hty, span)?;
                Ok(HeadResolution::Callee(CoreCallee::Builtin { builtin: bid }))
            }
            Some(Callee::Builtin { name }) => {
                // M5: reserved `__ml8_*` primitives are runtime targets —
                // head position lowers to a direct builtin call (the same
                // shape as the namespace-member builtin path).
                if crate::stdlib::is_primitive(&name) {
                    let hty = self.conv_top(use_ty, span)?;
                    let bid = self.ensure_primitive_builtin(&name, hty, span)?;
                    Ok(HeadResolution::Callee(CoreCallee::Builtin { builtin: bid }))
                } else {
                    let (from, to) = parse_conversion(&name)
                        .ok_or_else(|| CoreError::new(span, format!("unknown builtin conversion `{name}`")))?;
                    Ok(HeadResolution::Convert { from, to })
                }
            }
            Some(Callee::Ctor(_)) => Err(CoreError::new(
                span,
                "internal: constructor as a head outside application",
            )),
            None => {
                // Computed head: lower it, always into a temp (it evaluates
                // before the arguments — source order).
                let h = self.lower_expr(head, env)?;
                let l = self.fresh_local("h");
                lets.push(PendingLet { local: l, name: "_h".to_string(), value: h, span: expr_span(head) });
                Ok(HeadResolution::Callee(CoreCallee::Value { local: l }))
            }
        }
    }

    /// Read a global cell into a fresh temp and return the value callee for it.
    fn global_value_callee(&mut self, gid: GlobalId, span: Span, lets: &mut Vec<PendingLet>) -> CoreCallee {
        let l = self.fresh_local("g");
        let gty = self.globals[gid as usize].ty.clone();
        lets.push(PendingLet {
            local: l,
            name: "_g".to_string(),
            value: CoreExpr::GlobalRead { global: gid, ty: gty, span },
            span,
        });
        CoreCallee::Value { local: l }
    }

    fn lower_if(&mut self, ti: &TypedIf, ty: CoreType, span: Span, env: &mut LowerEnv) -> Result<CoreExpr, CoreError> {
        // Source-order lowering; assembly folds the elif chain into nested
        // Ifs (innermost first).
        let cond = self.lower_expr(&ti.cond, env)?;
        let then_b = self.lower_expr(&ti.then_branch, env)?;
        let mut elif_conds = vec![];
        let mut elif_thens = vec![];
        for (c, b) in ti.elifs.iter() {
            elif_conds.push(self.lower_expr(c, env)?);
            elif_thens.push(self.lower_expr(b, env)?);
        }
        let else_b = self.lower_expr(&ti.else_branch, env)?;
        let mut acc = else_b;
        for (c, b) in elif_conds.into_iter().rev().zip(elif_thens.into_iter().rev()) {
            acc = CoreExpr::If {
                cond: Box::new(c),
                then_branch: Box::new(b),
                else_branch: Box::new(acc),
                ty: ty.clone(),
                span,
            };
        }
        Ok(CoreExpr::If {
            cond: Box::new(cond),
            then_branch: Box::new(then_b),
            else_branch: Box::new(acc),
            ty,
            span,
        })
    }

    fn lower_match(
        &mut self,
        scrutinee: &TypedE,
        arms: &[TypedArm],
        ty: CoreType,
        span: Span,
        env: &mut LowerEnv,
    ) -> Result<CoreExpr, CoreError> {
        let scrut_core = self.lower_expr(scrutinee, env)?;
        let existing = match &scrut_core {
            CoreExpr::Var { local, .. } => Some(*local),
            _ => None,
        };
        let (scrut_local, scrut_wrap) = match existing {
            Some(l) => (l, None),
            None => {
                let l = self.fresh_local("s");
                (l, Some(scrut_core))
            }
        };
        let mut core_arms = Vec::with_capacity(arms.len());
        for arm in arms {
            let mut steps = vec![];
            let mut binds = vec![];
            let mark = env.mark();
            self.lower_pat_steps(&arm.pat, scrut_local, env, &mut steps, &mut binds)?;
            let body = self.lower_expr(&arm.body, env)?;
            env.rollback(mark);
            core_arms.push(CoreArm { steps, binds, body, span: arm.span });
        }
        let m = CoreExpr::Match { scrut: scrut_local, arms: core_arms, ty: ty.clone(), span };
        Ok(match scrut_wrap {
            Some(val) => CoreExpr::Let {
                local: scrut_local,
                name: "_s".to_string(),
                value: Box::new(val),
                body: Box::new(m),
                ty,
                span,
            },
            None => m,
        })
    }

    fn lower_lambda(
        &mut self,
        params: &[TypedPat],
        body: &TypedE,
        ty: &CoreType,
        span: Span,
        env: &mut LowerEnv,
    ) -> Result<CoreExpr, CoreError> {
        let mark = env.mark();
        let lowered = self.lower_function_core(params, body, ty, env, span);
        env.rollback(mark);
        let (ps, body_core, ret) = lowered?;
        Ok(CoreExpr::Lambda { params: ps, ret, body: Box::new(body_core), ty: ty.clone(), span })
    }

    // -- local bindings -----------------------------------------------------------

    /// Lower a block/let-in: bindings in source order become let-temp chains
    /// around the body. Monomorphic bindings lower inline; polymorphic ones
    /// are specialized per concrete type by scanning the rest of the scope
    /// (module docs — the local mirror of top-level monomorphization).
    fn lower_locals(
        &mut self,
        bindings: &[TypedBinding],
        body: &TypedE,
        env: &mut LowerEnv,
    ) -> Result<CoreExpr, CoreError> {
        let mut pending: Vec<PendingLet> = vec![];
        let scope_mark = env.mark();
        for (i, b) in bindings.iter().enumerate() {
            if b.scheme.quantified.is_empty() {
                // Monomorphic local: inline value (or lambda for function-form).
                let local = self.fresh_local(&b.name);
                let init = if function_form(b) {
                    self.build_lambda_value(b, env)?
                } else {
                    self.lower_expr(&b.rhs, env)?
                };
                env.bind(b.slot, SlotInfo::Mono { local, name: b.name.clone() });
                pending.push(PendingLet { local, name: b.name.clone(), value: init, span: b.span });
            } else {
                // Polymorphic local: one instance per concrete type used.
                let uses = self.scan_uses(b.slot, bindings, i + 1, body);
                let mut instances: HashMap<Vec<TypeId>, InstRef> = HashMap::new();
                for (use_ty, use_span) in uses {
                    self.ensure_local_instance(b, &use_ty, use_span, env, &mut pending, &mut instances)?;
                }
                env.bind(
                    b.slot,
                    SlotInfo::Poly {
                        scheme: b.scheme.clone(),
                        instances,
                        name: b.name.clone(),
                        binding: std::rc::Rc::new(b.clone()),
                    },
                );
                // Zero-use polymorphic locals emit nothing (the documented
                // caveat: an effectful polymorphic initializer is not a
                // guaranteed feature — plan M3 design notes).
            }
        }
        let body_ty = self.conv_top(&body.ty, expr_span(body))?;
        let body_core = self.lower_expr(body, env)?;
        let result = wrap_lets(pending, body_core, body_ty);
        env.rollback(scope_mark);
        Ok(result)
    }

    /// Build the lambda VALUE for a monomorphic function-form local binding
    /// (`let f x = …` / `let f = fun x -> …`): parameters destructured into
    /// entry lets inside the lambda body.
    fn build_lambda_value(&mut self, b: &TypedBinding, env: &mut LowerEnv) -> Result<CoreExpr, CoreError> {
        let fun_ty = self.conv_top(&b.scheme.ty, b.span)?;
        let span = b.span;
        let (param_pats, body_expr) = if !b.params.is_empty() {
            (b.params.as_slice(), b.rhs.as_ref())
        } else if let TypedExpr::Fun { params, body, .. } = &b.rhs.node {
            (params.as_slice(), body.as_ref())
        } else {
            return Err(CoreError::new(
                span,
                format!("internal: `{}` is function-form without parameters or a lambda RHS", b.name),
            ));
        };
        let mark = env.mark();
        let lowered = self.lower_function_core(param_pats, body_expr, &fun_ty, env, span);
        env.rollback(mark);
        let (ps, body_core, ret) = lowered?;
        Ok(CoreExpr::Lambda { params: ps, ret, body: Box::new(body_core), ty: fun_ty, span })
    }

    /// Lookup-or-create one local instance of a polymorphic local binding at
    /// the concrete type implied by `use_ty`. Function-form instances become
    /// named records (`ml8_loc_…`, bodies lowered inline — lexical scoping
    /// means the env here is complete for them); value-form instances become
    /// hoisted temps at the binding position.
    fn ensure_local_instance(
        &mut self,
        b: &TypedBinding,
        use_ty: &UType,
        span: Span,
        env: &mut LowerEnv,
        pending: &mut Vec<PendingLet>,
        instances: &mut HashMap<Vec<TypeId>, InstRef>,
    ) -> Result<(), CoreError> {
        let mut binds: HashMap<u32, UType> = HashMap::new();
        self.match_scheme(&b.scheme.ty, use_ty, &mut binds, span, &b.name)?;
        let mut args = vec![];
        let mut extra: Sigma = Sigma::new();
        for &q in &b.scheme.quantified {
            let raw = binds
                .get(&q)
                .ok_or_else(|| CoreError::new(span, format!("internal: scheme variable of `{}` unmatched", b.name)))?;
            let c = {
                let mut memo = HashMap::new();
                self.conv_walk(raw, &mut memo, span)?
            };
            extra.insert(q, c.clone());
            args.push(c);
        }
        self.check_instantiation(&b.scheme, &args, &b.name, span)?;
        let ids: Vec<TypeId> = args.iter().map(|a| self.interner.id_of(a)).collect();
        if instances.contains_key(&ids) {
            return Ok(());
        }
        let inst_ty = {
            let mut memo = HashMap::new();
            self.conv_walk(use_ty, &mut memo, span)?
        };
        let sigma_merged: Sigma = self
            .sigma
            .iter()
            .chain(extra.iter())
            .map(|(k, v)| (*k, v.clone()))
            .collect();
        // F2 (re-entrant registration): the initializer/body below lowers
        // under `sigma_merged`, and uses of ENCLOSING polymorphic slots inside
        // it resolve against that extended sigma — while their binding-position
        // pre-scan registered instances under the earlier sigma, so the
        // concretised types (and keys) can differ. Scan this initializer for
        // enclosing poly-slot uses now and register the instances the extended
        // sigma concretises, so lowering-time resolution finds them; the
        // `resolve_poly_instance` error stays as the backstop. Only on the
        // fresh-creation path (an existing instance was created under the very
        // same sigma: equal keys ⇒ equal concrete args ⇒ equal sigma effect).
        {
            let saved_sigma = std::mem::replace(&mut self.sigma, sigma_merged.clone());
            let r = self.prescan_outer_poly(&b.rhs, env, pending, b.slot);
            self.sigma = saved_sigma;
            r?;
        }
        if function_form(b) {
            let label = format!(
                "ml8_loc_{}_{}{}",
                self.next_loc_label,
                esc(&b.name),
                self.label_args(&args)
            );
            self.next_loc_label += 1;
            let param_count = if !b.params.is_empty() {
                b.params.len()
            } else if let TypedExpr::Fun { params, .. } = &b.rhs.node {
                params.len()
            } else {
                return Err(CoreError::new(
                    span,
                    format!("internal: `{}` is function-form without parameters or a lambda RHS", b.name),
                ));
            };
            let ret = peel_fun(&inst_ty, param_count, span, &b.name)?;
            let fid = self.functions.len() as FnId;
            self.functions.push(CoreFn {
                id: fid,
                label,
                name: b.name.clone(),
                kind: CoreFnKind::Local { slot: b.slot },
                params: vec![],
                ret,
                body: None,
                type_args: args.clone(),
                decl_idx: self.cur_decl_idx,
                span: b.span,
                // Placeholder: M3b (closure/arity analysis) recomputes the
                // full ABI — arity, shape, captures, saves_hl, frame padding.
                abi: CoreFnAbi::direct_placeholder(0),
            });
            let saved_sigma = std::mem::replace(&mut self.sigma, sigma_merged);
            let mark = env.mark();
            let lowered = if !b.params.is_empty() {
                self.lower_function_core(b.params.as_slice(), &b.rhs, &inst_ty, env, span)
            } else if let TypedExpr::Fun { params, body, .. } = &b.rhs.node {
                self.lower_function_core(params.as_slice(), body.as_ref(), &inst_ty, env, span)
            } else {
                Err(CoreError::new(
                    span,
                    format!("internal: `{}` has no function body shape", b.name),
                ))
            };
            env.rollback(mark);
            self.sigma = saved_sigma;
            let (ps, body_core, _ret) = lowered?;
            let rec = &mut self.functions[fid as usize];
            rec.params = ps;
            rec.body = Some(Box::new(body_core));
            instances.insert(ids, InstRef::LocFn(fid));
            Ok(())
        } else {
            let local = self.fresh_local(&b.name);
            let name = format!("{}#{}", b.name, instances.len());
            let init = {
                let saved_sigma = std::mem::replace(&mut self.sigma, sigma_merged);
                let r = self.lower_expr(&b.rhs, env);
                self.sigma = saved_sigma;
                r?
            };
            pending.push(PendingLet { local, name: name.clone(), value: init, span: b.span });
            instances.insert(ids, InstRef::LocValue(local));
            Ok(())
        }
    }

    /// F2 re-entrant registration: scan `e` (the initializer/body about to
    /// lower under the current `self.sigma` — the extended sigma) for uses of
    /// enclosing polymorphic slots, and register into each slot's map the
    /// instances those uses concretise under the extended sigma. Key
    /// computation is the one [`MonoCtx::instance_ids`] — the same computation
    /// [`MonoCtx::resolve_poly_instance`] performs during lowering — so
    /// resolution finds them (structural invariant: identical concrete
    /// instantiation ⇒ identical key ⇒ shared instance; different ⇒ distinct).
    /// The binding being ensured (`skip_slot`) is excluded: a self-scan is
    /// meaningless, and registrations strictly descend the binding order, so
    /// the recursion terminates.
    fn prescan_outer_poly(
        &mut self,
        e: &TypedE,
        env: &mut LowerEnv,
        pending: &mut Vec<PendingLet>,
        skip_slot: u32,
    ) -> Result<(), CoreError> {
        let slots = env.poly_slots(skip_slot);
        for (slot, scheme, name, binding) in slots {
            let mut uses = vec![];
            self.scan_expr(e, slot, &mut uses);
            if uses.is_empty() {
                continue;
            }
            // Pass 1 — what the extended sigma concretises that the map lacks.
            let mut missing: Vec<(UType, Span)> = vec![];
            for (use_ty, use_span) in &uses {
                let ids = self.instance_ids(&scheme, use_ty, *use_span, &name)?;
                let have = match env.slots.get(&slot) {
                    Some(SlotInfo::Poly { instances, .. }) => instances.contains_key(&ids),
                    _ => false,
                };
                if !have {
                    missing.push((use_ty.clone(), *use_span));
                }
            }
            if missing.is_empty() {
                continue;
            }
            // Pass 2 — create the missing instances. The map is taken out of
            // `env` so the recursive creation can borrow `env` itself; a
            // value-form instance's hoisted temp joins the current binding
            // block's pending chain (discovery order — documented; pure
            // initialisers are unaffected observationally).
            let mut map = env.take_poly_instances(slot).expect("poly slot enumerated above");
            for (use_ty, use_span) in missing {
                let ids = self.instance_ids(&scheme, &use_ty, use_span, &name)?;
                if map.contains_key(&ids) {
                    continue;
                }
                self.ensure_local_instance(&binding, &use_ty, use_span, env, pending, &mut map)?;
            }
            env.put_poly_instances(slot, map);
        }
        Ok(())
    }

    /// The instance key of a use site: the scheme's quantified variables
    /// matched against the use type, converted under the current sigma. The
    /// single computation shared by every registration path (binding-position
    /// scan, F2 prescan) and by resolution — deterministically ordered.
    fn instance_ids(
        &mut self,
        scheme: &Scheme,
        use_ty: &UType,
        span: Span,
        name: &str,
    ) -> Result<Vec<TypeId>, CoreError> {
        let mut binds: HashMap<u32, UType> = HashMap::new();
        self.match_scheme(&scheme.ty, use_ty, &mut binds, span, name)?;
        let mut ids = Vec::with_capacity(scheme.quantified.len());
        for &q in &scheme.quantified {
            let raw = binds
                .get(&q)
                .ok_or_else(|| CoreError::new(span, format!("internal: scheme variable of `{name}` unmatched")))?;
            let c = {
                let mut memo = HashMap::new();
                self.conv_walk(raw, &mut memo, span)?
            };
            ids.push(self.interner.id_of(&c));
        }
        Ok(ids)
    }

    /// Resolve a reference to a polymorphic local slot at its use-site type
    /// (the instance was created by the binding-position scan — or, for uses
    /// inside an instance initializer/body lowered under an extended sigma, by
    /// the re-entrant prescan registration).
    fn resolve_poly_instance(
        &mut self,
        scheme: &Scheme,
        instances: &HashMap<Vec<TypeId>, InstRef>,
        use_ty: &UType,
        span: Span,
        name: &str,
    ) -> Result<InstRef, CoreError> {
        let ids = self.instance_ids(scheme, use_ty, span, name)?;
        instances.get(&ids).copied().ok_or_else(|| {
            CoreError::new(
                span,
                format!("internal: no monomorphized instance recorded for `{name}` at this use site"),
            )
        })
    }

    /// Collect the use sites of a local slot in the rest of its scope
    /// (subsequent bindings + the final body), in walk order.
    fn scan_uses(&self, slot: u32, bindings: &[TypedBinding], from: usize, body: &TypedE) -> Vec<(UType, Span)> {
        let mut out = vec![];
        for b in bindings.iter().skip(from) {
            self.scan_expr(&b.rhs, slot, &mut out);
        }
        self.scan_expr(body, slot, &mut out);
        out
    }

    fn scan_expr(&self, e: &TypedE, slot: u32, out: &mut Vec<(UType, Span)>) {
        // Use-site collection: a matching Var leaf records (type, span);
        // every other node contributes its children. Patterns are not
        // expressions — arm bodies carry the references.
        if let TypedExpr::Var { target: RefTarget::Local { slot: s }, .. } = &e.node {
            if *s == slot {
                out.push((e.ty.clone(), expr_span(e)));
                return;
            }
        }
        match &e.node {
            TypedExpr::Unit(_)
            | TypedExpr::Int { .. }
            | TypedExpr::Str { .. }
            | TypedExpr::Char { .. }
            | TypedExpr::Bool { .. }
            | TypedExpr::Qualified { .. }
            | TypedExpr::Var { .. } => {}
            TypedExpr::Tuple { items, .. } | TypedExpr::List { items, .. } => {
                for it in items {
                    self.scan_expr(it, slot, out);
                }
            }
            TypedExpr::App { head, args, .. } => {
                // An App head referencing the scanned slot instantiates it at
                // the synthesized full head type (the head cell's own ty was
                // mutated to the result during inference — see synth_head_ty).
                let head_is_use = matches!(
                    &peel_annotated(head).node,
                    TypedExpr::Var { target: RefTarget::Local { slot: s }, .. } if *s == slot
                );
                if head_is_use {
                    out.push((synth_head_ty(args, &e.ty), expr_span(e)));
                } else {
                    self.scan_expr(head, slot, out);
                }
                for a in args {
                    self.scan_expr(a, slot, out);
                }
            }
            TypedExpr::Cons { head, tail, .. } => {
                self.scan_expr(head, slot, out);
                self.scan_expr(tail, slot, out);
            }
            TypedExpr::Unary { operand, .. } => self.scan_expr(operand, slot, out),
            TypedExpr::Binary { lhs, rhs, .. } => {
                self.scan_expr(lhs, slot, out);
                self.scan_expr(rhs, slot, out);
            }
            TypedExpr::Assign { value, .. } => self.scan_expr(value, slot, out),
            TypedExpr::Sequence { lhs, rhs, .. } => {
                self.scan_expr(lhs, slot, out);
                self.scan_expr(rhs, slot, out);
            }
            TypedExpr::If(ti) => {
                self.scan_expr(&ti.cond, slot, out);
                self.scan_expr(&ti.then_branch, slot, out);
                for (c, b) in ti.elifs.iter() {
                    self.scan_expr(c, slot, out);
                    self.scan_expr(b, slot, out);
                }
                self.scan_expr(&ti.else_branch, slot, out);
            }
            TypedExpr::Match { scrutinee, arms, .. } => {
                self.scan_expr(scrutinee, slot, out);
                for arm in arms {
                    self.scan_expr(&arm.body, slot, out);
                }
            }
            TypedExpr::Fun { body, .. } => self.scan_expr(body, slot, out),
            TypedExpr::LetIn { binding, body, .. } => {
                self.scan_expr(&binding.rhs, slot, out);
                self.scan_expr(body, slot, out);
            }
            TypedExpr::Block { bindings, body, .. } => {
                for b in bindings {
                    self.scan_expr(&b.rhs, slot, out);
                }
                self.scan_expr(body, slot, out);
            }
            TypedExpr::Annotated { expr, .. } => self.scan_expr(expr, slot, out),
        }
    }

    /// Destructure an irrefutable parameter pattern into entry lets + env
    /// bindings (module docs: M2 guarantees parameter patterns are
    /// irrefutable, so constructor patterns need field extraction only — no
    /// tag test).
    fn destructure_param(
        &mut self,
        pat: &TypedPat,
        value: LocalId,
        env: &mut LowerEnv,
        lets: &mut Vec<PendingLet>,
    ) -> Result<(), CoreError> {
        let span = pat_span(pat);
        match &pat.node {
            TPat::Wild(_) | TPat::Unit(_) => Ok(()),
            TPat::Var { name, slot, .. } => {
                env.bind(*slot, SlotInfo::Mono { local: value, name: name.clone() });
                Ok(())
            }
            TPat::As { pat: inner, name, slot, .. } => {
                self.destructure_param(inner, value, env, lets)?;
                env.bind(*slot, SlotInfo::Mono { local: value, name: name.clone() });
                Ok(())
            }
            TPat::Annotated { pat: inner, .. } => self.destructure_param(inner, value, env, lets),
            TPat::Tuple { items, .. } => {
                for (i, it) in items.iter().enumerate() {
                    let out = self.fresh_local("");
                    let ity = self.conv_top(&it.ty, pat_span(it))?;
                    lets.push(PendingLet {
                        local: out,
                        name: format!(".{i}"),
                        value: CoreExpr::Project {
                            target: value,
                            kind: CoreProject::TupleField { index: i },
                            ty: ity,
                            span,
                        },
                        span,
                    });
                    self.destructure_param(it, out, env, lets)?;
                }
                Ok(())
            }
            TPat::Ctor { ctor, args, .. } => {
                let ct = self.conv_top(&pat.ty, span)?;
                let (inst, tag) = self.core_ctor_inst_tag(&ct, ctor, span)?;
                for (i, a) in args.iter().enumerate() {
                    let out = self.fresh_local("");
                    let aty = self.conv_top(&a.ty, pat_span(a))?;
                    lets.push(PendingLet {
                        local: out,
                        name: format!(".{i}"),
                        value: CoreExpr::Project {
                            target: value,
                            kind: CoreProject::CtorField { adt: inst, tag, index: i },
                            ty: aty,
                            span,
                        },
                        span,
                    });
                    self.destructure_param(a, out, env, lets)?;
                }
                Ok(())
            }
            TPat::LitInt { .. }
            | TPat::Char { .. }
            | TPat::Str { .. }
            | TPat::Bool { .. }
            | TPat::List { .. }
            | TPat::Cons { .. } => Err(CoreError::new(
                span,
                "internal: refutable pattern in parameter position — M2 should have rejected it",
            )),
        }
    }

    /// Lower one match-arm pattern into explicit steps + bindings against the
    /// scrutinee temp (the [`crate::core`] match contract: tag/field tests and
    /// extractions M4 lowers without type information).
    fn lower_pat_steps(
        &mut self,
        pat: &TypedPat,
        value: LocalId,
        env: &mut LowerEnv,
        steps: &mut Vec<CoreStep>,
        binds: &mut Vec<CoreBind>,
    ) -> Result<(), CoreError> {
        let span = pat_span(pat);
        match &pat.node {
            TPat::Wild(_) | TPat::Unit(_) => Ok(()),
            TPat::Var { name, slot, .. } => {
                env.bind(*slot, SlotInfo::Mono { local: value, name: name.clone() });
                let ty = self.conv_top(&pat.ty, span)?;
                binds.push(CoreBind { name: name.clone(), local: value, ty, span });
                Ok(())
            }
            TPat::LitInt { value: lit, .. } => {
                let ct = self.conv_top(&pat.ty, span)?;
                let ity = ct.as_int().ok_or_else(|| {
                    CoreError::new(span, "internal: integer literal pattern on a non-integer")
                })?;
                steps.push(CoreStep::TestIntEq { value, ty: ity, lit: *lit, span });
                Ok(())
            }
            TPat::Char { value: v, .. } => {
                steps.push(CoreStep::TestCharEq { value, lit: *v, span });
                Ok(())
            }
            TPat::Bool { value: v, .. } => {
                steps.push(CoreStep::TestBoolEq { value, lit: *v, span });
                Ok(())
            }
            TPat::Str { value: bytes, .. } => {
                if bytes.len() > u16::MAX as usize {
                    return Err(CoreError::new(span, "string pattern too long"));
                }
                let sid = self.ensure_str_static(bytes)?;
                steps.push(CoreStep::TestStrEq { value, static_id: sid, len: bytes.len() as u16, span });
                Ok(())
            }
            TPat::Ctor { ctor, args, .. } => {
                let ct = self.conv_top(&pat.ty, span)?;
                let (inst, tag) = self.core_ctor_inst_tag(&ct, ctor, span)?;
                steps.push(CoreStep::TestTag { value, adt: inst, tag, span });
                for (i, a) in args.iter().enumerate() {
                    let out = self.fresh_local("");
                    let aty = self.conv_top(&a.ty, pat_span(a))?;
                    steps.push(CoreStep::ExtractCtorField {
                        out,
                        value,
                        adt: inst,
                        tag,
                        index: i,
                        ty: aty,
                        span,
                    });
                    self.lower_pat_steps(a, out, env, steps, binds)?;
                }
                Ok(())
            }
            TPat::Tuple { items, .. } => {
                for (i, it) in items.iter().enumerate() {
                    let out = self.fresh_local("");
                    let ity = self.conv_top(&it.ty, pat_span(it))?;
                    steps.push(CoreStep::ExtractTupleField { out, value, index: i, ty: ity, span });
                    self.lower_pat_steps(it, out, env, steps, binds)?;
                }
                Ok(())
            }
            TPat::List { items, .. } => {
                let ct = self.conv_top(&pat.ty, span)?;
                let inst = self.list_inst_of(&ct, span)?;
                let (nil_tag, cons_tag) = self.list_tags(inst, span)?;
                let mut cur = value;
                for it in items.iter() {
                    steps.push(CoreStep::TestTag { value: cur, adt: inst, tag: cons_tag, span });
                    let head = self.fresh_local("");
                    let hty = self.conv_top(&it.ty, pat_span(it))?;
                    steps.push(CoreStep::ExtractCtorField {
                        out: head,
                        value: cur,
                        adt: inst,
                        tag: cons_tag,
                        index: 0,
                        ty: hty,
                        span,
                    });
                    self.lower_pat_steps(it, head, env, steps, binds)?;
                    let tail = self.fresh_local("");
                    steps.push(CoreStep::ExtractCtorField {
                        out: tail,
                        value: cur,
                        adt: inst,
                        tag: cons_tag,
                        index: 1,
                        ty: ct.clone(),
                        span,
                    });
                    cur = tail;
                }
                steps.push(CoreStep::TestTag { value: cur, adt: inst, tag: nil_tag, span });
                Ok(())
            }
            TPat::Cons { head, tail, .. } => {
                let ct = self.conv_top(&pat.ty, span)?;
                let inst = self.list_inst_of(&ct, span)?;
                let (_, cons_tag) = self.list_tags(inst, span)?;
                steps.push(CoreStep::TestTag { value, adt: inst, tag: cons_tag, span });
                let h = self.fresh_local("");
                let hty = self.conv_top(&head.ty, pat_span(head))?;
                steps.push(CoreStep::ExtractCtorField {
                    out: h,
                    value,
                    adt: inst,
                    tag: cons_tag,
                    index: 0,
                    ty: hty,
                    span,
                });
                self.lower_pat_steps(head, h, env, steps, binds)?;
                let t = self.fresh_local("");
                steps.push(CoreStep::ExtractCtorField {
                    out: t,
                    value,
                    adt: inst,
                    tag: cons_tag,
                    index: 1,
                    ty: ct.clone(),
                    span,
                });
                self.lower_pat_steps(tail, t, env, steps, binds)?;
                Ok(())
            }
            TPat::As { pat: inner, name, slot, .. } => {
                self.lower_pat_steps(inner, value, env, steps, binds)?;
                env.bind(*slot, SlotInfo::Mono { local: value, name: name.clone() });
                let ty = self.conv_top(&pat.ty, span)?;
                binds.push(CoreBind { name: name.clone(), local: value, ty, span });
                Ok(())
            }
            TPat::Annotated { pat: inner, .. } => self.lower_pat_steps(inner, value, env, steps, binds),
        }
    }
}
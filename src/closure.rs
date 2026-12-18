//! Closure conversion / lambda lifting / arity analysis + tail-call marks
//! (M3b — IMPLEMENTATION-PLAN M3 task 3; DESIGN-BRIEF §3.2/§3.3/§3.6).
//!
//! # Input / output
//!
//! Consumes the [`CoreProgram`] of [`crate::mono::lower_to_core`] and returns
//! the closure-converted program:
//!
//! - **No un-lifted lambdas**: every [`CoreExpr::Lambda`] becomes a lifted
//!   top-level function instance ([`CoreFnKind::Lifted`], shape
//!   [`CoreFnShape::Direct`]) plus, for value uses, a
//!   [`CoreExpr::ClosureConstruct`] record node. The output contains function
//!   definitions + closure-creation nodes + direct/indirect call nodes only;
//!   captures are explicit; spans are preserved; the result is deterministic
//!   (same input → byte-identical `Debug` output).
//! - **Arity analysis**: saturated uses of statically known functions become
//!   direct n-ary calls with **no closure allocation**; partial applications,
//!   escaping functions and higher-order values become closure records whose
//!   `code` is a generated unary **stage wrapper**
//!   ([`CoreFnKind::Wrapper`], shape [`CoreFnShape::Closure`]).
//! - **Tail-call marks**: every [`CoreExpr::App`] carries its [`TailMark`] —
//!   verified through `if`, `let`, blocks/sequences and `match` arms returning
//!   tail results; marks never reorder evaluation.
//! - **ABI metadata**: every instance gets its [`CoreFnAbi`] (arity, shape,
//!   capture layout, `saves_hl`, `max_out_args` frame padding, `frame_cells`)
//!   — the M4 frame-sizing contract (brief §3.6; [`crate::rc`] refreshes
//!   `frame_cells` after it may add let temps).
//!
//! # Lifting scheme (the unary closure convention, §3.6)
//!
//! A lambda with parameters `[p1..pn]` and free variables `[f1..fm]` lifts
//! to a **direct** function with parameters `[f1..fm, p1..pn]` — the free
//! variables keep their existing [`LocalId`]s, so the lifted body's
//! references resolve unchanged and **saturated call sites pass the free-var
//! values as leading cells with no record**. A lambda in a value position
//! becomes `ClosureConstruct { code: stage(f, 0), captures: [f1..fm] }` — a
//! closure record (header + `code : u16` + captures packed, brief §3.3).
//!
//! # Staged wrappers (partial application / escaping)
//!
//! For a target `T` with prefix `m` (free-var cells) and original arity `n`,
//! a record representing "`T` applied to `p` arguments" (`0 ≤ p < n`) carries
//! captures `[f1..fm, a1..ap]` and `code = stage(T, p)` — a generated unary
//! wrapper with parameters exactly `[env, x]` (the hidden env cell first,
//! §3.6). `stage(T, p)(env, x)`:
//!
//! - if `p + 1 < n`: builds the `stage(T, p+1)` record — captures are the
//!   `m + p` values read back from the env cell
//!   ([`CoreProject::ClosureField`]) plus `x`;
//! - if `p + 1 == n`: **direct saturated call** `T(f1..fm, a1..ap, x)` —
//!   marked [`TailMark::DirectTail`] (the wrapper's own tail position).
//!
//! So `f a` of arity 2 yields a unary closure taking `b` that direct-calls
//! `f a b`, and escaping `f` yields the staged unary wrappers — the brief's
//! example shapes. Trigger points: partial applications of known functions /
//! builtins / externs, escaping lambdas, and `FuncRef`/`BuiltinRef`/`ExternRef`
//! values that survive refinement.
//!
//! # Refinement (no allocation where the target is statically known)
//!
//! - `let g = f` (a function reference): the binding **aliases away** — `g`
//!   is recorded as a known target; head uses go through the arity analysis
//!   (saturated → direct), value uses materialise the stage-0 record at the
//!   use site. Aliases chain through `let h = g`.
//! - `let g = <lambda>` (or a stage-0 record): the lambda lifts WITHOUT
//!   materialising — `g` is tracked as a known closure instance; an
//!   application `g args` with `args.len() == n` refines to the **direct
//!   call** `T(f1..fm, args…)` (the free-var cells are in scope — same
//!   `LocalId`s; an aliased free var materialises); when `g` then has no
//!   remaining reference, the binding is dropped whole — the record (and its
//!   stage wrappers) are never generated, so a saturated lambda alias
//!   allocates nothing and emits no dead code.
//! - Calls through locals holding closure records that are **not** refined
//!   stay indirect ([`CoreCallee::Value`] → [`TailMark::IndirectTail`]);
//!   partial applications through tracked locals also stay indirect (the
//!   runtime staging handles them). This is the conservative fallback the
//!   plan prescribes; it is sound by construction.
//!
//! A free variable that is itself an aliased function reference has no cell
//! at the lift/call site, so its capture/cell expression **materialises the
//! record** there instead of reading a local (functions carry no identity
//! semantics in v1, so fresh records are interchangeable).
//!
//! # Local instances (`CoreFnKind::Local`)
//!
//! A polymorphic local instance's body was lowered with the enclosing scope,
//! so it can reference outer locals. Those free variables become **leading
//! parameters with the same `LocalId`s** (the same trick as lifted lambdas):
//! every call site passes their values as leading cells (saturated → direct,
//! no allocation) and value materialisation captures them into the record.
//!
//! # Builtins and externs (M5 handoff)
//!
//! Builtin (`ml8_ns_…` / `ml8_builtin_…`) and extern (`ml8_extern_…`) targets
//! keep their saturated direct calls direct — the labels are the M5/runtime
//! interface. Partial applications and escaping uses generate stage wrappers
//! (`ml8_wrap_b{bid}_{p}` / `ml8_wrap_x{eid}_{p}`) with the same staged
//! convention; the wrapper labels are deterministic and documented in the
//! [`crate::core`] mangling table. Builtin arity is the arrow count of the
//! recorded concrete signature (mono synthesises head types from
//! args + result, so every observation carries the full signature).
//!
//! # Tail positions
//!
//! `tail` propagates through `let` bodies, sequence RHS, `if` branches and
//! `match` arm bodies (a tail result). Everything else — operands, conditions,
//! scrutinees, `let` values, short-circuit operands (conservative: a skipped
//! RHS complicates the mark and no acceptance shape needs it) — is non-tail.
//! Global initialisers are never tail (their result is stored). Lambda bodies
//! are their own tail context (the lifted function's exit).
//!
//! # Determinism
//!
//! Function bodies are transformed in id order, initialisers in `inits`
//! order, lifts and wrappers in encounter order; every label embeds its
//! creation counter or target id + stage; hash maps are lookup-only. The
//! same input produces a byte-identical program (Debug-comparable).
//!
//! # Stack discipline (F4 — corrected)
//!
//! Source AST nesting is ≤ 256 (the M1 guard), but lowering EXPANDS shapes:
//! a flat list literal `[e1; …; eN]` becomes a right-nested cons chain N deep
//! in Core — the one unbounded-depth shape. This pass therefore:
//!
//! - transforms constructor chains ITERATIVELY (`tx_ctor_chain` via
//!   `ctor_chain_spine` — recursion depth is O(1) in the chain length), and
//!   every scanning walker is iterative (explicit stacks);
//! - enforces [`crate::core::CORE_DEPTH_LIMIT`] up front with a positioned
//!   diagnostic (a backstop for recursive drop glue / derived `Debug`, not an
//!   overflow crutch).
//!
//! What remains recursive is bounded by the AST budget (let chains, branch
//! nesting, match arms) times a small per-level expansion — safe on the
//! scoped 32 MiB worker in debug builds. **M4 inherits this discipline**: it
//! receives programs of at most [`crate::core::CORE_DEPTH_LIMIT`] Core depth
//! and must keep its own per-node recursion within that bound or handle
//! chains iteratively.

use std::collections::{HashMap, HashSet};

use crate::core::{
    AdtInstId, BuiltinId, CoreArm, CoreCallee, CoreError, CoreExpr, CoreFn, CoreFnAbi, CoreFnKind,
    CoreFnShape, CoreParam, CoreProgram, CoreProject, CoreStep, CoreType, ExternId, FnId, IntTy,
    LocalId, TailMark, TypeIndex,
};

use crate::span::Span;

// ---------------------------------------------------------------------------
// Targets and generation state
// ---------------------------------------------------------------------------

/// A statically known call target for the arity analysis.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Target {
    Func(FnId),
    Builtin(BuiltinId),
    Extern(ExternId),
}

impl Target {
    fn tag(self) -> u8 {
        match self {
            Target::Func(_) => 0,
            Target::Builtin(_) => 1,
            Target::Extern(_) => 2,
        }
    }
    fn id(self) -> u32 {
        match self {
            Target::Func(f) => f,
            Target::Builtin(b) => b,
            Target::Extern(e) => e,
        }
    }
    fn callee(self) -> CoreCallee {
        match self {
            Target::Func(f) => CoreCallee::Func { func: f },
            Target::Builtin(b) => CoreCallee::Builtin { builtin: b },
            Target::Extern(e) => CoreCallee::Extern { extern_id: e },
        }
    }
}

/// What a `let`-bound local resolves to during transformation.
#[derive(Clone, Copy)]
enum Binding {
    /// `let g = f …` — an alias of a statically known target (the binding
    /// itself emits no code; value uses materialise, head uses refine).
    Ref(Target),
    /// `let g = <stage-0 closure record>` (or a lifted lambda bound directly)
    /// — a tracked closure instance representing "target applied to 0
    /// arguments": any application refines through the target's arity analysis
    /// (saturated → direct call, partial → staged record), and the record
    /// materialises lazily (only if the binding survives).
    ClosureInst { target: Target },
}

/// Generated-wrapper facts (keyed by the wrapper's FnId).
#[derive(Clone, Copy)]
struct StageInfo {
    target: Target,
    /// Prefix length `m` (free-var cells; 0 for builtin/extern targets).
    m: usize,
    /// Stage `p`: original arguments already applied (record captures
    /// `[f1..fm, a1..ap]`).
    p: usize,
}

/// Free-variable facts of a direct instance whose leading parameters are
/// captures (local instances and lifted lambdas).
#[derive(Clone, Default)]
struct PrefixInfo {
    locals: Vec<LocalId>,
    tys: Vec<CoreType>,
}

impl PrefixInfo {
    fn len(&self) -> usize {
        self.locals.len()
    }
}

/// Escape an identifier fragment for mangling (mirror of `crate::mono`).
fn esc(name: &str) -> String {
    name.replace('_', "__")
}

/// Cells an argument of this type occupies on the DE frame (32-bit takes
/// two cells, brief §3.6).
fn arg_cells(ty: &CoreType) -> u16 {
    match ty {
        CoreType::Int(IntTy::I32) | CoreType::Int(IntTy::U32) => 2,
        _ => 1,
    }
}

/// Peel a concrete function type into its argument types and result.
fn peel_arrow_tys(ty: &CoreType, span: Span, what: &str) -> Result<(Vec<CoreType>, CoreType), CoreError> {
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

/// Fold `tyargs` into a right-associated function type ending at `ret`.
fn fold_fun(mut tyargs: Vec<CoreType>, ret: CoreType) -> CoreType {
    let mut acc = ret;
    while let Some(a) = tyargs.pop() {
        acc = CoreType::fun(a, acc);
    }
    acc
}

/// Is this expression a pure atom (safe to duplicate/drop)? Literals, local
/// reads, pure references, nullary-constructor references and closure-record
/// constructions (pure allocations).
fn is_pure_atom(e: &CoreExpr) -> bool {
    matches!(
        e,
        CoreExpr::Unit { .. }
            | CoreExpr::Int { .. }
            | CoreExpr::Char { .. }
            | CoreExpr::Bool { .. }
            | CoreExpr::Str { .. }
            | CoreExpr::Var { .. }
            | CoreExpr::FuncRef { .. }
            | CoreExpr::BuiltinRef { .. }
            | CoreExpr::ExternRef { .. }
            | CoreExpr::CtorNullary { .. }
            | CoreExpr::ClosureConstruct { .. }
    )
}

// ---------------------------------------------------------------------------
// Local-reference scan (free-variable computation + validation)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq)]
enum RefKind {
    Read,
    Bind,
}

#[derive(Clone)]
struct RefRec {
    local: LocalId,
    kind: RefKind,
    /// For reads: the best available source name/type/span (used to build
    /// capture parameters). Reads that reference a local by id only (env
    /// heads, scrutinees, extractions, projections) carry derived types where
    /// the node evidence provides them; `None` only when nothing recovers it
    /// (the lift paths report a clean diagnostic in that case — never a
    /// panic).
    name: Option<String>,
    ty: Option<CoreType>,
    span: Option<Span>,
}

/// The concrete type of an ADT instance, recovered by reverse lookup over the
/// interned types (step/node evidence carries only the instance id).
fn adt_type_of(prog: &CoreProgram, inst: AdtInstId) -> Option<CoreType> {
    let idx = TypeIndex::new(&prog.types, &prog.adts);
    prog.types
        .iter()
        .find(|e| matches!(e.ty, CoreType::Adt(_, _)) && idx.adt_inst(&e.ty) == Some(inst))
        .map(|e| e.ty.clone())
}

/// Derive a match's scrutinee type from its step evidence: the concrete test
/// kinds pin it exactly (int width / char / bool / string / ADT instance).
fn scrutinee_type(arms: &[CoreArm], prog: &CoreProgram) -> Option<CoreType> {
    for arm in arms {
        for s in &arm.steps {
            match s {
                CoreStep::TestIntEq { ty, .. } => return Some(CoreType::Int(*ty)),
                CoreStep::TestCharEq { .. } => return Some(CoreType::Char),
                CoreStep::TestBoolEq { .. } => return Some(CoreType::Bool),
                CoreStep::TestStrEq { .. } => return Some(CoreType::String),
                CoreStep::TestTag { adt, .. } => {
                    if let Some(t) = adt_type_of(prog, *adt) {
                        return Some(t);
                    }
                }
                CoreStep::ExtractCtorField { .. } | CoreStep::ExtractTupleField { .. } => {}
            }
        }
    }
    None
}

/// Scan one expression: record every local read and every local binder.
/// `lambdas_as_binds` binds nested lambda parameters too — true for
/// pre-transformation scans (the input still has `Lambda` nodes), false for
/// post-transformation scans (lifted bodies have none).
///
/// ITERATIVE (explicit stack — F4): deep constructor chains (flat list
/// literals) must never drive recursion here; the visit order is exactly the
/// natural recursive pre-order (children in written order; match arms emit
/// their step reads before their body).
fn scan_refs(e: &CoreExpr, out: &mut Vec<RefRec>, lambdas_as_binds: bool, prog: &CoreProgram) {
    enum Item<'a> {
        E(&'a CoreExpr),
        /// One match arm's steps: the step evidence carries the scrutinee's
        /// type, so id-only reads (tests/extractions) get enriched types
        /// instead of losing them (F2 nested-lambda regression).
        Steps(&'a CoreArm, Option<CoreType>),
    }
    let mut stack: Vec<Item<'_>> = vec![Item::E(e)];
    while let Some(item) = stack.pop() {
        let e: &CoreExpr = match item {
            Item::Steps(arm, scrut_ty) => {
                scan_arm_steps(arm, scrut_ty, out);
                continue;
            }
            Item::E(x) => x,
        };
        match e {
            CoreExpr::Var { local, name, ty, span } => out.push(RefRec {
                local: *local,
                kind: RefKind::Read,
                name: Some(name.clone()),
                ty: Some(ty.clone()),
                span: Some(*span),
            }),
            CoreExpr::Project { target, kind, .. } => {
                // A projection reads THROUGH the target block: a constructor
                // field's ADT instance pins the target's type (reverse
                // lookup); a tuple field does not.
                let ty = match kind {
                    CoreProject::CtorField { adt, .. } => adt_type_of(prog, *adt),
                    CoreProject::TupleField { .. } => None,
                    CoreProject::ClosureField { .. } => None,
                };
                out.push(RefRec { local: *target, kind: RefKind::Read, name: None, ty, span: None });
            }
            CoreExpr::Match { scrut, arms, .. } => {
                let scrut_ty = scrutinee_type(arms, prog);
                out.push(RefRec {
                    local: *scrut,
                    kind: RefKind::Read,
                    name: None,
                    ty: scrut_ty.clone(),
                    span: None,
                });
                // Per arm: step reads, then the body — pushed in reverse so
                // the pop order is Steps(arm0), Body(arm0), Steps(arm1), …
                for arm in arms.iter().rev() {
                    stack.push(Item::E(&arm.body));
                    stack.push(Item::Steps(arm, scrut_ty.clone()));
                }
            }
            CoreExpr::App { callee, args, .. } => {
                if let CoreCallee::Value { local } = callee {
                    // The env head's type is derivable: arguments + result.
                    let mut head = e.ty().clone();
                    for a in args.iter().rev() {
                        head = CoreType::fun(a.ty().clone(), head);
                    }
                    out.push(RefRec {
                        local: *local,
                        kind: RefKind::Read,
                        name: None,
                        ty: Some(head),
                        span: None,
                    });
                }
                for a in args.iter().rev() {
                    stack.push(Item::E(a));
                }
            }
            CoreExpr::Lambda { params, body, .. } => {
                if lambdas_as_binds {
                    for p in params {
                        out.push(RefRec { local: p.local, kind: RefKind::Bind, name: None, ty: None, span: None });
                    }
                }
                stack.push(Item::E(body));
            }
            CoreExpr::Let { local, value, body, .. } => {
                out.push(RefRec { local: *local, kind: RefKind::Bind, name: None, ty: None, span: None });
                stack.push(Item::E(body));
                stack.push(Item::E(value));
            }
            CoreExpr::ClosureConstruct { captures, .. } => {
                for c in captures.iter().rev() {
                    stack.push(Item::E(c));
                }
            }
            CoreExpr::Sequence { lhs, rhs, .. } => {
                stack.push(Item::E(rhs));
                stack.push(Item::E(lhs));
            }
            CoreExpr::If { cond, then_branch, else_branch, .. } => {
                stack.push(Item::E(else_branch));
                stack.push(Item::E(then_branch));
                stack.push(Item::E(cond));
            }
            CoreExpr::Assign { value, .. } => stack.push(Item::E(value)),
            CoreExpr::CtorConstruct { fields, .. } | CoreExpr::TupleConstruct { fields, .. } => {
                for f in fields.iter().rev() {
                    stack.push(Item::E(f));
                }
            }
            CoreExpr::Retain { value, .. } | CoreExpr::Release { value, .. } | CoreExpr::Move { value, .. } => {
                stack.push(Item::E(value))
            }
            CoreExpr::Convert { value, .. } | CoreExpr::Not { value, .. } | CoreExpr::Neg { value, .. } => {
                stack.push(Item::E(value))
            }
            CoreExpr::Bin { lhs, rhs, .. }
            | CoreExpr::ShortCircuit { lhs, rhs, .. }
            | CoreExpr::Eq { lhs, rhs, .. }
            | CoreExpr::Ord { lhs, rhs, .. } => {
                stack.push(Item::E(rhs));
                stack.push(Item::E(lhs));
            }
            _ => {}
        }
    }
}

/// One match arm's step reads, enriched with the scrutinee type and the
/// extraction chain (an extraction `value` is either the scrutinee or an
/// earlier extraction output of the SAME arm — whose type the step records).
fn scan_arm_steps(arm: &CoreArm, scrut_ty: Option<CoreType>, out: &mut Vec<RefRec>) {
    // out-local → type, chained through the arm's extraction steps.
    let mut outs: HashMap<LocalId, CoreType> = HashMap::new();
    for s in &arm.steps {
        match s {
            CoreStep::TestTag { value, .. }
            | CoreStep::TestIntEq { value, .. }
            | CoreStep::TestCharEq { value, .. }
            | CoreStep::TestBoolEq { value, .. }
            | CoreStep::TestStrEq { value, .. } => out.push(RefRec {
                local: *value,
                kind: RefKind::Read,
                name: None,
                ty: outs.get(value).cloned().or_else(|| scrut_ty.clone()),
                span: None,
            }),
            CoreStep::ExtractCtorField { out: o, value, ty, .. } | CoreStep::ExtractTupleField { out: o, value, ty, .. } => {
                out.push(RefRec { local: *o, kind: RefKind::Bind, name: None, ty: None, span: None });
                out.push(RefRec {
                    local: *value,
                    kind: RefKind::Read,
                    name: None,
                    ty: outs.get(value).cloned().or_else(|| scrut_ty.clone()),
                    span: None,
                });
                outs.insert(*o, ty.clone());
            }
        }
    }
    // Arm binds alias the scrutinee/extraction locals — no new binder.
}

/// The free variables of `body` relative to `outer_binds` (locals already
/// bound around the region whose free-variables list is computed — e.g. a
/// lambda's own parameters), in first-reference order. Each record carries
/// the best evidence merged across ALL reads of that local (a var read's own
/// type wins over derived id-only reads; any typed read suffices).
fn free_vars(body: &CoreExpr, outer_binds: &HashSet<LocalId>, lambdas_as_binds: bool, prog: &CoreProgram) -> Vec<RefRec> {
    let mut refs = vec![];
    scan_refs(body, &mut refs, lambdas_as_binds, prog);
    let mut binds: HashSet<LocalId> = outer_binds.clone();
    for r in &refs {
        if r.kind == RefKind::Bind {
            binds.insert(r.local);
        }
    }
    // Merge evidence per free local (first-available wins, scan order).
    let mut ev: HashMap<LocalId, RefRec> = HashMap::new();
    for r in &refs {
        if r.kind != RefKind::Read || binds.contains(&r.local) {
            continue;
        }
        let e = ev.entry(r.local).or_insert_with(|| RefRec {
            local: r.local,
            kind: RefKind::Read,
            name: None,
            ty: None,
            span: None,
        });
        if e.name.is_none() {
            e.name = r.name.clone();
        }
        if e.ty.is_none() {
            e.ty = r.ty.clone();
        }
        if e.span.is_none() {
            e.span = r.span;
        }
    }
    // First-reference order over the free locals.
    let mut seen = HashSet::new();
    let mut out = vec![];
    for r in &refs {
        if r.kind == RefKind::Read && !binds.contains(&r.local) && seen.insert(r.local) {
            if let Some(e) = ev.get(&r.local) {
                out.push((*e).clone());
            }
        }
    }
    out
}

/// Does `e` reference this local anywhere (read or callee position)?
fn references_local(e: &CoreExpr, local: LocalId, prog: &CoreProgram) -> bool {
    let mut refs = vec![];
    scan_refs(e, &mut refs, true, prog);
    refs.iter().any(|r| r.local == local)
}

/// The highest local id referenced or bound anywhere in `e`.
fn max_local_id(e: &CoreExpr, prog: &CoreProgram) -> LocalId {
    let mut refs = vec![];
    scan_refs(e, &mut refs, true, prog);
    let mut m: LocalId = 0;
    for r in refs {
        m = m.max(r.local);
    }
    m
}

// ---------------------------------------------------------------------------
// The transformation context
// ---------------------------------------------------------------------------

struct Ctx {
    prog: CoreProgram,
    /// Prefix (free-var) facts per direct instance with leading capture
    /// parameters (local instances + lifted lambdas).
    prefix: HashMap<FnId, PrefixInfo>,
    /// Facts of generated stage wrappers (keyed by wrapper FnId).
    stage_info: HashMap<FnId, StageInfo>,
    /// Wrapper generation cache: `(target tag, target id, stage p)`.
    stage_cache: HashMap<(u8, u32, usize), FnId>,
    next_lift_seq: u32,
    next_wrap_seq: u32,
    /// The enclosing instance/global name (lifted-fn naming).
    cur_name: String,
    cur_decl_idx: usize,
    /// Fresh-local seed: above every local id mono allocated.
    local_seed: LocalId,
    /// Lexical scope of `let`-bound known values during transformation.
    scope: HashMap<LocalId, Binding>,
    scope_undo: Vec<(LocalId, Option<Binding>)>,
}

impl Ctx {
    fn index(&self) -> TypeIndex<'_> {
        TypeIndex::new(&self.prog.types, &self.prog.adts)
    }

    fn fresh_locals(&mut self, n: u32) -> LocalId {
        let base = self.local_seed;
        self.local_seed += n;
        base
    }

    // -- scope helpers ---------------------------------------------------------

    fn mark(&self) -> usize {
        self.scope_undo.len()
    }
    fn bind_scope(&mut self, local: LocalId, b: Binding) {
        let old = self.scope.insert(local, b);
        self.scope_undo.push((local, old));
    }
    fn rollback_scope(&mut self, mark: usize) {
        while self.scope_undo.len() > mark {
            let (local, old) = self.scope_undo.pop().expect("undo log balanced");
            match old {
                Some(b) => {
                    self.scope.insert(local, b);
                }
                None => {
                    self.scope.remove(&local);
                }
            }
        }
    }
    fn lookup(&self, local: LocalId) -> Option<Binding> {
        self.scope.get(&local).copied()
    }

    // -- target facts -------------------------------------------------------------

    /// `(prefix_len m, original_arity n)` of a target.
    fn target_arity(&self, t: Target, span: Span) -> Result<(usize, usize), CoreError> {
        match t {
            Target::Func(fid) => {
                let f = &self.prog.functions[fid as usize];
                let m = self.prefix.get(&fid).map(|p| p.len()).unwrap_or(0);
                if m > f.params.len() {
                    return Err(CoreError::new(span, "internal: prefix longer than the parameter list"));
                }
                Ok((m, f.params.len() - m))
            }
            Target::Builtin(bid) => {
                let b = &self.prog.builtins[bid as usize];
                let (args, _) = peel_arrow_tys(&b.ty, b.span, &format!("builtin `{}`", b.label))?;
                Ok((0, args.len()))
            }
            Target::Extern(eid) => {
                let x = &self.prog.externs[eid as usize];
                let (args, _) = peel_arrow_tys(&x.ty, x.span, &format!("extern `{}`", x.name))?;
                Ok((0, args.len()))
            }
        }
    }

    /// The prefix free-var cell expressions for a target, resolved against
    /// the CURRENT scope: a plain local reads its cell; an aliased function
    /// reference (no cell — the binding aliased away) materialises the
    /// record. Empty for top-level/builtin/extern targets.
    fn prefix_cells(&mut self, t: Target, span: Span) -> Result<Vec<CoreExpr>, CoreError> {
        let fid = match t {
            Target::Func(fid) => fid,
            _ => return Ok(vec![]),
        };
        let pfx = match self.prefix.get(&fid) {
            Some(p) => p.clone(),
            None => return Ok(vec![]),
        };
        let mut out = Vec::with_capacity(pfx.locals.len());
        for (l, ty) in pfx.locals.iter().zip(pfx.tys.iter()) {
            match self.lookup(*l) {
                Some(Binding::Ref(rt)) => out.push(self.materialise(rt, ty, span)?),
                _ => out.push(CoreExpr::Var {
                    local: *l,
                    name: format!("_cap{l}"),
                    ty: ty.clone(),
                    span,
                }),
            }
        }
        Ok(out)
    }

    /// Argument types + result of a target (for wrapper generation).
    fn target_signature(&self, t: Target, span: Span) -> Result<(Vec<CoreType>, CoreType), CoreError> {
        match t {
            Target::Func(fid) => {
                let f = &self.prog.functions[fid as usize];
                let tys: Vec<CoreType> = f.params.iter().map(|p| p.ty.clone()).collect();
                Ok((tys, f.ret.clone()))
            }
            Target::Builtin(bid) => {
                let b = &self.prog.builtins[bid as usize];
                peel_arrow_tys(&b.ty, span, &format!("builtin `{}`", b.label))
            }
            Target::Extern(eid) => {
                let x = &self.prog.externs[eid as usize];
                peel_arrow_tys(&x.ty, span, &format!("extern `{}`", x.name))
            }
        }
    }

    // -- wrapper generation ---------------------------------------------------------

    /// Lookup-or-create the stage wrapper `stage(target, p)`.
    fn stage_for(&mut self, target: Target, p: usize, span: Span) -> Result<FnId, CoreError> {
        let key = (target.tag(), target.id(), p);
        if let Some(&fid) = self.stage_cache.get(&key) {
            return Ok(fid);
        }
        let (m, n) = self.target_arity(target, span)?;
        if p >= n {
            return Err(CoreError::new(
                span,
                format!("internal: stage {p} of a {n}-ary target is saturated — no wrapper needed"),
            ));
        }
        // Generate the next stage FIRST (this stage's body references its id);
        // the stage index strictly increases, so this terminates.
        let next_code = if p + 1 < n { Some(self.stage_for(target, p + 1, span)?) } else { None };
        let (all_tys, ret) = self.target_signature(target, span)?;
        if m + p >= all_tys.len() {
            return Err(CoreError::new(span, "internal: stage capture layout out of range"));
        }
        // Capture types of this stage's record: [prefix(m), applied(p)].
        let mut cap_tys: Vec<CoreType> = Vec::with_capacity(m + p);
        if let Target::Func(fid) = target {
            if let Some(pfx) = self.prefix.get(&fid) {
                cap_tys.extend(pfx.tys.iter().cloned());
            }
        }
        cap_tys.extend(all_tys[m..m + p].iter().cloned());
        debug_assert_eq!(cap_tys.len(), m + p);

        let base = self.fresh_locals(2);
        let env_local = base;
        let x_local = base + 1;

        // The record type this wrapper is entered through: the target applied
        // to `p` original args → the remaining arrow chain.
        let rec_ty = fold_fun(all_tys[m + p..].to_vec(), ret.clone());
        let x_ty = all_tys[m + p].clone();

        // reads: the env record's captures, in layout order.
        let mut reads: Vec<CoreExpr> = (0..m + p)
            .map(|i| CoreExpr::Project {
                target: env_local,
                kind: CoreProject::ClosureField { index: i },
                ty: cap_tys[i].clone(),
                span,
            })
            .collect();
        let x_expr = CoreExpr::Var { local: x_local, name: "x".to_string(), ty: x_ty.clone(), span };
        reads.push(x_expr);

        let body = if let Some(next) = next_code {
            let ty = fold_fun(all_tys[m + p + 1..].to_vec(), ret.clone());
            CoreExpr::ClosureConstruct { code: next, captures: reads, ty, span }
        } else {
            CoreExpr::App {
                callee: target.callee(),
                args: reads,
                tail: TailMark::DirectTail,
                ty: ret.clone(),
                span,
            }
        };
        // The wrapper's declared result type is its OWN body's type: a
        // mid-stage wrapper returns the next stage's record; the final-stage
        // wrapper returns the target's result.
        let body_ty = body.ty().clone();

        let (name, label) = match target {
            Target::Func(fid) => {
                let fname = self.prog.functions[fid as usize].name.clone();
                (format!("{fname}@stage{p}"), format!("ml8_wrap_{fid}_{p}"))
            }
            Target::Builtin(bid) => {
                let b = &self.prog.builtins[bid as usize];
                let nm = if b.primitive {
                    // M5 internal primitive: the label IS the name.
                    b.label.clone()
                } else {
                    match (b.ns.as_ref(), b.member.as_deref(), b.conv) {
                        (Some(ns), Some(mem), _) => format!("{ns}.{mem}"),
                        (None, None, Some((a, c))) => format!("{} to {}", a.name(), c.name()),
                        _ => "?".to_string(),
                    }
                };
                (format!("{nm}@stage{p}"), format!("ml8_wrap_b{bid}_{p}"))
            }
            Target::Extern(eid) => {
                let x = self.prog.externs[eid as usize].name.clone();
                (format!("{x}@stage{p}"), format!("ml8_wrap_x{eid}_{p}"))
            }
        };
        let seq = self.next_wrap_seq;
        self.next_wrap_seq += 1;
        let fid = self.prog.functions.len() as FnId;
        self.prog.functions.push(CoreFn {
            id: fid,
            label,
            name,
            kind: CoreFnKind::Wrapper { seq },
            params: vec![
                CoreParam { name: "_env".to_string(), local: env_local, ty: rec_ty, span },
                CoreParam { name: "x".to_string(), local: x_local, ty: x_ty, span },
            ],
            ret: body_ty,
            body: Some(Box::new(body)),
            type_args: vec![],
            decl_idx: self.cur_decl_idx,
            span,
            abi: CoreFnAbi::direct_placeholder(2),
        });
        self.stage_info.insert(fid, StageInfo { target, m, p });
        self.stage_cache.insert(key, fid);
        Ok(fid)
    }

    /// Materialise a function-value record for `target` at stage 0 (the
    /// escaping / passed-as-value shape).
    fn materialise(&mut self, target: Target, ty: &CoreType, span: Span) -> Result<CoreExpr, CoreError> {
        let code = self.stage_for(target, 0, span)?;
        let captures = self.prefix_cells(target, span)?;
        Ok(CoreExpr::ClosureConstruct { code, captures, ty: ty.clone(), span })
    }

    // -- lambda lifting ---------------------------------------------------------------

    /// Lift one lambda (already transformed) into a direct function instance.
    /// Takes the lambda's parameter list / result type as small owned values
    /// (never the lambda node itself — cloning a body with a deep chain would
    /// recurse). Returns the lifted instance's FnId and its original parameter
    /// count; the stage-0 record is materialised lazily by the caller (a
    /// saturated lambda alias that is dropped must not generate dead wrappers).
    fn lift_lambda(
        &mut self,
        params: &[CoreParam],
        ret: &CoreType,
        body_tx: CoreExpr,
        span: Span,
    ) -> Result<(FnId, usize), CoreError> {
        // Free vars of the TRANSFORMED body (nested lambdas are already
        // lifted; their capture refs are Var reads and count as free).
        let own_binds: HashSet<LocalId> = params.iter().map(|p| p.local).collect();
        let fvs = free_vars(&body_tx, &own_binds, false, &self.prog);
        let seq = self.next_lift_seq;
        self.next_lift_seq += 1;
        let mut new_params: Vec<CoreParam> = Vec::with_capacity(fvs.len() + params.len());
        let mut fv_tys: Vec<CoreType> = Vec::with_capacity(fvs.len());
        for r in &fvs {
            let ty = r.ty.clone().ok_or_else(|| {
                CoreError::new(
                    r.span.unwrap_or(span),
                    format!(
                        "internal: free variable {} of lambda `{}` is referenced only through field projections — \
                         its type is not recoverable in Core; reference it through a variable read somewhere in scope",
                        r.local, self.cur_name
                    ),
                )
            })?;
            new_params.push(CoreParam {
                name: r.name.clone().unwrap_or_else(|| format!("_fv{}", r.local)),
                local: r.local,
                ty: ty.clone(),
                span: r.span.unwrap_or(span),
            });
            fv_tys.push(ty);
        }
        new_params.extend(params.iter().cloned());
        let label = format!("ml8_lam_{seq}_{}", esc(&self.cur_name));
        let fid = self.prog.functions.len() as FnId;
        self.prog.functions.push(CoreFn {
            id: fid,
            label,
            name: self.cur_name.clone(),
            kind: CoreFnKind::Lifted { seq },
            params: new_params,
            ret: ret.clone(),
            body: Some(Box::new(body_tx)),
            type_args: vec![],
            decl_idx: self.cur_decl_idx,
            span,
            abi: CoreFnAbi::direct_placeholder(0),
        });
        self.prefix.insert(fid, PrefixInfo { locals: fvs.iter().map(|r| r.local).collect(), tys: fv_tys });
        Ok((fid, params.len()))
    }

    // -- the transform -----------------------------------------------------------------

    fn tx(&mut self, e: &CoreExpr, tail: bool) -> Result<CoreExpr, CoreError> {
        match e {
            CoreExpr::Let { local, name, value, body, ty, span } => {
                // Known-ref alias intercepts: the binding emits no code.
                let alias = match &**value {
                    CoreExpr::FuncRef { func, .. } => Some(Target::Func(*func)),
                    CoreExpr::BuiltinRef { builtin, .. } => Some(Target::Builtin(*builtin)),
                    CoreExpr::ExternRef { extern_id, .. } => Some(Target::Extern(*extern_id)),
                    CoreExpr::Var { local: l, .. } => match self.lookup(*l) {
                        Some(Binding::Ref(t)) => Some(t),
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(t) = alias {
                    let mark = self.mark();
                    self.bind_scope(*local, Binding::Ref(t));
                    let b = self.tx(body, tail)?;
                    self.rollback_scope(mark);
                    return Ok(b);
                }
                // A lambda bound directly: lift WITHOUT materialising — the
                // record is built only if the binding survives (a saturated
                // alias that refines away must not generate dead wrappers).
                // No clone of the lambda node: params/ret are small owned
                // values, the body transforms by reference (a deep chain
                // inside a lambda body must never be deep-cloned).
                if let CoreExpr::Lambda { params, ret, body: lam_body, .. } = &**value {
                    let span_l = value.span();
                    let ty_l = value.ty().clone();
                    let params_c = params.clone();
                    let ret_c = ret.clone();
                    let body_tx = self.tx(lam_body, true)?;
                    let (fid, _n) = self.lift_lambda(&params_c, &ret_c, body_tx, span_l)?;
                    let mark = self.mark();
                    self.bind_scope(*local, Binding::ClosureInst { target: Target::Func(fid) });
                    let b = self.tx(body, tail)?;
                    let survives = references_local(&b, *local, &self.prog);
                    self.rollback_scope(mark);
                    if !survives {
                        return Ok(b);
                    }
                    let v = self.materialise(Target::Func(fid), &ty_l, span_l)?;
                    return Ok(CoreExpr::Let {
                        local: *local,
                        name: name.clone(),
                        value: Box::new(v),
                        body: Box::new(b),
                        ty: ty.clone(),
                        span: *span,
                    });
                }
                let v = self.tx(value, false)?;
                // Tracked closure instance: a stage-0 record with pure captures.
                let tracked = match &v {
                    CoreExpr::ClosureConstruct { code, captures, .. } => {
                        let si = self.stage_info.get(code).copied();
                        let pure = captures.iter().all(is_pure_atom);
                        match si {
                            Some(si) if si.p == 0 && pure => Some(Binding::ClosureInst { target: si.target }),
                            _ => None,
                        }
                    }
                    _ => None,
                };
                let mark = self.mark();
                if let Some(binding) = tracked {
                    self.bind_scope(*local, binding);
                }
                let b = self.tx(body, tail)?;
                if tracked.is_some() {
                    self.rollback_scope(mark);
                    // Dead-binding elimination: the record is pure, and if
                    // nothing references it, drop the whole binding.
                    if !references_local(&b, *local, &self.prog) {
                        return Ok(b);
                    }
                } else {
                    self.rollback_scope(mark);
                }
                Ok(CoreExpr::Let {
                    local: *local,
                    name: name.clone(),
                    value: Box::new(v),
                    body: Box::new(b),
                    ty: ty.clone(),
                    span: *span,
                })
            }
            CoreExpr::Var { local, name, ty, span } => {
                if let Some(Binding::Ref(t)) = self.lookup(*local) {
                    // A value use of an aliased function reference: materialise.
                    return self.materialise(t, ty, *span);
                }
                let _ = (local, name);
                Ok(CoreExpr::Var { local: *local, name: name.clone(), ty: ty.clone(), span: *span })
            }
            CoreExpr::Lambda { params, ret, body, .. } => {
                // A lambda in a plain value position: lift + materialise the
                // stage-0 record immediately (no node clone — see lift_lambda).
                let span = e.span();
                let ty = e.ty().clone();
                let params_c = params.clone();
                let ret_c = ret.clone();
                let body_tx = self.tx(body, true)?;
                let (fid, _n) = self.lift_lambda(&params_c, &ret_c, body_tx, span)?;
                self.materialise(Target::Func(fid), &ty, span)
            }
            CoreExpr::FuncRef { func, ty, span } => self.materialise(Target::Func(*func), ty, *span),
            CoreExpr::BuiltinRef { builtin, ty, span } => self.materialise(Target::Builtin(*builtin), ty, *span),
            CoreExpr::ExternRef { extern_id, ty, span } => self.materialise(Target::Extern(*extern_id), ty, *span),
            CoreExpr::App { callee, args, ty, span, .. } => {
                self.tx_app(callee, args, ty, *span, tail)
            }
            CoreExpr::Sequence { lhs, rhs, ty, span } => Ok(CoreExpr::Sequence {
                lhs: Box::new(self.tx(lhs, false)?),
                rhs: Box::new(self.tx(rhs, tail)?),
                ty: ty.clone(),
                span: *span,
            }),
            CoreExpr::If { cond, then_branch, else_branch, ty, span } => Ok(CoreExpr::If {
                cond: Box::new(self.tx(cond, false)?),
                then_branch: Box::new(self.tx(then_branch, tail)?),
                else_branch: Box::new(self.tx(else_branch, tail)?),
                ty: ty.clone(),
                span: *span,
            }),
            CoreExpr::Match { scrut, arms, ty, span } => {
                let mut new_arms = Vec::with_capacity(arms.len());
                for arm in arms {
                    new_arms.push(CoreArm {
                        steps: arm.steps.clone(),
                        binds: arm.binds.clone(),
                        body: self.tx(&arm.body, tail)?,
                        span: arm.span,
                    });
                }
                Ok(CoreExpr::Match {
                    scrut: *scrut,
                    arms: new_arms,
                    ty: ty.clone(),
                    span: *span,
                })
            }
            CoreExpr::Assign { global, value, ty, span } => Ok(CoreExpr::Assign {
                global: *global,
                value: Box::new(self.tx(value, false)?),
                ty: ty.clone(),
                span: *span,
            }),
            CoreExpr::CtorConstruct { adt, tag, fields, ty, span } => {
                // Chain fast path (F4): right-nested constructor chains — the
                // shape a flat list literal lowers to — transform ITERATIVELY,
                // so tx recursion stays O(non-chain nesting) and a 10,000+
                // element literal never approaches the worker stack budget.
                if let Some(levels) = crate::core::ctor_chain_spine(e) {
                    return self.tx_ctor_chain(&levels);
                }
                Ok(CoreExpr::CtorConstruct {
                    adt: *adt,
                    tag: *tag,
                    fields: self.tx_fields(fields)?,
                    ty: ty.clone(),
                    span: *span,
                })
            }
            CoreExpr::TupleConstruct { fields, ty, span } => Ok(CoreExpr::TupleConstruct {
                fields: self.tx_fields(fields)?,
                ty: ty.clone(),
                span: *span,
            }),
            CoreExpr::Convert { from, to, value, ty, span } => Ok(CoreExpr::Convert {
                from: *from,
                to: *to,
                value: Box::new(self.tx(value, false)?),
                ty: ty.clone(),
                span: *span,
            }),
            CoreExpr::Not { value, ty, span } => Ok(CoreExpr::Not {
                value: Box::new(self.tx(value, false)?),
                ty: ty.clone(),
                span: *span,
            }),
            CoreExpr::Neg { ty, value, span } => Ok(CoreExpr::Neg {
                ty: ty.clone(),
                value: Box::new(self.tx(value, false)?),
                span: *span,
            }),
            CoreExpr::Bin { op, ty, lhs, rhs, span } => Ok(CoreExpr::Bin {
                op: *op,
                ty: ty.clone(),
                lhs: Box::new(self.tx(lhs, false)?),
                rhs: Box::new(self.tx(rhs, false)?),
                span: *span,
            }),
            CoreExpr::ShortCircuit { op, lhs, rhs, ty, span } => Ok(CoreExpr::ShortCircuit {
                op: *op,
                lhs: Box::new(self.tx(lhs, false)?),
                rhs: Box::new(self.tx(rhs, false)?),
                ty: ty.clone(),
                span: *span,
            }),
            CoreExpr::Eq { cmp_ty, negated, lhs, rhs, ty, span } => Ok(CoreExpr::Eq {
                cmp_ty: cmp_ty.clone(),
                negated: *negated,
                lhs: Box::new(self.tx(lhs, false)?),
                rhs: Box::new(self.tx(rhs, false)?),
                ty: ty.clone(),
                span: *span,
            }),
            CoreExpr::Ord { op, domain, lhs, rhs, ty, span } => Ok(CoreExpr::Ord {
                op: *op,
                domain: domain.clone(),
                lhs: Box::new(self.tx(lhs, false)?),
                rhs: Box::new(self.tx(rhs, false)?),
                ty: ty.clone(),
                span: *span,
            }),
            // Leaves and already-lowered nodes.
            CoreExpr::Unit { .. }
            | CoreExpr::Int { .. }
            | CoreExpr::Char { .. }
            | CoreExpr::Bool { .. }
            | CoreExpr::Str { .. }
            | CoreExpr::Project { .. }
            | CoreExpr::GlobalRead { .. }
            | CoreExpr::CtorNullary { .. } => Ok(e.clone()),
            other => Err(CoreError::new(
                other.span(),
                "internal: closure conversion saw a node it does not transform (Lambda must be lifted)",
            )),
        }
    }

    fn tx_fields(&mut self, fields: &[CoreExpr]) -> Result<Vec<CoreExpr>, CoreError> {
        let mut out = Vec::with_capacity(fields.len());
        for f in fields {
            out.push(self.tx(f, false)?);
        }
        Ok(out)
    }

    /// Iterative transform of a right-nested `CtorConstruct` chain (F4):
    /// `levels` is the spine from [`crate::core::ctor_chain_spine`] —
    /// `(node, chain-field position)` pairs from the root down to (but not
    /// including) the innermost constructor node. The innermost node transforms
    /// through the ordinary path (its fields hold no further chain link; any
    /// remaining subtrees are AST-bounded), then the fold rebuilds each level
    /// outward, substituting the folded child. Recursion depth is O(1) in the
    /// chain length.
    fn tx_ctor_chain(&mut self, levels: &[(&CoreExpr, usize)]) -> Result<CoreExpr, CoreError> {
        let (last_node, last_pos) = *levels.last().expect("non-empty spine");
        let inner = match last_node {
            CoreExpr::CtorConstruct { fields, .. } => &fields[last_pos],
            _ => unreachable!("spine links are constructors"),
        };
        let mut acc = Some(self.tx(inner, false)?);
        for &(node, pos) in levels.iter().rev() {
            if let CoreExpr::CtorConstruct { adt, tag, fields, ty, span } = node {
                // The folded child is consumed exactly once — at the chain
                // link. `take(pos)` / `skip(pos + 1)` exclude the link from
                // both ordinary slices (a plain `split_at` on either side
                // would leave the link in one of them and re-transform the
                // whole sub-chain there — exponential).
                let chain = acc.take().expect("every level consumes the fold");
                let mut fs: Vec<CoreExpr> = Vec::with_capacity(fields.len());
                for f in fields.iter().take(pos) {
                    fs.push(self.tx(f, false)?);
                }
                fs.push(chain);
                for f in fields.iter().skip(pos + 1) {
                    fs.push(self.tx(f, false)?);
                }
                acc = Some(CoreExpr::CtorConstruct {
                    adt: *adt,
                    tag: *tag,
                    fields: fs,
                    ty: ty.clone(),
                    span: *span,
                });
            }
        }
        Ok(acc.expect("non-empty spine"))
    }

    /// Application transformation: callee refinement + arity analysis + tail
    /// mark. Evaluation order is preserved: arguments transform left to right
    /// and the synthesized prefix cells are statically derived capture values.
    fn tx_app(
        &mut self,
        callee: &CoreCallee,
        args: &[CoreExpr],
        ty: &CoreType,
        span: Span,
        tail: bool,
    ) -> Result<CoreExpr, CoreError> {
        // Resolve the callee to a statically known target where refinement
        // allows (alias / tracked stage-0 closure instance — any application
        // count: the arity analysis below stages partials and refines
        // saturated ones; `tx_app` errors on over-application).
        let resolved: Option<Target> = match callee {
            CoreCallee::Func { func } => Some(Target::Func(*func)),
            CoreCallee::Builtin { builtin } => Some(Target::Builtin(*builtin)),
            CoreCallee::Extern { extern_id } => Some(Target::Extern(*extern_id)),
            CoreCallee::Value { local } => match self.lookup(*local) {
                Some(Binding::Ref(t)) => Some(t),
                Some(Binding::ClosureInst { target, .. }) => Some(target),
                None => None,
            },
        };
        let args_tx = self.tx_fields(args)?;
        let Some(target) = resolved else {
            // Opaque closure-record call. The unary closure ABI (§3.6) admits
            // exactly ONE parameter cell per record invocation: a k ≥ 2
            // application decomposes, type-directed, into a chain of unary
            // applications through fresh temp binders — evaluation order
            // preserved strictly (EVERY argument is evaluated into its own
            // sibling let temp before the first chained application, and the
            // chain reads only temps — see `decompose_value_call`), the
            // outermost (last) call keeps the original tail mark, inner calls
            // are NonTail.
            if args_tx.len() >= 2 {
                return self.decompose_value_call(callee, &args_tx, ty, span, tail);
            }
            let mark = if tail { TailMark::IndirectTail } else { TailMark::NonTail };
            return Ok(CoreExpr::App {
                callee: callee.clone(),
                args: args_tx,
                tail: mark,
                ty: ty.clone(),
                span,
            });
        };
        let (_m, n) = self.target_arity(target, span)?;
        if args_tx.len() > n {
            return Err(CoreError::new(
                span,
                format!(
                    "internal: application of {} argument(s) exceeds the arity {n} (M2 should have rejected it)",
                    args_tx.len()
                ),
            ));
        }
        if args_tx.len() == n {
            // Saturated: direct n-ary call, no closure allocation. The prefix
            // (free-var) cells lead, then the provided arguments.
            let mut cells = self.prefix_cells(target, span)?;
            cells.extend(args_tx);
            let mark = if tail { TailMark::DirectTail } else { TailMark::NonTail };
            return Ok(CoreExpr::App {
                callee: target.callee(),
                args: cells,
                tail: mark,
                ty: ty.clone(),
                span,
            });
        }
        // Partial application: a staged record taking the remaining args.
        let code = self.stage_for(target, args_tx.len(), span)?;
        let mut captures = self.prefix_cells(target, span)?;
        captures.extend(args_tx);
        Ok(CoreExpr::ClosureConstruct { code, captures, ty: ty.clone(), span })
    }

    /// Decompose an opaque multi-argument closure-record call into a chain of
    /// UNARY applications (§3.6 unary convention — a record invocation carries
    /// exactly one parameter cell + the hidden env cell): `f a1 a2 … ak`
    /// becomes `let v1 = a1 in … let vk = ak in let t1 = f v1 in … t(k-1) vk`,
    /// through fresh temp binders.
    ///
    /// **Evaluation-order guarantee (strict left-to-right, every argument):**
    /// each argument is evaluated into its OWN sibling let temp (`v_i`, bound
    /// in source order) BEFORE the first application of the chain, and the
    /// chained unary applications read ONLY those temps — no argument
    /// expression is evaluated inside the chain. This holds for every
    /// argument, allocating or not: an argument whose transformation produces
    /// a computation (e.g. a bare function reference or a tracked-lambda
    /// alias materialising into a stage record at its value use — mono's
    /// operand atomicity does not survive the closure pass's own refinement)
    /// has its construction ordered before any intermediate partial
    /// application, so the decomposition never interleaves argument
    /// evaluation with the chain. (The bindings nest `v1`-outermost, so the
    /// arguments evaluate in source order among themselves — the plain
    /// left-to-right order [`Self::tx_fields`] established in the caller.)
    ///
    /// The intermediate types are recomputed from the argument types and the
    /// application's result type (`rem[i]` = the type after applying `i`
    /// arguments); the outermost (final) call keeps the original tail mark,
    /// inner calls are [`TailMark::NonTail`].
    fn decompose_value_call(
        &mut self,
        callee: &CoreCallee,
        args: &[CoreExpr],
        ty: &CoreType,
        span: Span,
        tail: bool,
    ) -> Result<CoreExpr, CoreError> {
        let k = args.len();
        debug_assert!(k >= 2, "decomposition is only for multi-arg calls");
        // rem[i] = the type after applying i arguments (rem[k] = the result).
        let mut rem: Vec<CoreType> = vec![ty.clone(); k + 1];
        for i in (0..k).rev() {
            rem[i] = CoreType::fun(args[i].ty().clone(), rem[i + 1].clone());
        }
        // Argument temps v_1..v_k: every argument is evaluated into its own
        // sibling let BEFORE any chained application runs (the guarantee
        // above — all arguments first, whatever the argument node does).
        let arg_temps: Vec<LocalId> = (0..k).map(|_| self.fresh_locals(1)).collect();
        // Chain temps t_1..t_{k-1}: temps[j] holds the result of applying j+1 args.
        let temps: Vec<LocalId> = (0..k - 1).map(|_| self.fresh_locals(1)).collect();
        let outer_mark = if tail { TailMark::IndirectTail } else { TailMark::NonTail };
        // Innermost: the final application over the last argument temp (keeps
        // the original tail mark).
        let mut acc = CoreExpr::App {
            callee: CoreCallee::Value { local: temps[k - 2] },
            args: vec![CoreExpr::Var {
                local: arg_temps[k - 1],
                name: format!("_v{}", arg_temps[k - 1]),
                ty: args[k - 1].ty().clone(),
                span,
            }],
            tail: outer_mark,
            ty: rem[k].clone(),
            span,
        };
        // Wrap: Let t_i = App_i in rest, from i = k-1 down to 1. The chain
        // reads ONLY temps — never an argument expression.
        for i in (1..k).rev() {
            let from = if i == 1 {
                callee.clone()
            } else {
                CoreCallee::Value { local: temps[i - 2] }
            };
            let app_i = CoreExpr::App {
                callee: from,
                args: vec![CoreExpr::Var {
                    local: arg_temps[i - 1],
                    name: format!("_v{}", arg_temps[i - 1]),
                    ty: args[i - 1].ty().clone(),
                    span,
                }],
                tail: TailMark::NonTail,
                ty: rem[i].clone(),
                span,
            };
            acc = CoreExpr::Let {
                local: temps[i - 1],
                name: format!("_d{}", temps[i - 1]),
                value: Box::new(app_i),
                body: Box::new(acc),
                ty: rem[k].clone(),
                span,
            };
        }
        // Then wrap the ARGUMENT bindings outside the chain, left to right:
        // Let v_i = a_i in rest, from i = k down to 1. A let's `ty` is the
        // whole expression's type — the body of every argument binding is the
        // chain, whose type is the call's result type.
        for i in (0..k).rev() {
            acc = CoreExpr::Let {
                local: arg_temps[i],
                name: format!("_v{}", arg_temps[i]),
                value: Box::new(args[i].clone()),
                body: Box::new(acc),
                ty: ty.clone(),
                span,
            };
        }
        Ok(acc)
    }

    // -- driver --------------------------------------------------------------------------

    fn run(&mut self) -> Result<(), CoreError> {
        let orig_count = self.prog.functions.len();
        // Phase 1: local instances — free variables become leading parameters
        // (same LocalIds), before any body transformation.
        for fid in 0..orig_count {
            let is_local = matches!(self.prog.functions[fid].kind, CoreFnKind::Local { .. });
            if !is_local {
                continue;
            }
            let fvs = {
                let f = &self.prog.functions[fid];
                let body = f.body.as_ref().expect("mono guarantees lowered bodies");
                let own: HashSet<LocalId> = f.params.iter().map(|p| p.local).collect();
                free_vars(body, &own, true, &self.prog)
            };
            if fvs.is_empty() {
                continue;
            }
            let mut fv_params: Vec<CoreParam> = Vec::with_capacity(fvs.len());
            let mut fv_tys: Vec<CoreType> = Vec::with_capacity(fvs.len());
            for r in &fvs {
                let ty = r.ty.clone().ok_or_else(|| {
                    CoreError::new(
                        r.span.unwrap_or_default(),
                        format!(
                            "internal: free variable {} of local instance `{}` is referenced only through field \
                             projections — its type is not recoverable in Core",
                            r.local, self.prog.functions[fid].name
                        ),
                    )
                })?;
                fv_params.push(CoreParam {
                    name: r.name.clone().unwrap_or_else(|| format!("_fv{}", r.local)),
                    local: r.local,
                    ty: ty.clone(),
                    span: r.span.unwrap_or_default(),
                });
                fv_tys.push(ty);
            }
            let old = std::mem::take(&mut self.prog.functions[fid].params);
            fv_params.extend(old);
            self.prog.functions[fid].params = fv_params;
            self.prefix.insert(fid as FnId, PrefixInfo { locals: fvs.iter().map(|r| r.local).collect(), tys: fv_tys });
        }
        // Phase 2: transform every original function body (id order). Lifted
        // and wrapper functions are created with final bodies during this
        // phase and need no further transformation.
        for fid in 0..orig_count {
            let name = self.prog.functions[fid].name.clone();
            let decl_idx = self.prog.functions[fid].decl_idx;
            let body = std::mem::take(&mut self.prog.functions[fid].body);
            let body = body.expect("mono guarantees lowered bodies");
            self.cur_name = name;
            self.cur_decl_idx = decl_idx;
            let body_tx = self.tx(&body, true)?;
            self.prog.functions[fid].body = Some(Box::new(body_tx));
        }
        // Phase 3: global initialisers (never tail — their result is stored).
        let inits = self.prog.inits.clone();
        for gid in inits {
            let (name, decl_idx) = {
                let g = &self.prog.globals[gid as usize];
                (g.name.clone(), g.decl_idx)
            };
            let init = std::mem::take(&mut self.prog.globals[gid as usize].init);
            let init = init.expect("mono guarantees initialised globals");
            self.cur_name = name;
            self.cur_decl_idx = decl_idx;
            let init_tx = self.tx(&init, false)?;
            self.prog.globals[gid as usize].init = Some(Box::new(init_tx));
        }
        Ok(())
    }

    // -- validation -----------------------------------------------------------------------

    /// The M4-contract checks: no un-lifted lambdas, no dangling local
    /// references, wrapper records well-formed.
    fn validate(&self) -> Result<(), CoreError> {
        for f in &self.prog.functions {
            let body = f
                .body
                .as_ref()
                .ok_or_else(|| CoreError::new(f.span, format!("internal: function `{}` has no body", f.name)))?;
            // Bound set: params + internal binders.
            let mut binds: HashSet<LocalId> = f.params.iter().map(|p| p.local).collect();
            let mut refs = vec![];
            scan_refs(body, &mut refs, false, &self.prog);
            for r in &refs {
                if r.kind == RefKind::Bind {
                    binds.insert(r.local);
                }
            }
            for r in &refs {
                if r.kind == RefKind::Read && !binds.contains(&r.local) {
                    return Err(CoreError::new(
                        r.span.unwrap_or(f.span),
                        format!("internal: dangling local reference {} in `{}`", r.local, f.name),
                    ));
                }
            }
            self.validate_no_lambda(body, &f.name)?;
            // ClosureConstruct codes must be stage wrappers.
            self.validate_closure_codes(body)?;
            // The unary closure ABI: every Value-callee App carries exactly
            // one argument (multi-arg record calls are decomposed).
            self.validate_unary_calls(body, &f.label)?;
            if matches!(f.kind, CoreFnKind::Wrapper { .. }) && f.params.len() != 2 {
                return Err(CoreError::new(
                    f.span,
                    format!("internal: wrapper `{}` does not follow the unary convention [env, x]", f.label),
                ));
            }
        }
        for g in &self.prog.globals {
            if let Some(init) = &g.init {
                let mut binds: HashSet<LocalId> = HashSet::new();
                let mut refs = vec![];
                scan_refs(init, &mut refs, false, &self.prog);
                for r in &refs {
                    if r.kind == RefKind::Bind {
                        binds.insert(r.local);
                    }
                }
                for r in &refs {
                    if r.kind == RefKind::Read && !binds.contains(&r.local) {
                        return Err(CoreError::new(
                            r.span.unwrap_or(g.span),
                            format!("internal: dangling local reference {} in global `{}`", r.local, g.name),
                        ));
                    }
                }
                self.validate_no_lambda(init, &g.name)?;
                self.validate_closure_codes(init)?;
                self.validate_unary_calls(init, &g.name)?;
            }
        }
        Ok(())
    }

    fn validate_no_lambda(&self, e: &CoreExpr, what: &str) -> Result<(), CoreError> {
        let mut bad: Option<Span> = None;
        crate::core::walk_expr(e, &mut |x| {
            if let CoreExpr::Lambda { span, .. } = x {
                if bad.is_none() {
                    bad = Some(*span);
                }
            }
        });
        if let Some(span) = bad {
            return Err(CoreError::new(span, format!("internal: un-lifted lambda survived in `{what}`")));
        }
        Ok(())
    }

    /// The unary closure ABI invariant (brief §3.6): after closure conversion
    /// every `Value`-callee application carries exactly ONE argument — a
    /// multi-arg record call violates the `[env, x]` convention.
    fn validate_unary_calls(&self, e: &CoreExpr, what: &str) -> Result<(), CoreError> {
        let mut err: Option<CoreError> = None;
        crate::core::walk_expr(e, &mut |x| {
            if err.is_some() {
                return;
            }
            if let CoreExpr::App { callee: CoreCallee::Value { .. }, args, span, .. } = x {
                if args.len() != 1 {
                    err = Some(CoreError::new(
                        *span,
                        format!(
                            "internal: `{what}`: a closure-record call carries {n} argument(s) — the unary convention admits exactly one",
                            n = args.len()
                        ),
                    ));
                }
            }
        });
        match err {
            Some(e) => Err(e),
            None => Ok(()),
        }
    }

    fn validate_closure_codes(&self, e: &CoreExpr) -> Result<(), CoreError> {
        let mut err: Option<CoreError> = None;
        crate::core::walk_expr(e, &mut |x| {
            if err.is_some() {
                return;
            }
            if let CoreExpr::ClosureConstruct { code, span, .. } = x {
                match self.prog.functions.get(*code as usize) {
                    Some(f) if matches!(f.kind, CoreFnKind::Wrapper { .. }) => {}
                    Some(f) => {
                        err = Some(CoreError::new(
                            *span,
                            format!("internal: closure record code `{}` is not a stage wrapper", f.label),
                        ));
                    }
                    None => {
                        err = Some(CoreError::new(*span, format!("internal: closure record code {code} does not exist")));
                    }
                }
            }
        });
        match err {
            Some(e) => Err(e),
            None => Ok(()),
        }
    }

    // -- ABI / frame-padding metadata ------------------------------------------------------

    /// Compute every instance's [`CoreFnAbi`]: arity, shape, capture layout
    /// (wrappers), `saves_hl`, `max_out_args` (the frame-padding requirement)
    /// and `frame_cells`.
    fn compute_abis(&mut self) -> Result<(), CoreError> {
        let idx = self.index();
        // Pass 1 (shared borrow): wrapper capture layouts + per-body facts.
        let mut captures_per_fn: Vec<Vec<crate::core::CoreCapture>> = Vec::with_capacity(self.prog.functions.len());
        for f in &self.prog.functions {
            captures_per_fn.push(if matches!(f.kind, CoreFnKind::Wrapper { .. }) {
                self.wrapper_captures(f.id, &idx)?
            } else {
                vec![]
            });
        }
        let facts: Vec<AbiFacts> = self
            .prog
            .functions
            .iter()
            .map(|f| {
                let mut facts = AbiFacts::default();
                if let Some(body) = &f.body {
                    self.collect_abi(body, &mut facts);
                }
                facts
            })
            .collect();
        // Pass 2: assign.
        for (i, f) in self.prog.functions.iter_mut().enumerate() {
            let fc = &facts[i];
            let shape = match f.kind {
                CoreFnKind::Wrapper { .. } => CoreFnShape::Closure,
                _ => CoreFnShape::Direct,
            };
            f.abi = CoreFnAbi {
                arity: f.params.len() as u16,
                shape,
                captures: std::mem::take(&mut captures_per_fn[i]),
                saves_hl: fc.saves_hl,
                max_out_args: fc.max_out_args,
                // Distinct binders: params + let binders + extraction outs
                // (ids are globally unique, so the sets are disjoint).
                frame_cells: (fc.binders.len() + f.params.len()) as u16,
            };
        }
        Ok(())
    }

    /// Walk one body collecting the ABI facts (delegates to the shared
    /// [`collect_abi_facts`], which [`crate::rc`] also uses to refresh the
    /// numbers over the final IR).
    fn collect_abi(&self, e: &CoreExpr, facts: &mut AbiFacts) {
        collect_abi_facts(e, facts);
    }

    /// The capture layout of a wrapper's record: `[prefix(m), applied(p)]`
    /// packed after `code : u16` (payload offset base 2).
    fn wrapper_captures(&self, fid: FnId, idx: &TypeIndex<'_>) -> Result<Vec<crate::core::CoreCapture>, CoreError> {
        let si = match self.stage_info.get(&fid) {
            Some(si) => *si,
            None => return Ok(vec![]),
        };
        let (all_tys, _) = self
            .target_signature(si.target, Span::default())
            .map_err(|e| CoreError::new(Span::default(), e.msg))?;
        let mut cap_tys: Vec<(String, CoreType)> = Vec::with_capacity(si.m + si.p);
        if let Target::Func(tfid) = si.target {
            if let Some(pfx) = self.prefix.get(&tfid) {
                for (i, ty) in pfx.tys.iter().enumerate() {
                    cap_tys.push((format!("f{i}"), ty.clone()));
                }
            }
        }
        for i in 0..si.p {
            cap_tys.push((format!("a{i}"), all_tys[si.m + i].clone()));
        }
        let mut out = Vec::with_capacity(cap_tys.len());
        let mut offset: u32 = 2; // code : u16 occupies payload+0..1
        for (i, (name, ty)) in cap_tys.into_iter().enumerate() {
            let (is_pointer, size) = idx.field_shape(&ty);
            // F9: overflow-safe ceiling check — capture offsets are u16 and
            // the record payload must fit the block format.
            if offset + size as u32 > crate::core::MAX_PAYLOAD_SIZE {
                return Err(CoreError::new(
                    Span::default(),
                    format!(
                        "closure record for `{}` exceeds the {MAX}-byte block format ceiling (packed captures would be {} bytes)",
                        self.prog.functions[fid as usize].label,
                        offset + size as u32,
                        MAX = crate::core::MAX_PAYLOAD_SIZE,
                    ),
                ));
            }
            out.push(crate::core::CoreCapture {
                name: format!("{name}_{i}"),
                ty,
                is_pointer,
                offset: offset as u16,
                size,
            });
            offset += size as u32;
        }
        Ok(out)
    }
}

/// Per-body ABI facts collected by [`collect_abi_facts`] (shared with
/// [`crate::rc`], which refreshes the numbers over the final IR).
#[derive(Default)]
pub(crate) struct AbiFacts {
    /// The body makes at least one non-tail call.
    pub saves_hl: bool,
    /// The maximum outgoing/tail-call argument cell count (frame padding).
    pub max_out_args: u16,
    /// Distinct internal binders (let binders + match-extraction outputs).
    pub binders: HashSet<LocalId>,
}

/// Walk one body collecting the ABI facts (call sites → `saves_hl` /
/// `max_out_args`; `Let`/extraction binders → `frame_cells`). Params are
/// counted separately at assignment (they are not walked as binders).
pub(crate) fn collect_abi_facts(e: &CoreExpr, facts: &mut AbiFacts) {
    let mut walk_fn = |x: &CoreExpr| match x {
        CoreExpr::App { callee, args, tail, .. } => {
            if *tail == TailMark::NonTail {
                facts.saves_hl = true;
            }
            let mut cells: u32 = 0;
            if matches!(callee, CoreCallee::Value { .. }) {
                cells += 1; // the hidden env cell (§3.6)
            }
            for a in args {
                cells += arg_cells(a.ty()) as u32;
            }
            facts.max_out_args = facts.max_out_args.max(cells as u16);
        }
        CoreExpr::Let { local, .. } => {
            facts.binders.insert(*local);
        }
        CoreExpr::Match { arms, .. } => {
            for arm in arms {
                for s in &arm.steps {
                    if let CoreStep::ExtractCtorField { out, .. } | CoreStep::ExtractTupleField { out, .. } = s {
                        facts.binders.insert(*out);
                    }
                }
            }
        }
        _ => {}
    };
    crate::core::walk_expr(e, &mut walk_fn);
}

// ---------------------------------------------------------------------------
// Public entry point
// ---------------------------------------------------------------------------

/// Closure-convert + arity-analyse + tail-mark + ABI-compute a monomorphized
/// program. The first error wins (the pipeline's report-first-error policy).
/// Runs on a scoped 32 MiB worker; deep constructor chains (flat list
/// literals) transform iteratively and the Core-depth guard
/// ([`crate::core::CORE_DEPTH_LIMIT`]) rejects over-deep input with a
/// positioned diagnostic before any transformation (module docs, "Stack
/// discipline").
pub fn closure_convert(prog: CoreProgram) -> Result<CoreProgram, CoreError> {
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(crate::infer::TYPECHECK_STACK_SIZE)
            .spawn_scoped(s, move || closure_inner(prog))
            .expect("spawn ml8 closure-conversion thread")
            .join()
            .unwrap_or_else(|payload| std::panic::resume_unwind(payload))
    })
}

fn closure_inner(prog: CoreProgram) -> Result<CoreProgram, CoreError> {
    // F4 backstop: the Core-depth guard runs BEFORE any transformation — a
    // chain deeper than the limit is a clean positioned diagnostic, never an
    // abort (see [`crate::core::CORE_DEPTH_LIMIT`]).
    for f in &prog.functions {
        if let Some(b) = &f.body {
            crate::core::check_core_depth(b, &format!("function `{}`", f.name))?;
        }
    }
    for g in &prog.globals {
        if let Some(i) = &g.init {
            crate::core::check_core_depth(i, &format!("global `{}`", g.name))?;
        }
    }
    // Fresh locals must not collide with mono's: seed above every local id
    // referenced or bound anywhere in the program.
    let mut local_seed: LocalId = 0;
    for f in &prog.functions {
        if let Some(b) = &f.body {
            local_seed = local_seed.max(max_local_id(b, &prog));
        }
        for p in &f.params {
            local_seed = local_seed.max(p.local);
        }
    }
    for g in &prog.globals {
        if let Some(i) = &g.init {
            local_seed = local_seed.max(max_local_id(i, &prog));
        }
    }
    local_seed += 1;
    let mut ctx = Ctx {
        prog,
        prefix: HashMap::new(),
        stage_info: HashMap::new(),
        stage_cache: HashMap::new(),
        next_lift_seq: 0,
        next_wrap_seq: 0,
        cur_name: String::new(),
        cur_decl_idx: 0,
        local_seed,
        scope: HashMap::new(),
        scope_undo: vec![],
    };
    ctx.run()?;
    ctx.validate()?;
    ctx.compute_abis()?;
    Ok(ctx.prog)
}
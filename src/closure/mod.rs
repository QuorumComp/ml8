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
//!   ([`crate::core::CoreProject::ClosureField`]) plus `x`;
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
    BuiltinId, CoreCallee, CoreError, CoreExpr, CoreFnAbi, CoreFnKind, CoreFnShape, CoreParam,
    CoreProgram, CoreStep, CoreType, ExternId, FnId, IntTy, LocalId, TailMark, TypeIndex,
};

use crate::span::Span;

use scan::{RefKind, free_vars, max_local_id, scan_refs};

mod scan;
mod stage;
mod tx;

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

/// Cells an argument of this type occupies on the DE frame (32-bit takes
/// two cells, brief §3.6).
fn arg_cells(ty: &CoreType) -> u16 {
    match ty {
        CoreType::Int(IntTy::I32) | CoreType::Int(IntTy::U32) => 2,
        _ => 1,
    }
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
}

impl Ctx {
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
            .map_err(|e| CoreError::internal(e.msg))?;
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
                return Err(CoreError::internal(format!(
                    "closure record for `{}` exceeds the {MAX}-byte block format ceiling (packed captures would be {} bytes)",
                    self.prog.functions[fid as usize].label,
                    offset + size as u32,
                    MAX = crate::core::MAX_PAYLOAD_SIZE,
                )));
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
    crate::on_worker("closure-conversion", move || closure_inner(prog))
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

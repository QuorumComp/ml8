//! RC ownership pass + destructor/equality plans (M3b — IMPLEMENTATION-PLAN
//! M3 task 4; DESIGN-BRIEF §3.3).
//!
//! # What the pass does
//!
//! Consumes the closure-converted [`CoreProgram`] of
//! [`crate::closure::closure_convert`] and returns the final M4-ready
//! program:
//!
//! - **Explicit RC operations** in the IR: [`CoreExpr::Retain`],
//!   [`CoreExpr::Release`] and [`CoreExpr::Move`] nodes. The Move marker is
//!   transparent to emission — it documents a static ownership transfer;
//!   move-on-last-use emits **no retain** (brief §3.3).
//! - **Ownership discipline**: a let-bound heap value owns one reference,
//!   released at the region tail unless moved; parameters are owned by the
//!   callee; return values transfer ownership; constructor/tuple/closure
//!   field stores and call arguments take owned references; aliasing/storing
//!   retains; pure positions (operators, comparisons, scrutinees, conditions)
//!   borrow. Pattern-extraction outputs are **borrow binders** (the block
//!   owns its fields; an extraction aliases one — reads of them retain, they
//!   are never moved and never released).
//! - **Non-consuming callees BORROW their heap arguments** (M5.2 — the
//!   raw-builtin leak class): a call whose target is a hand-written runtime
//!   routine — a `raw` namespace member or an `__ml8_*` internal primitive
//!   (brief §3.4) — never releases its arguments, so their heap arguments are
//!   borrowed, not consumed: an existing-owner read (a let/parameter binder
//!   cell, a pattern-extraction output, a field projection, an immortal
//!   static, a mutable-global cell) stays PLAIN — no move (which would
//!   evaporate the owner's release), no retain (which would orphan +1) — and
//!   the owner's own reference releases at its normal scope exit exactly as
//!   if the call were not there. A FRESH owned value in such an argument
//!   position (a call result, a constructor/tuple/closure record, a compound
//!   expression) is bound to a synthesized temp through the standard let
//!   discipline (the hoist below), so the block is owned and released by the
//!   region machinery instead of evaporating; in the canonical
//!   `let p = raw.addr_of (fresh) in body` shape the temps are hoisted
//!   OUTSIDE the whole binding so they outlive `body` — every use of the
//!   returned address inside `body` sees a live buffer. The address a
//!   non-consuming call returns is a BORROW: the caller must keep the buffer
//!   alive while using it (the runtime cannot check this — `raw` is the
//!   unchecked boundary; brief §3.4). Every other direct target keeps the
//!   consuming discipline above: compiled stdlib/user functions (parameters
//!   owned by the callee, released at its exit), extern wrappers (scalar-only
//!   types — M2 — so no heap argument exists) and the standalone-path
//!   namespace imports (external objects own their contract).
//! - **Statics**: `rc = 0` values (string literals, nullary static blocks)
//!   take the same ops where heap-typed — runtime no-ops while `rc == 0`
//!   (brief §3.3). Immediates (all-nullary ADT tag bytes) take no ops
//!   ([`needs_rc`] = false).
//! - **Mutable globals** are permanent roots: a heap-typed read in an owning
//!   position yields an owned copy (retain); an assignment rewrites to the
//!   fixed §3.3 order — evaluate the RHS to an owned value, release the old
//!   cell value, store the new. A pure-position global read borrows (the
//!   cell's permanent reference keeps the block alive, and a store cannot
//!   interleave inside one expression's evaluation). Closures reference
//!   globals by address — only locals are captured.
//! - **Closure captures** are retained (or moved) at construction by the same
//!   own-position rules; the record's [`DtorPlan::Closure`] releases the
//!   pointer captures — their single release point.
//! - **Indirect calls**: the hidden env cell transfers an owned reference per
//!   the closure ABI (the callee owns it and releases it at its exit or
//!   before its own tail jump): a last-use read moves it inline (static
//!   convention — no runtime op); otherwise the pass rewrites through a temp
//!   (`Let { t, Retain(env), … }`) so the retain lands before any
//!   interleaved release.
//! - **Tail calls** get the pre-jump protocol (below).
//! - **Plans** filled into [`RcTables`]: per-ADT-instance and per-closure
//!   destructor plans, the string/bytes/file leaf destructors, one equality
//!   plan per `Eq` node, and the per-interned-type [`needs_rc`] verdicts.
//! - The per-function [`CoreFnAbi`] numbers are **refreshed** (the pass may
//!   add let temps; it adds no calls, so `saves_hl`/`max_out_args` recompute
//!   identically).
//!
//! # The worklist release protocol (pinned for M4; brief §3.3)
//!
//! `release(ptr)` (what a [`CoreExpr::Release`] emits) decrements the block's
//! `rc` (a no-op while `rc == 0` — static data); when it reaches zero the
//! dead block is threaded onto the **global worklist using the dead block's
//! `rc` field as the next pointer**, and the drain loop runs iteratively: for
//! each block, its type's [`DtorPlan`] releases the block's child pointer
//! fields (each child via `release` — children land on the worklist too),
//! then the block itself is returned to the allocator. Nothing ever recurses
//! over data depth: a 1000-node list frees in one O(n) drain, and list
//! destructor plans use the **single-spine loop** optimisation
//! ([`DtorPlan::SpineLoop`]) to avoid the worklist traffic entirely. The
//! allocator and the worklist are non-reentrant — safe under the balanced
//! kernel ISR assumption (§3.3/§7).
//!
//! # The tail-call pre-jump protocol
//!
//! A tail call destroys this frame, so every owning binder dying here must
//! have its obligation consumed before the jump. At a tail-marked
//! [`CoreExpr::App`] the pass therefore:
//!
//! 1. transforms the arguments in own position (a move consumes the binder —
//!    the marked `Move{Var}` stays inline; a retain produces a copy the
//!    callee will own);
//! 2. **temps** every argument that still reads a local through a fresh
//!    `let` (and the env cell when it retains) — the temp's value is then
//!    moved into the call by convention, and no release can interleave
//!    between a read and its retain;
//! 3. emits [`CoreExpr::Release`] chains for every still-owning binder dying
//!    at this point (as a `Sequence` lhs — unit-typed, evaluation order
//!    untouched);
//! 4. emits the marked call.
//!
//! # Move soundness (the path-sensitivity rule)
//!
//! A move cancels the binder's release obligation statically, so it is only
//! sound where **every** execution path that could read the binder again has
//! already passed the move. The pass therefore moves only when the read is
//! (a) the binder's **last textual read** in the body (conservative counting:
//! reads inside exclusive branches all count, and pattern-step reads never
//! decrement — both suppress moves, never wrong) and (b) **universally
//! evaluated** (the `uni` flag: `false` inside `if`/`match` branches and a
//! short-circuit's RHS — so branchy uses retain). Releases are emitted per
//! exit point with snapshot/restore across exclusive branches, so no path
//! leaks and none double-frees.
//!
//! # Determinism
//!
//! Bodies transform in the same order as [`crate::closure`] (functions by id,
//! initialisers by `inits`); fresh temps number upward from a seed above
//! every local id in the program; `eq_plans` follow the transform's visit
//! order; every table is a `Vec` in creation order. Same input →
//! byte-identical output.
//!
//! # Stack discipline (F4 — corrected)
//!
//! Constructor chains from flat list literals are unbounded in Core depth
//! (the source AST budget does not cover them). This pass therefore:
//! transforms chains iteratively (`tx`'s constructor-chain fast path), runs
//! every scanning walker on the shared iterative walker, and enforces
//! [`crate::core::CORE_DEPTH_LIMIT`] up front with a positioned diagnostic.
//! What remains recursive is AST-budget-bounded; the pass runs on a scoped
//! 32 MiB worker (the pattern of [`crate::mono::lower_to_core`]). M4 inherits
//! the same discipline (bounded input depth; chain-iterative emission).

use std::collections::HashMap;

use crate::core::{
    AdtInstId, CoreArm, CoreCallee, CoreError, CoreExpr, CoreFnShape, CoreProgram, CoreStep,
    CoreType, EqPlan, GlobalId, LocalId, TailMark, TypeIndex,
};
use crate::span::Span;
use crate::types::AdtDef;

// ---------------------------------------------------------------------------
// RC predicates (public — M4 consumes them)
// ---------------------------------------------------------------------------

/// Does a value of this type live in a heap block that carries an RC?
///
/// - Scalars (`i8..u32`, `char`, `bool`, `unit`): no — unboxed/immediate.
/// - `string`, `bytes`, `file`, function values (closure records), tuples:
///   yes — heap blocks with the `{rc, size}` header.
/// - ADT instances: yes unless **all constructors are nullary** (an immediate
///   tag byte — no block, no RC, brief §3.3). Nullarity is a property of the
///   declaration (schematic field lists), so the verdict is
///   instantiation-independent. A nullary constructor *of a payload type*
///   (`None`, `[]`) is a static `rc = 0` block of a heap-typed value: RC ops
///   are emitted for it and no-op at runtime.
pub fn needs_rc(ty: &CoreType) -> bool {
    match ty {
        CoreType::Int(_) | CoreType::Char | CoreType::Bool | CoreType::Unit => false,
        CoreType::String | CoreType::Bytes | CoreType::File | CoreType::Fun(_) | CoreType::Tuple(_) => true,
        CoreType::Adt(def, _) => !adt_is_immediate(def),
    }
}

/// All-nullary ADT definitions are immediates (tag bytes, no blocks).
fn adt_is_immediate(def: &AdtDef) -> bool {
    def.ctor_list().iter().all(|c| c.is_nullary())
}

/// The structural equality plan of a concrete type (pure; also recorded per
/// Eq node in [`RcTables::eq_plans`]). See [`EqPlan`] — recursion is
/// type-directed (bounded by the static type shape); list spines iterate;
/// self/mutually-recursive ADT shapes terminate through [`EqPlan::Recursive`]
/// (M4 emits one equality routine per such instance).
pub fn eq_plan(
    ty: &CoreType,
    prog: &CoreProgram,
    in_progress: &mut Vec<AdtInstId>,
) -> Result<EqPlan, CoreError> {
    let idx = TypeIndex::new(&prog.types, &prog.adts);
    match ty {
        CoreType::Int(_) | CoreType::Char | CoreType::Bool | CoreType::Unit => Ok(EqPlan::Scalar),
        CoreType::String | CoreType::Bytes => Ok(EqPlan::Seq),
        CoreType::Fun(_) | CoreType::File => Err(CoreError::new(
            Span::default(),
            "internal: equality reached the RC pass on a function/file type — equality-safety should have rejected it",
        )),
        CoreType::Tuple(items) => {
            let mut plans = Vec::with_capacity(items.len());
            for it in items.iter() {
                plans.push(eq_plan(it, prog, in_progress)?);
            }
            Ok(EqPlan::Tuple(plans))
        }
        CoreType::Adt(def, _) => {
            let inst = idx.adt_inst(ty).ok_or_else(|| {
                CoreError::new(Span::default(), format!("internal: ADT instance of `{}` not registered", def.name))
            })?;
            let adt = &prog.adts[inst as usize];
            // List shapes iterate the spine (never per-element recursion).
            let nil = adt.ctors.iter().find(|c| c.name == "[]");
            let cons = adt.ctors.iter().find(|c| c.name == "::");
            if let (Some(nil), Some(cons)) = (nil, cons) {
                if cons.fields.len() == 2 {
                    let elem = eq_plan(&cons.fields[0].ty, prog, in_progress)?;
                    return Ok(EqPlan::ListSpine { inst, nil_tag: nil.tag, cons_tag: cons.tag, elem: Box::new(elem) });
                }
            }
            // Recursive shapes terminate here (M4 emits the per-instance
            // equality routine; recursive fields call it).
            if in_progress.contains(&inst) {
                return Ok(EqPlan::Recursive { inst });
            }
            in_progress.push(inst);
            let mut tag_fields = Vec::with_capacity(adt.ctors.len());
            for ctor in &adt.ctors {
                let mut fields = Vec::with_capacity(ctor.fields.len());
                for f in &ctor.fields {
                    fields.push(eq_plan(&f.ty, prog, in_progress)?);
                }
                tag_fields.push(fields);
            }
            in_progress.pop();
            Ok(EqPlan::Adt { inst, tag_fields })
        }
    }
}

/// Convenience wrapper: the plan of one concrete type with a fresh
/// in-progress set.
pub fn eq_plan_of(ty: &CoreType, prog: &CoreProgram) -> Result<EqPlan, CoreError> {
    eq_plan(ty, prog, &mut Vec::new())
}

// ---------------------------------------------------------------------------
// Expression walking helpers
// ---------------------------------------------------------------------------

/// Pre-order visit of every expression node (match steps carry ids, not
/// expressions — step locals are visited separately where needed). The shared
/// walker is ITERATIVE (explicit stack — F4: deep constructor chains from flat
/// list literals must never drive recursion).
fn walk(e: &CoreExpr, f: &mut dyn FnMut(&CoreExpr)) {
    crate::core::walk_expr(e, f)
}

/// Does this expression contain a read that the pre-jump releases could
/// invalidate? Dangerous reads: a `Var` of a heap-typed local (its binder is
/// a release candidate) and **any** `Project` (it reads *through* a block —
/// the target block may be released and freed even when the projected field
/// is a scalar). Scalar `Var` reads of untracked/scalar locals and static
/// `GlobalRead`s (the cell keeps its permanent reference) are safe inline.
fn contains_dangerous_read(e: &CoreExpr) -> bool {
    let mut found = false;
    walk(e, &mut |x| match x {
        CoreExpr::Var { ty, .. } => {
            if needs_rc(ty) {
                found = true;
            }
        }
        CoreExpr::Project { .. } => found = true,
        _ => {}
    });
    found
}

/// Count every read occurrence per local (the move-on-last-use budget).
/// Step reads are counted but never decremented during the transform — a
/// conservative suppressor for locals whose remaining reads are pattern
/// tests (sound: it only forecloses moves).
fn count_uses(e: &CoreExpr, uses: &mut HashMap<LocalId, u32>) {
    walk(e, &mut |x| match x {
        CoreExpr::Var { local, .. } | CoreExpr::Project { target: local, .. } => {
            *uses.entry(*local).or_insert(0) += 1;
        }
        CoreExpr::App { callee: CoreCallee::Value { local }, .. } => {
            *uses.entry(*local).or_insert(0) += 1;
        }
        _ => {}
    });
    // Match nodes: the scrutinee and every step value local.
    walk(e, &mut |x| {
        if let CoreExpr::Match { scrut, arms, .. } = x {
            *uses.entry(*scrut).or_insert(0) += 1;
            for arm in arms {
                for s in &arm.steps {
                    let v = match s {
                        CoreStep::TestTag { value, .. }
                        | CoreStep::TestIntEq { value, .. }
                        | CoreStep::TestCharEq { value, .. }
                        | CoreStep::TestBoolEq { value, .. }
                        | CoreStep::TestStrEq { value, .. }
                        | CoreStep::ExtractCtorField { value, .. }
                        | CoreStep::ExtractTupleField { value, .. } => *value,
                    };
                    *uses.entry(v).or_insert(0) += 1;
                }
            }
        }
    });
}

/// M5.2: does this expression produce a FRESH owned heap value — as opposed
/// to reading an existing owner that outlives the call? The borrowable shapes
/// are exactly the reads of something with its own lifetime: a local binder's
/// cell (a tracked let/parameter/extraction binder or a pass temp), a field
/// projection of another block, an immortal static (`Str`, payload-type
/// `CtorNullary` — `rc = 0`), or a mutable-global cell (a permanent root).
/// Everything else heap-typed — call results, constructor/tuple/closure
/// records, compound expressions — yields a value nobody owns yet: under a
/// non-consuming callee ([`RcCtx::callee_borrows_args`]) it must be bound to
/// a temp (the hoist) so the region's release discipline reaches it; inline it
/// would evaporate exactly like a moved binder.
fn fresh_heap_arg(e: &CoreExpr) -> bool {
    needs_rc(e.ty())
        && !matches!(
            e,
            CoreExpr::Var { .. }
                | CoreExpr::Project { .. }
                | CoreExpr::Str { .. }
                | CoreExpr::CtorNullary { .. }
                | CoreExpr::GlobalRead { .. }
        )
}

// ---------------------------------------------------------------------------
// The transformation context
// ---------------------------------------------------------------------------

/// A tracked local binder.
struct Binder {
    /// Whether this binder OWNS a reference (let-bound values and parameters
    /// do; pattern-extraction outputs borrow the scrutinee block's fields).
    owned: bool,
    name: String,
    ty: CoreType,
}

/// M5.2 — the fresh-argument spine shape at a let binding's value, found BY
/// REFERENCE (nothing is cloned while detecting): the spine's temp lets in
/// source order plus the innermost non-consuming call that reads one of
/// them. See [`RcCtx::detect_fresh_spine`] / [`RcCtx::tx_let_fresh_spine`].
struct FreshSpine<'a> {
    /// The spine's temp lets in source order: (local, name, value, span).
    temps: Vec<(&'a LocalId, &'a str, &'a CoreExpr, &'a Span)>,
    /// The innermost node — the non-consuming call reading a spine temp.
    app: &'a CoreExpr,
}

struct RcCtx {
    prog: CoreProgram,
    /// Remaining textual read occurrences per local (move-on-last-use).
    uses: HashMap<LocalId, u32>,
    /// Binder state, keyed by local (ids are unique — no shadowing).
    binders: HashMap<LocalId, Binder>,
    /// Binders dying at the current region tail (carried through structural
    /// descent; consulted at exit points). At any region tail the in-scope
    /// heap binders are exactly those whose scopes end there.
    exits: Vec<LocalId>,
    /// Universality flag: false inside `if`/`match` branches and a
    /// short-circuit's RHS (moves require universal evaluation).
    uni: bool,
    /// Fresh-temp seed (above every local id in the program).
    next_temp: LocalId,
    /// Equality plans, transform visit order (fills [`RcTables::eq_plans`]).
    eq_plans: Vec<EqPlan>,
}

impl RcCtx {
    fn fresh_temp(&mut self) -> LocalId {
        let t = self.next_temp;
        self.next_temp += 1;
        t
    }

    fn push_binder(&mut self, local: LocalId, owned: bool, name: &str, ty: &CoreType) {
        self.binders.insert(local, Binder { owned, name: name.to_string(), ty: ty.clone() });
    }

    fn is_owned(&self, local: LocalId) -> bool {
        self.binders.get(&local).map(|b| b.owned).unwrap_or(false)
    }

    fn set_owned(&mut self, local: LocalId, owned: bool) {
        if let Some(b) = self.binders.get_mut(&local) {
            b.owned = owned;
        }
    }

    /// Snapshot of the exits binders' owned flags (exclusive-branch
    /// bookkeeping: each branch tail emits its own releases).
    fn snapshot(&self) -> Vec<(LocalId, bool)> {
        self.exits.iter().map(|&l| (l, self.is_owned(l))).collect()
    }
    fn restore(&mut self, snap: &[(LocalId, bool)]) {
        for (l, o) in snap {
            self.set_owned(*l, *o);
        }
    }

    /// Mark the exits binders consumed (an exit-position branch node fired
    /// every path's releases inside its branches).
    fn consume_exits(&mut self) {
        for l in self.exits.clone() {
            self.set_owned(l, false);
        }
    }

    /// Take the releases owed by `locals`: mark them released and build the
    /// unit-typed `Release` chain (left to right), or `None` when nothing is
    /// owed.
    fn take_releases(&mut self, locals: &[LocalId]) -> Option<CoreExpr> {
        let owed: Vec<LocalId> = locals.iter().copied().filter(|l| self.is_owned(*l)).collect();
        if owed.is_empty() {
            return None;
        }
        let mut chain: Option<CoreExpr> = None;
        for l in &owed {
            let (name, ty) = match self.binders.get(l) {
                Some(b) => (b.name.clone(), b.ty.clone()),
                None => (format!("_l{l}"), CoreType::Unit),
            };
            self.set_owned(*l, false);
            let rel = CoreExpr::Release {
                value: Box::new(CoreExpr::Var { local: *l, name, ty, span: Span::default() }),
                ty: CoreType::Unit,
                span: Span::default(),
            };
            chain = Some(match chain {
                None => rel,
                Some(prev) => CoreExpr::Sequence {
                    lhs: Box::new(prev),
                    rhs: Box::new(rel),
                    ty: CoreType::Unit,
                    span: Span::default(),
                },
            });
        }
        // The fold's rightmost element is the last release (unit-typed), so
        // the whole chain is unit-typed; used as a Sequence lhs or folded
        // into an exit continuation.
        chain
    }

    // -- reads -----------------------------------------------------------------

    /// Decrement the remaining-use count of `local` (one read occurrence is
    /// being processed).
    fn note_read(&mut self, local: LocalId) {
        if let Some(c) = self.uses.get_mut(&local) {
            *c = c.saturating_sub(1);
        }
    }

    /// A `Var` read transformed per position:
    /// - own position + heap + owning binder + last use + universal → MOVE
    ///   (marker; the obligation is consumed; no retain);
    /// - own position + heap otherwise (aliasing/store/branch, borrow binder,
    ///   or not last/universal) → RETAIN;
    /// - own position + untracked local (an RC temp flowing outward) → plain;
    /// - pure position / non-heap → plain borrow.
    fn tx_var(&mut self, local: LocalId, name: &str, ty: &CoreType, span: Span, own: bool) -> CoreExpr {
        self.note_read(local);
        let var = CoreExpr::Var { local, name: name.to_string(), ty: ty.clone(), span };
        if !own || !needs_rc(ty) {
            return var;
        }
        if !self.binders.contains_key(&local) {
            return var;
        }
        let last = self.uses.get(&local).copied().unwrap_or(0) == 0;
        if self.is_owned(local) && last && self.uni {
            self.set_owned(local, false);
            return CoreExpr::Move { value: Box::new(var), ty: ty.clone(), span };
        }
        CoreExpr::Retain { value: Box::new(var), ty: ty.clone(), span }
    }

    /// An expression in OWN position that is not a local read: statics
    /// (`Str`, payload-type `CtorNullary`) take the uniform retain (a runtime
    /// no-op while `rc == 0`); `Project` borrows a field of another block, so
    /// it retains the field when the field is heap-typed; fresh blocks
    /// (constructors, calls, records, conversions) are already owned.
    fn tx_own_expr(&mut self, e: CoreExpr, span: Span) -> CoreExpr {
        let ty = e.ty().clone();
        match &e {
            CoreExpr::Str { .. } | CoreExpr::CtorNullary { .. } | CoreExpr::Project { .. } if needs_rc(&ty) => {
                CoreExpr::Retain { value: Box::new(e), ty, span }
            }
            _ => e,
        }
    }

    // -- the transform -------------------------------------------------------------

    /// Transform `e`. `own`: the position consumes an owned reference (field
    /// store, call argument, let binding, global store, region result) or
    /// borrows (pure operators/comparisons/conditions). `exit`: the position
    /// is a region-result position (value leaves get the release wrap; marked
    /// calls run the pre-jump protocol). Branches and short-circuit RHS run
    /// with `uni = false`.
    fn tx(&mut self, e: &CoreExpr, own: bool, exit: bool) -> Result<CoreExpr, CoreError> {
        match e {
            // -- structural ------------------------------------------------------
            CoreExpr::Let { local, name, value, body, ty, span } => {
                // M5.2 lifetime strengthening: the canonical raw-builtin
                // idiom `let p = raw.addr_of (Bytes.create n) in body` —
                // mono tempes the fresh argument, and the temp's release must
                // cover the WHOLE body (every use of the returned address
                // sees a live buffer), not stop at the call. The spine flow
                // below binds the temp around the binding; it transforms
                // every piece exactly once BY REFERENCE and rebuilds the
                // output nodes from the transformed parts — no input clone,
                // so deep bodies (F4 constructor chains) never drive
                // recursion here.
                if let Some(spine) = self.detect_fresh_spine(value.as_ref()) {
                    return self.tx_let_fresh_spine(&spine, local, name, body, ty, *span, own, exit);
                }
                let mut v = self.tx(value, true, false)?;
                let span_v = v.span();
                v = self.tx_own_expr(v, span_v);
                let heap = needs_rc(v.ty());
                if heap {
                    self.push_binder(*local, true, name, v.ty());
                    self.exits.push(*local);
                }
                let b = self.tx(body, own, exit)?;
                if heap {
                    self.exits.pop();
                    // Exit position: the body's tail fired this binder's
                    // release (it rides the exits carry). Non-exit position:
                    // the binder dies when the body completes — release it
                    // after the body's value through a temp (unless a
                    // universal last-use move already consumed it).
                    if !exit && self.is_owned(*local) {
                        let (rname, rty) = match self.binders.get(local) {
                            Some(bd) => (bd.name.clone(), bd.ty.clone()),
                            None => (name.clone(), v.ty().clone()),
                        };
                        self.binders.remove(local);
                        let rel = CoreExpr::Release {
                            value: Box::new(CoreExpr::Var { local: *local, name: rname, ty: rty, span: *span }),
                            ty: CoreType::Unit,
                            span: *span,
                        };
                        let t = self.fresh_temp();
                        // The ORIGINAL binding and value stay in place — only
                        // the body is wrapped: the temp captures the body's
                        // value, the release runs after it and before the
                        // temp is read. (Replacing the whole Let here would
                        // drop the binding and its value: every read of the
                        // binder — the release itself included — would dangle.)
                        let wrap = CoreExpr::Let {
                            local: t,
                            name: format!("_x{t}"),
                            value: Box::new(b),
                            body: Box::new(CoreExpr::Sequence {
                                lhs: Box::new(rel),
                                rhs: Box::new(CoreExpr::Var { local: t, name: format!("_x{t}"), ty: ty.clone(), span: *span }),
                                ty: ty.clone(),
                                span: *span,
                            }),
                            ty: ty.clone(),
                            span: *span,
                        };
                        return Ok(CoreExpr::Let {
                            local: *local,
                            name: name.clone(),
                            value: Box::new(v),
                            body: Box::new(wrap),
                            ty: ty.clone(),
                            span: *span,
                        });
                    }
                    self.binders.remove(local);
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
            CoreExpr::Sequence { lhs, rhs, ty, span } => {
                let l = self.tx(lhs, false, false)?;
                let r = self.tx(rhs, own, exit)?;
                Ok(CoreExpr::Sequence { lhs: Box::new(l), rhs: Box::new(r), ty: ty.clone(), span: *span })
            }
            CoreExpr::If { cond, then_branch, else_branch, ty, span } => {
                let c = self.tx(cond, false, false)?;
                // Exclusive branches: each fires its own releases — snapshot /
                // restore the owed flags around them; at an exit the branches
                // consume the obligations on every path.
                let snap = self.snapshot();
                let saved_uni = std::mem::replace(&mut self.uni, false);
                let t = self.tx(then_branch, own, exit)?;
                self.restore(&snap);
                let e2 = self.tx(else_branch, own, exit)?;
                self.uni = saved_uni;
                if exit {
                    self.consume_exits();
                }
                Ok(CoreExpr::If {
                    cond: Box::new(c),
                    then_branch: Box::new(t),
                    else_branch: Box::new(e2),
                    ty: ty.clone(),
                    span: *span,
                })
            }
            CoreExpr::Match { scrut, arms, ty, span } => {
                let mut new_arms = Vec::with_capacity(arms.len());
                for arm in arms {
                    let snap = self.snapshot();
                    let saved_uni = std::mem::replace(&mut self.uni, false);
                    // Extraction outputs are borrow binders (the scrutinee
                    // block owns its fields); they die with the arm body.
                    let mut pushed = vec![];
                    for s in &arm.steps {
                        if let CoreStep::ExtractCtorField { out, ty: fty, .. }
                        | CoreStep::ExtractTupleField { out, ty: fty, .. } = s
                        {
                            self.push_binder(*out, false, &format!(".x{out}"), fty);
                            pushed.push(*out);
                        }
                    }
                    let body = self.tx(&arm.body, own, exit)?;
                    for l in pushed {
                        self.binders.remove(&l);
                    }
                    self.restore(&snap);
                    self.uni = saved_uni;
                    new_arms.push(CoreArm { steps: arm.steps.clone(), binds: arm.binds.clone(), body, span: arm.span });
                }
                if exit {
                    self.consume_exits();
                }
                Ok(CoreExpr::Match { scrut: *scrut, arms: new_arms, ty: ty.clone(), span: *span })
            }
            // -- calls -------------------------------------------------------------
            CoreExpr::App { callee, args, tail, ty, span } => {
                self.tx_app(callee, args, *tail, ty, *span, exit)
            }
            CoreExpr::Assign { global, value, ty, span } => {
                self.tx_assign(*global, value, ty, *span, exit)
            }
            // -- pure-operator children --------------------------------------------
            CoreExpr::Bin { op, ty, lhs, rhs, span } => {
                let l = self.tx(lhs, false, false)?;
                let r = self.tx(rhs, false, false)?;
                let node = CoreExpr::Bin { op: *op, ty: ty.clone(), lhs: Box::new(l), rhs: Box::new(r), span: *span };
                if exit {
                    self.exit_wrap(node, *span)
                } else {
                    Ok(node)
                }
            }
            CoreExpr::ShortCircuit { op, lhs, rhs, ty, span } => {
                let l = self.tx(lhs, false, false)?;
                // The RHS runs only when the LHS does not determine the
                // result: not universal (no moves inside it).
                let saved_uni = std::mem::replace(&mut self.uni, false);
                let r = self.tx(rhs, false, false)?;
                self.uni = saved_uni;
                let node = CoreExpr::ShortCircuit {
                    op: *op,
                    lhs: Box::new(l),
                    rhs: Box::new(r),
                    ty: ty.clone(),
                    span: *span,
                };
                if exit {
                    self.exit_wrap(node, *span)
                } else {
                    Ok(node)
                }
            }
            CoreExpr::Eq { cmp_ty, negated, lhs, rhs, ty, span } => {
                // Validate + record the structural equality plan (the table's
                // order = this transform's visit order).
                let plan = eq_plan(cmp_ty, &self.prog, &mut Vec::new())
                    .map_err(|e| CoreError::new(*span, e.msg))?;
                if matches!(plan, EqPlan::Impossible) {
                    return Err(CoreError::new(*span, "internal: equality on a function/file type reached the RC pass"));
                }
                self.eq_plans.push(plan);
                let l = self.tx(lhs, false, false)?;
                let r = self.tx(rhs, false, false)?;
                let node = CoreExpr::Eq {
                    cmp_ty: cmp_ty.clone(),
                    negated: *negated,
                    lhs: Box::new(l),
                    rhs: Box::new(r),
                    ty: ty.clone(),
                    span: *span,
                };
                if exit {
                    self.exit_wrap(node, *span)
                } else {
                    Ok(node)
                }
            }
            CoreExpr::Ord { op, domain, lhs, rhs, ty, span } => {
                // Ordering domains are concrete (int/char/string — §3.1): M4
                // emits the direct comparison / unsigned-byte lexicographic
                // loop per domain. The node carries the domain — no plan
                // table is needed (ADT/tuple ordering is a static error
                // upstream).
                let _ = domain;
                let l = self.tx(lhs, false, false)?;
                let r = self.tx(rhs, false, false)?;
                let node = CoreExpr::Ord {
                    op: *op,
                    domain: domain.clone(),
                    lhs: Box::new(l),
                    rhs: Box::new(r),
                    ty: ty.clone(),
                    span: *span,
                };
                if exit {
                    self.exit_wrap(node, *span)
                } else {
                    Ok(node)
                }
            }
            CoreExpr::Convert { from, to, value, ty, span } => {
                let v = self.tx(value, false, false)?;
                let node = CoreExpr::Convert { from: *from, to: *to, value: Box::new(v), ty: ty.clone(), span: *span };
                if exit {
                    self.exit_wrap(node, *span)
                } else {
                    Ok(node)
                }
            }
            CoreExpr::Not { value, ty, span } => {
                let v = self.tx(value, false, false)?;
                let node = CoreExpr::Not { value: Box::new(v), ty: ty.clone(), span: *span };
                if exit {
                    self.exit_wrap(node, *span)
                } else {
                    Ok(node)
                }
            }
            CoreExpr::Neg { ty, value, span } => {
                let v = self.tx(value, false, false)?;
                let node = CoreExpr::Neg { ty: ty.clone(), value: Box::new(v), span: *span };
                if exit {
                    self.exit_wrap(node, *span)
                } else {
                    Ok(node)
                }
            }
            // -- ownership-taking field lists ---------------------------------------
            CoreExpr::CtorConstruct { adt, tag, fields, ty, span } => {
                // Chain fast path (F4): right-nested constructor chains — the
                // shape a flat list literal lowers to — transform ITERATIVELY
                // (mirrors `crate::closure`): recursion depth is O(1) in the
                // chain length. Every chain link sits at FIELD position (own,
                // non-exit); this node's own exit handling applies once to the
                // assembled chain.
                if let Some(levels) = crate::core::ctor_chain_spine(e) {
                    let (last_node, last_pos) = *levels.last().expect("non-empty spine");
                    let inner = match last_node {
                        CoreExpr::CtorConstruct { fields, .. } => &fields[last_pos],
                        _ => unreachable!("spine links are constructors"),
                    };
                    let mut acc = Some(self.tx(inner, true, false)?);
                    for &(node, pos) in levels.iter().rev() {
                        if let CoreExpr::CtorConstruct { adt, tag, fields, ty, span } = node {
                            // The folded child is consumed exactly once — at
                            // the chain link. `take(pos)` / `skip(pos + 1)`
                            // exclude the link from both ordinary slices (a
                            // plain `split_at` on either side would leave the
                            // link in one of them and re-transform the whole
                            // sub-chain there — exponential).
                            let chain = acc.take().expect("every level consumes the fold");
                            let mut fs: Vec<CoreExpr> = Vec::with_capacity(fields.len());
                            for f in fields.iter().take(pos) {
                                let ft = self.tx(f, true, false)?;
                                let fspan = ft.span();
                                fs.push(self.tx_own_expr(ft, fspan));
                            }
                            fs.push(chain);
                            for f in fields.iter().skip(pos + 1) {
                                let ft = self.tx(f, true, false)?;
                                let fspan = ft.span();
                                fs.push(self.tx_own_expr(ft, fspan));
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
                    let acc = acc.expect("non-empty spine");
                    if exit {
                        return self.exit_wrap(acc, *span);
                    }
                    return Ok(acc);
                }
                let fs = self.tx_own_fields(fields)?;
                let node = CoreExpr::CtorConstruct { adt: *adt, tag: *tag, fields: fs, ty: ty.clone(), span: *span };
                if exit {
                    self.exit_wrap(node, *span)
                } else {
                    Ok(node)
                }
            }
            CoreExpr::TupleConstruct { fields, ty, span } => {
                let fs = self.tx_own_fields(fields)?;
                let node = CoreExpr::TupleConstruct { fields: fs, ty: ty.clone(), span: *span };
                if exit {
                    self.exit_wrap(node, *span)
                } else {
                    Ok(node)
                }
            }
            CoreExpr::ClosureConstruct { code, captures, ty, span } => {
                // Captures are owned by the record (retained/moved here —
                // brief §3.3); the record's destructor plan releases them.
                let mut cs = Vec::with_capacity(captures.len());
                for c in captures {
                    let ct = self.tx(c, true, false)?;
                    let span2 = ct.span();
                    cs.push(self.tx_own_expr(ct, span2));
                }
                let node = CoreExpr::ClosureConstruct { code: *code, captures: cs, ty: ty.clone(), span: *span };
                if exit {
                    self.exit_wrap(node, *span)
                } else {
                    Ok(node)
                }
            }
            // -- leaves ---------------------------------------------------------------
            CoreExpr::Var { local, name, ty, span } => {
                let v = self.tx_var(*local, name, ty, *span, own);
                if exit {
                    self.exit_wrap(v, *span)
                } else {
                    Ok(v)
                }
            }
            CoreExpr::GlobalRead { global, ty, span } => {
                // A heap-typed read in an owning position yields an owned copy
                // (the cell keeps its permanent reference); a pure position
                // borrows (the cell's reference keeps the block alive).
                let gty = self.prog.global_at(*global).ty.clone();
                let read = CoreExpr::GlobalRead { global: *global, ty: ty.clone(), span: *span };
                let v = if own && needs_rc(&gty) {
                    CoreExpr::Retain { value: Box::new(read), ty: ty.clone(), span: *span }
                } else {
                    read
                };
                if exit {
                    self.exit_wrap(v, *span)
                } else {
                    Ok(v)
                }
            }
            CoreExpr::Project { target, kind, ty, span } => {
                self.note_read(*target);
                let p = CoreExpr::Project { target: *target, kind: kind.clone(), ty: ty.clone(), span: *span };
                let v = if own { self.tx_own_expr(p, *span) } else { p };
                if exit {
                    self.exit_wrap(v, *span)
                } else {
                    Ok(v)
                }
            }
            CoreExpr::Str { static_id, ty, span } => {
                let node = CoreExpr::Str { static_id: *static_id, ty: ty.clone(), span: *span };
                let v = if own { self.tx_own_expr(node, *span) } else { node };
                if exit {
                    self.exit_wrap(v, *span)
                } else {
                    Ok(v)
                }
            }
            CoreExpr::CtorNullary { adt, tag, ty, span } => {
                let node = CoreExpr::CtorNullary { adt: *adt, tag: *tag, ty: ty.clone(), span: *span };
                let v = if own { self.tx_own_expr(node, *span) } else { node };
                if exit {
                    self.exit_wrap(v, *span)
                } else {
                    Ok(v)
                }
            }
            CoreExpr::Unit { .. } | CoreExpr::Int { .. } | CoreExpr::Char { .. } | CoreExpr::Bool { .. } => {
                // Non-heap immediates: no RC anywhere.
                let node = e.clone();
                if exit {
                    self.exit_wrap(node, e.span())
                } else {
                    Ok(node)
                }
            }
            other => Err(CoreError::new(
                other.span(),
                "internal: the RC pass saw a node it must not see (un-lifted lambda / raw function reference / nested RC op)",
            )),
        }
    }

    fn tx_own_fields(&mut self, fields: &[CoreExpr]) -> Result<Vec<CoreExpr>, CoreError> {
        let mut out = Vec::with_capacity(fields.len());
        for f in fields {
            let ft = self.tx(f, true, false)?;
            let span = ft.span();
            out.push(self.tx_own_expr(ft, span));
        }
        Ok(out)
    }

    /// Wrap a region-result value with the owed releases: evaluate `v` into a
    /// fresh temp, release the dying binders, then yield the temp (ownership
    /// transfers outward through it).
    fn exit_wrap(&mut self, v: CoreExpr, span: Span) -> Result<CoreExpr, CoreError> {
        let exits = self.exits.clone();
        let Some(rel) = self.take_releases(&exits) else { return Ok(v) };
        let t = self.fresh_temp();
        let ty = v.ty().clone();
        Ok(CoreExpr::Let {
            local: t,
            name: format!("_x{t}"),
            value: Box::new(v),
            body: Box::new(CoreExpr::Sequence {
                lhs: Box::new(rel),
                rhs: Box::new(CoreExpr::Var { local: t, name: format!("_x{t}"), ty: ty.clone(), span }),
                ty: ty.clone(),
                span,
            }),
            ty,
            span,
        })
    }

    /// Assignment: the fixed §3.3 order for heap-typed globals — evaluate the
    /// RHS to an owned value (into a temp), release the old cell value, store
    /// the new. Scalar globals keep the plain node (value-then-store is the
    /// whole order there).
    fn tx_assign(
        &mut self,
        global: GlobalId,
        value: &CoreExpr,
        _ty: &CoreType,
        span: Span,
        exit: bool,
    ) -> Result<CoreExpr, CoreError> {
        let gty = self.prog.global_at(global).ty.clone();
        let mut v = self.tx(value, true, false)?;
        let span_v = v.span();
        v = self.tx_own_expr(v, span_v);
        let result = if needs_rc(&gty) {
            let t = self.fresh_temp();
            let store = CoreExpr::Assign {
                global,
                value: Box::new(CoreExpr::Var { local: t, name: format!("_s{t}"), ty: gty.clone(), span }),
                ty: CoreType::Unit,
                span,
            };
            let release_old = CoreExpr::Release {
                value: Box::new(CoreExpr::GlobalRead { global, ty: gty.clone(), span }),
                ty: CoreType::Unit,
                span,
            };
            let seq = CoreExpr::Sequence {
                lhs: Box::new(release_old),
                rhs: Box::new(store),
                ty: CoreType::Unit,
                span,
            };
            CoreExpr::Let {
                local: t,
                name: format!("_s{t}"),
                value: Box::new(v),
                body: Box::new(seq),
                ty: CoreType::Unit,
                span,
            }
        } else {
            CoreExpr::Assign { global, value: Box::new(v), ty: CoreType::Unit, span }
        };
        if exit {
            self.exit_wrap(result, span)
        } else {
            Ok(result)
        }
    }

    /// M5.2 (brief §3.4 ownership rule): does this callee's runtime routine
    /// BORROW its heap arguments instead of consuming them? The hand-written
    /// runtime helpers never release their arguments: the `raw` namespace
    /// members and the `__ml8_*` internal primitives. Every other direct
    /// target consumes per the standard discipline — compiled stdlib/user
    /// functions (`CoreCallee::Func`: parameters are owned by the callee and
    /// released at its exit), extern wrappers (`CoreCallee::Extern`: scalar-only
    /// types, M2 — no heap argument can exist), computed function values
    /// (`CoreCallee::Value`: always compiled code), and the standalone-path
    /// namespace imports (a `CoreCallee::Builtin` with another namespace: an
    /// external object provides the target and owns its contract — the
    /// consuming semantics stand). Flat conversions never reach a call node
    /// (they are `CoreExpr::Convert`, scalar endpoints — no RC anywhere).
    fn callee_borrows_args(&self, callee: &CoreCallee) -> bool {
        match callee {
            CoreCallee::Builtin { builtin } => {
                let b = &self.prog.builtins[*builtin as usize];
                b.primitive || b.ns.as_deref() == Some("raw")
            }
            _ => false,
        }
    }

    /// M5.2: rewrite the argument list of a non-consuming call for the borrow
    /// discipline. Every FRESH owned heap argument ([`fresh_heap_arg`]) slot
    /// becomes a read of a synthesized temp (source order); every other slot —
    /// an existing-owner read or a scalar — stays inline unchanged. Returns
    /// `(new_args, temps)`: the caller binds the `temps` around the call with
    /// real `Let` nodes routed back through [`Self::tx`], so each temp gets the
    /// standard let discipline (owning binder, region-tail release,
    /// exclusive-branch bookkeeping) and the block outlives the call.
    fn split_fresh_args(&mut self, args: &[CoreExpr], span: Span) -> (Vec<CoreExpr>, Vec<(LocalId, CoreExpr)>) {
        let mut temps: Vec<(LocalId, CoreExpr)> = vec![];
        let mut new_args: Vec<CoreExpr> = Vec::with_capacity(args.len());
        for a in args {
            if fresh_heap_arg(a) {
                let t = self.fresh_temp();
                let aty = a.ty().clone();
                temps.push((t, a.clone()));
                new_args.push(CoreExpr::Var { local: t, name: format!("_a{t}"), ty: aty, span });
            } else {
                new_args.push(a.clone());
            }
        }
        (new_args, temps)
    }

    /// M5.2 — the fresh-argument spine shape at a let binding's value, found
    /// BY REFERENCE (nothing is cloned while detecting). See [`FreshSpine`]
    /// and [`Self::tx_let_fresh_spine`].
    ///
    /// Detect the spine shape: the value is a non-empty Let spine whose
    /// innermost node is a NON-CONSUMING call ([`Self::callee_borrows_args`])
    /// that reads at least one spine temp's heap value as an argument (the
    /// fresh/temp class the borrow discipline governs — a scalar-only call or
    /// a consuming callee has no lifetime question and takes the untouched
    /// path). Detection borrows only; the fire path transforms by reference.
    fn detect_fresh_spine<'a>(&self, value: &'a CoreExpr) -> Option<FreshSpine<'a>> {
        let mut temps: Vec<(&LocalId, &str, &CoreExpr, &Span)> = vec![];
        let mut inner = value;
        while let CoreExpr::Let { local: sl, name: sn, value: sv, body: sb, span: ss, .. } = inner {
            temps.push((sl, sn, sv, ss));
            inner = &**sb;
        }
        if temps.is_empty() {
            return None;
        }
        let app = match inner {
            CoreExpr::App { callee, .. } if self.callee_borrows_args(callee) => inner,
            _ => return None,
        };
        let feeds = match app {
            CoreExpr::App { args, .. } => args.iter().any(|a| match a {
                CoreExpr::Var { local: al, ty: aty, .. } | CoreExpr::Project { target: al, ty: aty, .. } => {
                    needs_rc(aty) && temps.iter().any(|(tl, _, _, _)| **tl == *al)
                }
                _ => false,
            }),
            _ => false,
        };
        if !feeds {
            return None;
        }
        Some(FreshSpine { temps, app })
    }

    /// M5.2 lifetime strengthening — the fire path for [`Self::detect_fresh_spine`].
    ///
    /// Binds the spine temps around the WHOLE binding, mirroring the Let
    /// case's own discipline, and rebuilds the output nodes from the
    /// transformed pieces — every input piece is transformed exactly once,
    /// BY REFERENCE (`tx` takes `&CoreExpr`), so no deep clone ever happens
    /// and F4 chain-depth bodies stay iterative:
    ///
    /// 1. each spine value transforms in own position (as a Let value would);
    ///    heap-typed ones register an owning binder + exits entry;
    /// 2. the call transforms (its spine-temp arguments take the BORROW path
    ///    — plain reads: the temps keep their references);
    /// 3. the binding's own value-side bookkeeping follows the Let case
    ///    (own-position transform result → binder + exits when heap-typed);
    /// 4. the body transforms with the temps AND the binding on `exits` —
    ///    exit points inside the body release them (region-exit timing);
    /// 5. after the body: the exits entries pop (LIFO), and at a non-exit
    ///    position any still-owned binder gets the standard release wrap —
    ///    the block lives until the end of the enclosing statement;
    /// 6. the output stack `Let(s1) … Let(sk) Let(binding)` is rebuilt from
    ///    the transformed values (evaluation order unchanged: spine values,
    ///    call, body).
    ///
    /// The address a non-consuming call returns is a BORROW: the caller must
    /// keep the buffer alive while using it past the binding's scope (brief
    /// §3.4 — the runtime cannot check this; `raw` is the unchecked boundary).
    #[allow(clippy::too_many_arguments)]
    fn tx_let_fresh_spine(
        &mut self,
        spine: &FreshSpine,
        local: &LocalId,
        name: &str,
        body: &CoreExpr,
        ty: &CoreType,
        span: Span,
        own: bool,
        exit: bool,
    ) -> Result<CoreExpr, CoreError> {
        // 1. The spine temps, in source order (mirrors the Let case's value
        //    handling + binder registration). Only heap-typed temps register
        //    (a scalar temp is a plain binding — no binder, no exits entry).
        let mut spine_values: Vec<CoreExpr> = Vec::with_capacity(spine.temps.len());
        let mut spine_exits: Vec<LocalId> = vec![];
        let mut dying: Vec<LocalId> = vec![];
        for &(sl, _sn, sv, _ss) in &spine.temps {
            let vi = self.tx(sv, true, false)?;
            let span_v = sv.span();
            let vi = self.tx_own_expr(vi, span_v);
            if needs_rc(vi.ty()) {
                self.push_binder(*sl, true, _sn, vi.ty());
                self.exits.push(*sl);
                spine_exits.push(*sl);
                dying.push(*sl);
            }
            spine_values.push(vi);
        }
        // 2. The call (the binding's new value): own position, never exit —
        //    exactly how the Let case transforms its value.
        let mut app = self.tx(spine.app, true, false)?;
        let span_app = spine.app.span();
        app = self.tx_own_expr(app, span_app);
        // 3. The binding's own binder bookkeeping (Let case, verbatim shape).
        let heap = needs_rc(app.ty());
        if heap {
            self.push_binder(*local, true, name, app.ty());
            self.exits.push(*local);
            dying.push(*local);
        }
        // 4. The body — the spine temps AND the binding ride `exits` through
        //    it, so every exit point inside releases them (region-exit
        //    timing) while plain evaluations see live buffers.
        let mut b = self.tx(body, own, exit)?;
        // 5. Pop LIFO — exactly the entries this flow pushed (the binding
        //    first, then the heap-typed spine temps in reverse; scalar temps
        //    never pushed), then the non-exit release wrap: the standard "dies
        //    when the body completes" timing for every still-owned binder of
        //    this node.
        if heap {
            self.exits.pop();
        }
        for &l in spine_exits.iter().rev() {
            let popped = self.exits.pop();
            debug_assert_eq!(popped, Some(l), "spine exits must pop LIFO");
        }
        if !exit {
            // Binder-map asymmetry vs the plain Let case (reviewer INFO I1,
            // recorded harmless — comment only, no behavioural change): the
            // plain Let path REMOVES the local from `binders` after building
            // its release wrap; `take_releases` here only flips owned=false
            // and leaves the (now unowned) entry in the map. Harmless
            // because local ids are unique (no shadowing), `is_owned` reads
            // false for the stale entry, and nothing downstream re-owns it —
            // the leftover entry is inert.
            if let Some(rel) = self.take_releases(&dying) {
                let t = self.fresh_temp();
                let ty_wrap = ty.clone();
                let ty_var = ty.clone();
                b = CoreExpr::Let {
                    local: t,
                    name: format!("_x{t}"),
                    value: Box::new(b),
                    body: Box::new(CoreExpr::Sequence {
                        lhs: Box::new(rel),
                        rhs: Box::new(CoreExpr::Var { local: t, name: format!("_x{t}"), ty: ty_var, span }),
                        ty: ty_wrap.clone(),
                        span,
                    }),
                    ty: ty_wrap,
                    span,
                };
            }
        }
        // 6. Rebuild the output stack from the transformed pieces.
        let mut acc = CoreExpr::Let {
            local: *local,
            name: name.to_string(),
            value: Box::new(app),
            body: Box::new(b),
            ty: ty.clone(),
            span,
        };
        for ((sl, sn, _sv, ss), vi) in spine.temps.iter().zip(spine_values.into_iter()).rev() {
            acc = CoreExpr::Let {
                local: **sl,
                name: (*sn).to_string(),
                value: Box::new(vi),
                body: Box::new(acc),
                // Let.ty = the let expression's type = its body's type; the
                // whole stack shares the original binding's type (the same
                // stamping mono's own `wrap_lets` applies).
                ty: ty.clone(),
                span: **ss,
            };
        }
        Ok(acc)
    }

    /// Application: argument transformation, env-cell ownership, and the
    /// tail-call pre-jump protocol for marked calls.
    fn tx_app(
        &mut self,
        callee: &CoreCallee,
        args: &[CoreExpr],
        tail: TailMark,
        ty: &CoreType,
        span: Span,
        exit: bool,
    ) -> Result<CoreExpr, CoreError> {
        let is_tail = tail != TailMark::NonTail;
        // M5.2: a non-consuming callee borrows its heap arguments. A FRESH
        // owned value in an argument position would evaporate (the callee
        // never releases it), so bind it to a synthesized temp through the
        // standard let discipline: rewrite the call, wrap it in the temps'
        // `Let`s and recurse — the Let case then owns the binder, its
        // region-tail release and the exclusive-branch bookkeeping. The
        // recursive call sees only temp reads (never fresh again), so this
        // terminates.
        if self.callee_borrows_args(callee) && args.iter().any(|a| fresh_heap_arg(a)) {
            let (new_args, hoists) = self.split_fresh_args(args, span);
            let mut acc = CoreExpr::App {
                callee: callee.clone(),
                args: new_args,
                tail,
                ty: ty.clone(),
                span,
            };
            for (t, v) in hoists.into_iter().rev() {
                acc = CoreExpr::Let {
                    local: t,
                    name: format!("_a{t}"),
                    value: Box::new(v),
                    body: Box::new(acc),
                    // Let.ty is the LET expression's type = its body's type:
                    // every synthesized temp lets the call through unchanged.
                    ty: ty.clone(),
                    span,
                };
            }
            return self.tx(&acc, true, exit);
        }
        let borrow = self.callee_borrows_args(callee);
        // Arguments: own position, never tail, evaluation order preserved.
        // Under `borrow` a heap-typed argument is an existing-owner read (the
        // fresh shapes were hoisted above): the own-position discipline is
        // suppressed so the read stays PLAIN — no move (which would
        // evaporate the owner's release into a callee that never releases)
        // and no retain (which would orphan +1 the same way). The owner keeps
        // its reference and releases at its normal scope exit. Scalars take
        // the unchanged path (no RC exists at scalar types).
        let mut arg_exprs = Vec::with_capacity(args.len());
        let mut temps: Vec<(LocalId, CoreExpr)> = vec![];
        for a in args {
            let heap_borrow = borrow && needs_rc(a.ty());
            let mut at = self.tx(a, !heap_borrow, false)?;
            if !heap_borrow {
                let span_a = a.span();
                at = self.tx_own_expr(at, span_a);
            }
            if is_tail && !matches!(at, CoreExpr::Move { .. }) && contains_dangerous_read(&at) {
                // A read the pre-jump releases could invalidate (a heap
                // binder's cell, or any read through a block): temp it so the
                // read/retain lands before the releases (the temp moves into
                // the call by convention). A `Move{Var}` stays inline — the
                // binder is consumed and never released.
                let t = self.fresh_temp();
                temps.push((t, at));
                let aty = a.ty().clone();
                arg_exprs.push(CoreExpr::Var { local: t, name: format!("_a{t}"), ty: aty, span });
            } else {
                arg_exprs.push(at);
            }
        }
        // Env cell: the hidden parameter takes an owned reference (the callee
        // owns it per the closure ABI).
        let mut env_temp: Option<(LocalId, CoreExpr)> = None;
        let mut callee_final = callee.clone();
        if let CoreCallee::Value { local } = callee {
            let l = *local;
            let (name, lty) = match self.binders.get(&l) {
                Some(b) => (b.name.clone(), b.ty.clone()),
                None => (format!("_f{l}"), CoreType::Fun(std::sync::Arc::new(crate::core::CoreFunNode {
                    arg: CoreType::Unit,
                    res: CoreType::Unit,
                }))),
            };
            self.note_read(l);
            let last = self.uses.get(&l).copied().unwrap_or(0) == 0;
            if needs_rc(&lty) {
                if self.is_owned(l) && last && self.uni {
                    // Move into the env cell: the obligation is consumed; M4
                    // passes the local's cell (static convention, no op).
                    self.set_owned(l, false);
                } else {
                    // Retain through a temp so the copy lands before any
                    // interleaved release (and exists as a cell for the env).
                    let t = self.fresh_temp();
                    env_temp = Some((
                        t,
                        CoreExpr::Retain {
                            value: Box::new(CoreExpr::Var { local: l, name: name.clone(), ty: lty.clone(), span }),
                            ty: lty.clone(),
                            span,
                        },
                    ));
                    callee_final = CoreCallee::Value { local: t };
                }
            }
        }
        let app_ty = ty.clone();
        let mut acc = CoreExpr::App { callee: callee_final, args: arg_exprs, tail, ty: app_ty, span };
        if is_tail {
            // Pre-jump protocol: release every owning binder dying here.
            let exits = self.exits.clone();
            if let Some(rel) = self.take_releases(&exits) {
                let app_ty = acc.ty().clone();
                acc = CoreExpr::Sequence { lhs: Box::new(rel), rhs: Box::new(acc), ty: app_ty, span };
            }
        }
        if let Some((t, v)) = env_temp {
            let app_ty = acc.ty().clone();
            acc = CoreExpr::Let {
                local: t,
                name: format!("_e{t}"),
                value: Box::new(v),
                body: Box::new(acc),
                ty: app_ty,
                span,
            };
        }
        for (t, v) in temps.into_iter().rev() {
            let app_ty = acc.ty().clone();
            acc = CoreExpr::Let {
                local: t,
                name: format!("_a{t}"),
                value: Box::new(v),
                body: Box::new(acc),
                ty: app_ty,
                span,
            };
        }
        if !is_tail && exit {
            // A non-marked call at a region-result position (defensive: the
            // closure pass marks every tail-position call) still owes the
            // region's releases.
            return self.exit_wrap(acc, span);
        }
        Ok(acc)
    }
}

// ---------------------------------------------------------------------------
// Driver
// ---------------------------------------------------------------------------

/// The RC ownership pass: insert the explicit retain/release/move operations,
/// rewrite heap-typed assignments to the §3.3 order, fill the destructor /
/// equality / needs-RC tables, and refresh the per-function ABI numbers.
///
/// The first error wins (the pipeline's report-first-error policy). Runs on a
/// scoped 32 MiB worker; deep constructor chains transform iteratively and
/// the Core-depth guard ([`crate::core::CORE_DEPTH_LIMIT`]) plus the layout
/// ceiling check ([`crate::core::check_layout_ceilings`]) reject over-deep /
/// over-wide input with clean diagnostics (module docs, "Stack discipline").
pub fn rc_pass(prog: CoreProgram) -> Result<CoreProgram, CoreError> {
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(crate::infer::TYPECHECK_STACK_SIZE)
            .spawn_scoped(s, move || rc_inner(prog))
            .expect("spawn ml8 RC thread")
            .join()
            .unwrap_or_else(|payload| std::panic::resume_unwind(payload))
    })
}

fn rc_inner(prog: CoreProgram) -> Result<CoreProgram, CoreError> {
    // F9: the overflow-safe payload-ceiling check for every interned tuple
    // layout (the ADT path checks at mono time; closure-capture layouts are
    // checked where they are computed).
    crate::core::check_layout_ceilings(&prog)?;
    // F4 backstop: the Core-depth guard (positioned diagnostic, never an
    // abort) — also when `rc_pass` is entered directly (the closure pass
    // checks too; this keeps the public stage self-protecting).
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
    // Fresh-temp seed above every local id in the program.
    let mut seed: LocalId = 0;
    for f in &prog.functions {
        if let Some(b) = &f.body {
            walk(b, &mut |x| seed = seed.max(max_local_of(x)));
        }
        for p in &f.params {
            seed = seed.max(p.local);
        }
    }
    for g in &prog.globals {
        if let Some(i) = &g.init {
            walk(i, &mut |x| seed = seed.max(max_local_of(x)));
        }
    }
    seed += 1;

    let mut ctx = RcCtx {
        prog,
        uses: HashMap::new(),
        binders: HashMap::new(),
        exits: vec![],
        uni: true,
        next_temp: seed,
        eq_plans: vec![],
    };
    ctx.run()?;
    ctx.validate()?;
    let mut prog = ctx.prog;
    let eq_plans = std::mem::take(&mut ctx.eq_plans);
    fill_tables(&mut prog)?;
    prog.rc.eq_plans = eq_plans;
    // Refresh the ABI numbers over the final IR (the pass added let temps;
    // it adds no calls, so saves_hl/max_out_args recompute identically).
    refresh_abis(&mut prog);
    Ok(prog)
}

/// Every local id referenced or bound in `e` (including match-step ids, which
/// `walk` does not descend into).
fn max_local_of(e: &CoreExpr) -> LocalId {
    let mut m: LocalId = 0;
    walk(e, &mut |x| {
        match x {
            CoreExpr::Var { local, .. } | CoreExpr::Project { target: local, .. } => m = m.max(*local),
            CoreExpr::Let { local, .. } => m = m.max(*local),
            CoreExpr::Match { scrut, .. } => m = m.max(*scrut),
            CoreExpr::App { callee: CoreCallee::Value { local }, .. } => m = m.max(*local),
            _ => {}
        }
    });
    if let CoreExpr::Match { arms, .. } = e {
        for arm in arms {
            for s in &arm.steps {
                match s {
                    CoreStep::ExtractCtorField { out, .. } | CoreStep::ExtractTupleField { out, .. } => {
                        m = m.max(*out)
                    }
                    CoreStep::TestTag { value, .. }
                    | CoreStep::TestIntEq { value, .. }
                    | CoreStep::TestCharEq { value, .. }
                    | CoreStep::TestBoolEq { value, .. }
                    | CoreStep::TestStrEq { value, .. } => m = m.max(*value),
                }
            }
        }
    }
    // Nested matches (steps live on every Match node in the tree).
    walk(e, &mut |x| {
        if let CoreExpr::Match { arms, .. } = x {
            for arm in arms {
                for s in &arm.steps {
                    match s {
                        CoreStep::ExtractCtorField { out, .. } | CoreStep::ExtractTupleField { out, .. } => {
                            m = m.max(*out)
                        }
                        CoreStep::TestTag { value, .. }
                        | CoreStep::TestIntEq { value, .. }
                        | CoreStep::TestCharEq { value, .. }
                        | CoreStep::TestBoolEq { value, .. }
                        | CoreStep::TestStrEq { value, .. } => m = m.max(*value),
                    }
                }
            }
        }
    });
    m
}

impl RcCtx {
    fn run(&mut self) -> Result<(), CoreError> {
        // Function bodies, id order (the closure pass's order).
        let count = self.prog.functions.len();
        for fid in 0..count {
            let (span, body) = {
                let f = &mut self.prog.functions[fid];
                (f.span, std::mem::take(&mut f.body))
            };
            let Some(body) = body else {
                return Err(CoreError::new(span, format!("internal: function {} has no body at the RC pass", fid)));
            };
            self.uses.clear();
            self.binders.clear();
            self.exits.clear();
            self.uni = true;
            // Parameters are owned binders dying at the body tail.
            for p in self.prog.functions[fid].params.clone() {
                if needs_rc(&p.ty) {
                    self.push_binder(p.local, true, &p.name, &p.ty);
                    self.exits.push(p.local);
                }
            }
            count_uses(&body, &mut self.uses);
            let b = self.tx(&body, true, true)?;
            self.prog.functions[fid].body = Some(Box::new(b));
        }
        // Global initialisers, `inits` order (never tail — their result is
        // stored; the closure pass already marked their calls NonTail).
        let inits = self.prog.inits.clone();
        for gid in inits {
            let init = std::mem::take(&mut self.prog.globals[gid as usize].init);
            let Some(init) = init else {
                return Err(CoreError::new(
                    self.prog.globals[gid as usize].span,
                    format!("internal: global {} has no initialiser at the RC pass", gid),
                ));
            };
            self.uses.clear();
            self.binders.clear();
            self.exits.clear();
            self.uni = true;
            count_uses(&init, &mut self.uses);
            let i = self.tx(&init, true, true)?;
            self.prog.globals[gid as usize].init = Some(Box::new(i));
        }
        Ok(())
    }

    /// Post-transform check: no un-lifted lambda / raw function reference
    /// survives into the final IR.
    fn validate(&self) -> Result<(), CoreError> {
        let mut err: Option<CoreError> = None;
        let mut check = |e: &CoreExpr| {
            if err.is_some() {
                return;
            }
            match e {
                CoreExpr::Lambda { span, .. }
                | CoreExpr::FuncRef { span, .. }
                | CoreExpr::BuiltinRef { span, .. }
                | CoreExpr::ExternRef { span, .. } => {
                    err = Some(CoreError::new(
                        *span,
                        "internal: a frontend node survived into the final IR (closure conversion must eliminate it)",
                    ));
                }
                _ => {}
            }
        };
        for f in &self.prog.functions {
            if let Some(b) = &f.body {
                walk(b, &mut check);
            }
        }
        for g in &self.prog.globals {
            if let Some(i) = &g.init {
                walk(i, &mut check);
            }
        }
        match err {
            Some(e) => Err(e),
            None => Ok(()),
        }
    }
}

// ---------------------------------------------------------------------------
// Tables
// ---------------------------------------------------------------------------

/// Fill the destructor plans and the per-type needs-RC verdicts.
fn fill_tables(prog: &mut CoreProgram) -> Result<(), CoreError> {
    use crate::core::DtorPlan;
    // Destructor plans per ADT instance.
    let mut adt_dtors: Vec<Option<DtorPlan>> = Vec::with_capacity(prog.adts.len());
    for adt in &prog.adts {
        if adt.immediate {
            // Tag-byte immediates: no block, no RC, no destructor.
            adt_dtors.push(None);
            continue;
        }
        let nil = adt.ctors.iter().find(|c| c.name == "[]");
        let cons = adt.ctors.iter().find(|c| c.name == "::");
        if let (Some(nil), Some(cons)) = (nil, cons) {
            if cons.fields.len() == 2 {
                // Single-spine list: the loop plan (no per-element worklist
                // traffic, no recursion — brief §3.3). The head fields are
                // PRE-FILTERED to the pointer fields only (mirroring
                // TagDispatch): an inline head byte (`list i8`, `list col`)
                // has nothing to release — the loop frees the cell and
                // follows the tail. Field 1 is the tail LINK (followed, not
                // released) and never appears here.
                let head_fields: Vec<usize> = cons
                    .fields
                    .iter()
                    .enumerate()
                    .filter(|(i, f)| *i != 1 && f.is_pointer)
                    .map(|(i, _)| i)
                    .collect();
                adt_dtors.push(Some(DtorPlan::SpineLoop {
                    cons_tag: cons.tag,
                    nil_tag: nil.tag,
                    head_fields,
                    tail_field: 1,
                    payload_size: cons.payload_size,
                }));
                continue;
            }
        }
        // Tag-dispatched: release exactly the actual constructor's pointer
        // fields, then return the block to the allocator.
        let mut tag_fields = Vec::with_capacity(adt.ctors.len());
        let mut payload_size = 0u16;
        for ctor in &adt.ctors {
            tag_fields.push(ctor.fields.iter().enumerate().filter(|(_, f)| f.is_pointer).map(|(i, _)| i).collect());
            payload_size = payload_size.max(ctor.payload_size);
        }
        adt_dtors.push(Some(DtorPlan::TagDispatch { tag_fields, payload_size }));
    }
    prog.rc.adt_dtors = adt_dtors;

    // Closure-record destructors: one per stage wrapper (the records they are
    // entered through); pointer captures released, then the record returned.
    let mut closure_dtors: Vec<Option<DtorPlan>> = vec![None; prog.functions.len()];
    for f in &prog.functions {
        if f.abi.shape == CoreFnShape::Closure {
            let pointer_captures: Vec<usize> = f
                .abi
                .captures
                .iter()
                .enumerate()
                .filter(|(_, c)| c.is_pointer)
                .map(|(i, _)| i)
                .collect();
            let payload_size: u16 = f.abi.captures.iter().map(|c| c.offset + c.size).max().unwrap_or(2);
            closure_dtors[f.id as usize] = Some(DtorPlan::Closure { pointer_captures, payload_size });
        }
    }
    prog.rc.closure_dtors = closure_dtors;

    // string / bytes: header + length + bytes — no pointer children.
    prog.rc.seq_dtor = Some(DtorPlan::Leaf);
    // file: the kernel struct handle has no ml8-owned pointer children.
    prog.rc.file_dtor = Some(DtorPlan::Leaf);

    // Per-interned-type needs-RC verdicts.
    prog.rc.needs_rc = prog.types.iter().map(|e| needs_rc(&e.ty)).collect();
    Ok(())
}

/// Refresh every instance's ABI numbers over the FINAL IR.
fn refresh_abis(prog: &mut CoreProgram) {
    for f in prog.functions.iter_mut() {
        let mut facts = crate::closure::AbiFacts::default();
        if let Some(body) = &f.body {
            crate::closure::collect_abi_facts(body, &mut facts);
        }
        f.abi.arity = f.params.len() as u16;
        f.abi.saves_hl = facts.saves_hl;
        f.abi.max_out_args = facts.max_out_args;
        f.abi.frame_cells = (facts.binders.len() + f.params.len()) as u16;
    }
}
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
//!   own-position rules; the record's [`crate::core::DtorPlan::Closure`] releases the
//!   pointer captures — their single release point.
//! - **Indirect calls**: the hidden env cell transfers an owned reference per
//!   the closure ABI (the callee owns it and releases it at its exit or
//!   before its own tail jump): a last-use read moves it inline (static
//!   convention — no runtime op); otherwise the pass rewrites through a temp
//!   (`Let { t, Retain(env), … }`) so the retain lands before any
//!   interleaved release.
//! - **Tail calls** get the pre-jump protocol (below).
//! - **Plans** filled into [`crate::core::RcTables`]: per-ADT-instance and per-closure
//!   destructor plans, the string/bytes/file leaf destructors, one equality
//!   plan per `Eq` node, and the per-interned-type [`needs_rc`] verdicts.
//! - The per-function [`crate::core::CoreFnAbi`] numbers are **refreshed** (the pass may
//!   add let temps; it adds no calls, so `saves_hl`/`max_out_args` recompute
//!   identically).
//!
//! # The worklist release protocol (pinned for M4; brief §3.3)
//!
//! `release(ptr)` (what a [`CoreExpr::Release`] emits) decrements the block's
//! `rc` (a no-op while `rc == 0` — static data); when it reaches zero the
//! dead block is threaded onto the **global worklist using the dead block's
//! `rc` field as the next pointer**, and the drain loop runs iteratively: for
//! each block, its type's [`crate::core::DtorPlan`] releases the block's child pointer
//! fields (each child via `release` — children land on the worklist too),
//! then the block itself is returned to the allocator. Nothing ever recurses
//! over data depth: a 1000-node list frees in one O(n) drain, and list
//! destructor plans use the **single-spine loop** optimisation
//! ([`crate::core::DtorPlan::SpineLoop`]) to avoid the worklist traffic entirely. The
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
    AdtInstId, CoreCallee, CoreError, CoreExpr, CoreFnShape, CoreProgram, CoreStep, CoreType,
    EqPlan, LocalId, TypeIndex,
};
use crate::types::AdtDef;

use ctx::RcCtx;
use walk::walk;

mod ctx;
mod tx;
mod walk;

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
/// Eq node in [`crate::core::RcTables::eq_plans`]). See [`EqPlan`] — recursion is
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
        CoreType::Fun(_) | CoreType::File => Err(CoreError::internal(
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
                CoreError::internal(format!("internal: ADT instance of `{}` not registered", def.name))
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
// Driver
// ---------------------------------------------------------------------------

/// The RC ownership pass: insert the explicit retain/release/move operations,
/// rewrite heap-typed assignments to the §3.3 order, fill the destructor /
/// equality / needs-RC tables, and refresh the per-function ABI numbers.
///
/// The first error wins (the pipeline's report-first-error policy). Runs on a
/// scoped 32 MiB worker; deep constructor chains transform iteratively and
/// the Core-depth guard ([`crate::core::CORE_DEPTH_LIMIT`]) plus the layout
/// ceiling check (`crate::core::check_layout_ceilings`) reject over-deep /
/// over-wide input with clean diagnostics (module docs, "Stack discipline").
pub fn rc_pass(prog: CoreProgram) -> Result<CoreProgram, CoreError> {
    crate::on_worker("RC", move || rc_inner(prog))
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

use std::collections::HashMap;

use crate::core::{CoreCallee, CoreExpr, CoreStep, LocalId};

use super::needs_rc;

// ---------------------------------------------------------------------------
// Expression walking helpers
// ---------------------------------------------------------------------------

/// Pre-order visit of every expression node (match steps carry ids, not
/// expressions — step locals are visited separately where needed). The shared
/// walker is ITERATIVE (explicit stack — F4: deep constructor chains from flat
/// list literals must never drive recursion).
pub(super) fn walk(e: &CoreExpr, f: &mut dyn FnMut(&CoreExpr)) {
    crate::core::walk_expr(e, f)
}

/// Does this expression contain a read that the pre-jump releases could
/// invalidate? Dangerous reads: a `Var` of a heap-typed local (its binder is
/// a release candidate) and **any** `Project` (it reads *through* a block —
/// the target block may be released and freed even when the projected field
/// is a scalar). Scalar `Var` reads of untracked/scalar locals and static
/// `GlobalRead`s (the cell keeps its permanent reference) are safe inline.
pub(super) fn contains_dangerous_read(e: &CoreExpr) -> bool {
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
pub(super) fn count_uses(e: &CoreExpr, uses: &mut HashMap<LocalId, u32>) {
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
pub(super) fn fresh_heap_arg(e: &CoreExpr) -> bool {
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

use std::collections::{HashMap, HashSet};

use crate::core::{
    AdtInstId, CoreArm, CoreCallee, CoreExpr, CoreProgram, CoreProject, CoreStep, CoreType,
    LocalId, TypeIndex,
};

use crate::span::Span;

// ---------------------------------------------------------------------------
// Local-reference scan (free-variable computation + validation)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum RefKind {
    Read,
    Bind,
}

#[derive(Clone)]
pub(super) struct RefRec {
    pub(super) local: LocalId,
    pub(super) kind: RefKind,
    /// For reads: the best available source name/type/span (used to build
    /// capture parameters). Reads that reference a local by id only (env
    /// heads, scrutinees, extractions, projections) carry derived types where
    /// the node evidence provides them; `None` only when nothing recovers it
    /// (the lift paths report a clean diagnostic in that case — never a
    /// panic).
    pub(super) name: Option<String>,
    pub(super) ty: Option<CoreType>,
    pub(super) span: Option<Span>,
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
pub(super) fn scan_refs(e: &CoreExpr, out: &mut Vec<RefRec>, lambdas_as_binds: bool, prog: &CoreProgram) {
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
pub(super) fn free_vars(body: &CoreExpr, outer_binds: &HashSet<LocalId>, lambdas_as_binds: bool, prog: &CoreProgram) -> Vec<RefRec> {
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
pub(super) fn references_local(e: &CoreExpr, local: LocalId, prog: &CoreProgram) -> bool {
    let mut refs = vec![];
    scan_refs(e, &mut refs, true, prog);
    refs.iter().any(|r| r.local == local)
}

/// The highest local id referenced or bound anywhere in `e`.
pub(super) fn max_local_id(e: &CoreExpr, prog: &CoreProgram) -> LocalId {
    let mut refs = vec![];
    scan_refs(e, &mut refs, true, prog);
    let mut m: LocalId = 0;
    for r in refs {
        m = m.max(r.local);
    }
    m
}

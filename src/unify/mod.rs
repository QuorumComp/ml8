//! Union-find unification, integer-kind defaulting and constraint records
//! (M2 — IMPLEMENTATION-PLAN task 3, DESIGN-BRIEF §3.1; review fixes F1/F2).
//!
//! - [`Typer`] owns the variable table (union-find with path compression),
//!   the pending constraint records, the integer-literal range obligations,
//!   and the **closed-node cache**: resolved types are DAGs
//!   ([`crate::types::UType`] children are `Arc`-shared); a node is *closed*
//!   when every variable in its subtree is bound. Closedness is monotone
//!   (variables only go free → bound), so positive cache entries stay valid
//!   for the Typer's lifetime; cached nodes are retained in an arena so their
//!   addresses stay stable (no use-after-free key reuse). This keeps
//!   resolution/defaulting/quantification O(distinct nodes) instead of
//!   O(expanded tree) on deep chain types (F2).
//! - Unification carries an **occurs check** (share-aware), identical-node
//!   fast paths, and per-call pair memoisation, so unifying two large shared
//!   DAGs is linear in distinct nodes.
//! - An integer-kind variable (`VarKind::Int`) may only unify with concrete
//!   integer types or other variables (the tag propagates on var↔var merges).
//! - **Defaulting:** unresolved integer-kind variables default to `i8` at
//!   each let-generalization boundary and at top-level finalisation
//!   ([`Typer::default_ints_in`]).
//! - **Constraints** (equality-safe / ordered, brief §3.1): recorded when a
//!   comparison touches an unresolved variable; [`Typer::check_constraint`]
//!   resolves them: concrete → verified now (violations are M2 errors),
//!   still-polymorphic → `Deferred` (leftover — M3 interface).
//! - Integer-literal range obligations are checked after defaulting
//!   ([`Typer::check_int_obligation`]).
//! - **Rendering is capped** (`RENDER_CAP`): every emitted character consumes
//!   budget, so a diagnostic never builds an unbounded string even when the
//!   type is an exponentially-large DAG (F2).

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use crate::span::Span;
use crate::types::{ConstraintKind, UType, VarKind};

pub use render::RENDER_CAP;

mod preds;
mod render;
mod resolve;

// ---------------------------------------------------------------------------
// Errors
// ---------------------------------------------------------------------------

/// A unification/type error. `occurs_var` is set when the failure is an
/// occurs-check violation — `infer` uses it to recognise the polymorphic
/// recursion shape inside a `let rec` group (brief §3.2).
#[derive(Clone, Debug)]
pub struct TypeError {
    pub span: Span,
    pub msg: String,
    pub occurs_var: Option<u32>,
}

impl TypeError {
    pub fn new(span: Span, msg: impl Into<String>) -> TypeError {
        TypeError { span, msg: msg.into(), occurs_var: None }
    }

    pub fn occurs(span: Span, var: u32, msg: impl Into<String>) -> TypeError {
        TypeError { span, msg: msg.into(), occurs_var: Some(var) }
    }
}

// ---------------------------------------------------------------------------
// Pending records
// ---------------------------------------------------------------------------

/// A constraint obligation recorded on a variable (brief §3.1).
#[derive(Clone, Debug)]
pub struct PendingConstraint {
    pub var: u32,
    pub kind: ConstraintKind,
    pub span: Span,
}

/// An integer-literal range obligation: `value` must fit the integer type
/// the variable `var` finally resolves to (checked after defaulting).
#[derive(Clone, Debug)]
pub struct IntObligation {
    /// The literal's mathematical value (`i128`; the `i128::MAX` sentinel
    /// marks a literal too large to represent — out of range for any type).
    pub value: i128,
    pub var: u32,
    pub span: Span,
}

/// Outcome of resolving a constraint against the current state.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ConstraintState {
    /// The type is concrete and satisfies the constraint.
    Satisfied,
    /// The variable is still polymorphic (or its structure still has free
    /// variables): the constraint is leftover — M3 must check it at
    /// instantiation/monomorphization (the M2→M3 handoff interface).
    Deferred,
}

// ---------------------------------------------------------------------------
// The Typer
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
enum VarState {
    Free,
    /// Merged into another variable (union-find link; path-compressed).
    Linked(u32),
    /// Bound to a type.
    Bound(UType),
}

#[derive(Clone, Debug)]
struct VarSlot {
    state: VarState,
    kind: VarKind,
    /// Display name (annotation tyvar names), for diagnostics; "" = none.
    name: String,
    /// Creation sequence — the level marker for generalization (only
    /// variables born at/after a binding's level are quantified there).
    born: u32,
}

/// The inference state: variable table, constraints, obligations, and the
/// closed-node cache (+ retention arena).
#[derive(Debug, Default)]
pub struct Typer {
    vars: Vec<VarSlot>,
    seq: u32,
    pub constraints: Vec<PendingConstraint>,
    pub int_obligations: Vec<IntObligation>,
    /// Retains every node ever marked closed — keeps `Arc` addresses stable
    /// for the `closed` cache (an address must never be reused by a live
    /// node while a stale entry points at it). Growth is bounded by the
    /// sharing discipline: only *distinct closed* nodes enter.
    arena: Vec<UType>,
    /// Nodes known closed (every variable in the subtree bound). Keyed by
    /// [`UType::node_ptr`]; monotone, so entries never go stale.
    closed: HashSet<usize>,
}

impl Typer {
    pub fn new() -> Typer {
        Typer::default()
    }

    // -- variable table --------------------------------------------------------

    /// Allocate a fresh variable.
    pub fn new_var(&mut self, kind: VarKind) -> u32 {
        let id = self.vars.len() as u32;
        self.vars.push(VarSlot { state: VarState::Free, kind, name: String::new(), born: self.seq });
        self.seq += 1;
        id
    }

    /// Allocate a fresh variable with a display name (diagnostics).
    pub fn new_var_named(&mut self, kind: VarKind, name: &str) -> u32 {
        let id = self.new_var(kind);
        self.vars[id as usize].name = name.to_string();
        id
    }

    /// The current creation sequence — call before inferring a binding's
    /// RHS; only variables born at/after this mark are generalized with it.
    pub fn mark(&self) -> u32 {
        self.seq
    }

    /// Creation sequence of a variable (for level-based generalization).
    pub fn born(&self, id: u32) -> u32 {
        self.vars[id as usize].born
    }

    /// Union-find representative, read-only (no compression — for render and
    /// other `&self` paths).
    pub fn find_ro(&self, id: u32) -> u32 {
        let mut cur = id;
        while let VarState::Linked(next) = self.vars[cur as usize].state {
            cur = next;
        }
        cur
    }

    /// Union-find representative (path-compressing). Chains only ever point
    /// at representatives that were free at link time, so termination is
    /// guaranteed and cycles cannot form (the occurs check keeps bound
    /// structures acyclic).
    pub fn find(&mut self, id: u32) -> u32 {
        let rep = self.find_ro(id);
        let mut cur = id;
        while cur != rep {
            let next = match self.vars[cur as usize].state {
                VarState::Linked(next) => next,
                _ => break,
            };
            self.vars[cur as usize].state = VarState::Linked(rep);
            cur = next;
        }
        rep
    }

    /// The resolved kind of a variable (through links).
    pub fn kind_of(&mut self, id: u32) -> VarKind {
        let r = self.find(id);
        self.vars[r as usize].kind
    }

    fn bind(&mut self, id: u32, ty: UType) {
        let r = self.find(id);
        self.vars[r as usize].state = VarState::Bound(ty);
    }

    // -- unification -----------------------------------------------------------------

    /// Unify two types (with occurs check and integer-kind tag rules).
    /// `hint` adds context to the error message (e.g. "in `+`"). Share-aware:
    /// identical nodes unify in O(1); each distinct node pair is visited once
    /// per call (F2).
    pub fn unify(&mut self, a: &UType, b: &UType, span: Span, hint: &str) -> Result<(), TypeError> {
        let ta = self.resolve(a);
        let tb = self.resolve(b);
        let mut memo: HashSet<(usize, usize)> = HashSet::new();
        self.unify_resolved(&ta, &tb, span, hint, &mut memo)
    }

    fn unify_resolved(
        &mut self,
        a: &UType,
        b: &UType,
        span: Span,
        hint: &str,
        memo: &mut HashSet<(usize, usize)>,
    ) -> Result<(), TypeError> {
        // Identical shared nodes / already-unified pairs: O(1).
        if let (Some(pa), Some(pb)) = (UType::node_ptr(a), UType::node_ptr(b)) {
            if pa == pb || !memo.insert((pa, pb)) {
                return Ok(());
            }
        }
        match (a, b) {
            (UType::Var(x), UType::Var(y)) => {
                let rx = self.find(*x);
                let ry = self.find(*y);
                if rx == ry {
                    return Ok(());
                }
                // Merge: an Int tag on either side wins (the merged type must
                // still satisfy both constraints). Link ry under rx.
                let kx = self.vars[rx as usize].kind;
                let ky = self.vars[ry as usize].kind;
                let kind = if kx == VarKind::Int || ky == VarKind::Int { VarKind::Int } else { VarKind::Ordinary };
                if self.vars[rx as usize].name.is_empty() && !self.vars[ry as usize].name.is_empty() {
                    let n = self.vars[ry as usize].name.clone();
                    self.vars[rx as usize].name = n;
                }
                self.vars[rx as usize].kind = kind;
                self.vars[ry as usize].state = VarState::Linked(rx);
                Ok(())
            }
            (UType::Var(x), other) => self.bind_var(*x, other, span, hint),
            (other, UType::Var(y)) => self.bind_var(*y, other, span, hint),
            (UType::Prim(p), UType::Prim(q)) => {
                if p == q {
                    Ok(())
                } else {
                    Err(self.mismatch(span, a, b, hint))
                }
            }
            (UType::Adt(d1, a1), UType::Adt(d2, a2)) => {
                if !Arc::ptr_eq(d1, d2) || a1.len() != a2.len() {
                    return Err(self.mismatch(span, a, b, hint));
                }
                for (x, y) in a1.iter().zip(a2.iter()) {
                    self.unify_resolved(x, y, span, hint, memo)?;
                }
                Ok(())
            }
            (UType::Tuple(xs), UType::Tuple(ys)) => {
                if xs.len() != ys.len() {
                    return Err(self.mismatch(span, a, b, hint));
                }
                for (x, y) in xs.iter().zip(ys.iter()) {
                    self.unify_resolved(x, y, span, hint, memo)?;
                }
                Ok(())
            }
            (UType::Fun(f1), UType::Fun(f2)) => {
                self.unify_resolved(&f1.arg, &f2.arg, span, hint, memo)?;
                self.unify_resolved(&f1.res, &f2.res, span, hint, memo)?;
                Ok(())
            }
            _ => Err(self.mismatch(span, a, b, hint)),
        }
    }

    /// Bind a free variable to a non-var type (occurs check + int-tag rule).
    fn bind_var(&mut self, id: u32, ty: &UType, span: Span, hint: &str) -> Result<(), TypeError> {
        let r = self.find(id);
        let kind = self.vars[r as usize].kind;
        if kind == VarKind::Int {
            // An integer-kind metavariable may only become a concrete integer
            // type — structures, ADTs and functions are all errors (the
            // var↔var case never reaches here; tags propagate by merging).
            match ty {
                UType::Prim(p) if p.is_integer() => {}
                _ => {
                    let got = self.render(ty);
                    return Err(TypeError::new(
                        span,
                        format!(
                            "an integer type was expected here{}, but `{got}` is not an integer type",
                            hint_suffix(hint)
                        ),
                    ));
                }
            }
        }
        let mut seen = HashSet::new();
        if self.occurs(r, ty, &mut seen) {
            let got = self.render(ty);
            return Err(TypeError::occurs(
                span,
                r,
                format!(
                    "the inferred type would have to be infinitely deep — `{got}` contains itself{}",
                    hint_suffix2(hint)
                ),
            ));
        }
        self.bind(r, ty.clone());
        Ok(())
    }

    /// Occurs check (share-aware): does variable `id` occur inside `ty`?
    fn occurs(&mut self, id: u32, ty: &UType, seen: &mut HashSet<usize>) -> bool {
        match ty {
            UType::Var(x) => {
                let rx = self.find(*x);
                if rx == id {
                    return true;
                }
                let st = self.vars[rx as usize].state.clone();
                match st {
                    VarState::Bound(t) => self.occurs(id, &t, seen),
                    _ => false,
                }
            }
            UType::Prim(_) => false,
            UType::Adt(_, args) | UType::Tuple(args) => {
                if let Some(ptr) = UType::node_ptr(ty) {
                    if !seen.insert(ptr) {
                        return false;
                    }
                }
                args.iter().any(|a| self.occurs(id, a, seen))
            }
            UType::Fun(f) => {
                if let Some(ptr) = UType::node_ptr(ty) {
                    if !seen.insert(ptr) {
                        return false;
                    }
                }
                self.occurs(id, &f.arg, seen) || self.occurs(id, &f.res, seen)
            }
        }
    }

    fn mismatch(&self, span: Span, a: &UType, b: &UType, hint: &str) -> TypeError {
        let ta = self.render(a);
        let tb = self.render(b);
        TypeError::new(
            span,
            format!("type error{}: `{ta}` does not match `{tb}`", hint_suffix(hint)),
        )
    }

    // -- instantiation support --------------------------------------------------------------

    /// Substitute the old→fresh variable map through a type, share-aware
    /// (F2): closed subtrees cannot contain the (free) quantified variables
    /// and are cloned as-is; each distinct node is rebuilt at most once per
    /// call (per-call memo). Used by [`crate::types::instantiate`].
    pub fn subst_memo(
        &mut self,
        ty: &UType,
        sub: &HashMap<u32, u32>,
        memo: &mut HashMap<usize, UType>,
    ) -> UType {
        if let Some(ptr) = UType::node_ptr(ty) {
            if self.closed.contains(&ptr) {
                return ty.clone();
            }
            if let Some(r) = memo.get(&ptr) {
                return r.clone();
            }
        }
        let out = match ty {
            UType::Var(id) => match sub.get(id) {
                Some(&fresh) => UType::Var(fresh),
                None => UType::Var(*id),
            },
            UType::Prim(p) => UType::Prim(*p),
            UType::Adt(def, args) => UType::adt(
                def.clone(),
                args.iter().map(|a| self.subst_memo(a, sub, memo)).collect(),
            ),
            UType::Tuple(items) => {
                UType::tuple(items.iter().map(|a| self.subst_memo(a, sub, memo)).collect())
            }
            UType::Fun(f) => UType::fun(
                self.subst_memo(&f.arg, sub, memo),
                self.subst_memo(&f.res, sub, memo),
            ),
        };
        if let Some(ptr) = UType::node_ptr(ty) {
            memo.insert(ptr, out.clone());
        }
        out
    }
}

fn hint_suffix(hint: &str) -> String {
    if hint.is_empty() {
        String::new()
    } else {
        format!(" {hint}")
    }
}

fn hint_suffix2(hint: &str) -> String {
    if hint.is_empty() {
        String::new()
    } else {
        format!(" — {hint}")
    }
}
// ---------------------------------------------------------------------------
// Unit tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::{build_prelude, Prim as P, UType as U, VarKind as VK};

    fn list_def(t: &mut Typer) -> Arc<crate::types::AdtDef> {
        build_prelude(t).get_type_ctor("list").unwrap().def.clone()
    }

    #[test]
    fn int_kind_vars_merge_and_default_to_i8() {
        let mut t = Typer::new();
        let a = t.new_var(VK::Ordinary);
        let b = t.new_var(VK::Int);
        t.unify(&U::Var(a), &U::Var(b), Span::default(), "").unwrap();
        // The merged variable carries the integer kind.
        assert_eq!(t.kind_of(a), VK::Int);
        // Defaulting binds it to i8.
        t.default_ints_in(&U::Var(a));
        assert!(matches!(t.resolve(&U::Var(a)), U::Prim(P::I8)));
    }

    #[test]
    fn int_kind_rejects_non_integer_shapes() {
        let mut t = Typer::new();
        let lst = list_def(&mut t);
        let b = t.new_var(VK::Int);
        assert!(t.unify(&U::Var(b), &U::Prim(P::Bool), Span::default(), "").is_err());
        let c = t.new_var(VK::Int);
        let lst_i8 = U::adt(lst.clone(), vec![U::Prim(P::I8)]);
        assert!(t.unify(&U::Var(c), &lst_i8, Span::default(), "").is_err());
    }

    #[test]
    fn occurs_check_catches_cycles() {
        let mut t = Typer::new();
        let v = t.new_var(VK::Ordinary);
        let ty = U::fun(U::Var(v), U::Prim(P::I8));
        let e = t.unify(&U::Var(v), &ty, Span::default(), "").unwrap_err();
        assert_eq!(e.occurs_var, Some(v));
    }

    #[test]
    fn range_obligations_check_after_defaulting() {
        let mut t = Typer::new();
        let k = t.new_var(VK::Int);
        // Unresolved → defaults to i8 → 300 is out of range.
        let obl = IntObligation { value: 300, var: k, span: Span::default() };
        assert!(t.check_int_obligation(&obl).is_err());
        // Resolved to u16 first → fine.
        let mut t2 = Typer::new();
        let k2 = t2.new_var(VK::Int);
        t2.unify(&U::Var(k2), &U::Prim(P::U16), Span::default(), "").unwrap();
        let obl2 = IntObligation { value: 300, var: k2, span: Span::default() };
        assert!(t2.check_int_obligation(&obl2).is_ok());
        // Negative sentinel / huge values fail everywhere.
        let mut t3 = Typer::new();
        let k3 = t3.new_var(VK::Int);
        t3.unify(&U::Var(k3), &U::Prim(P::I32), Span::default(), "").unwrap();
        let obl3 = IntObligation { value: i128::MAX, var: k3, span: Span::default() };
        assert!(t3.check_int_obligation(&obl3).is_err());
    }

    #[test]
    fn constraint_violations_and_deferrals() {
        let mut t = Typer::new();
        // Concrete function type: EqSafe violated.
        let f = U::fun(U::Prim(P::I8), U::Prim(P::Unit));
        let v = t.new_var(VK::Ordinary);
        t.unify(&U::Var(v), &f, Span::default(), "").unwrap();
        assert!(t.check_constraint(v, ConstraintKind::EqSafe, Span::default()).is_err());
        // Concrete ordered domain.
        let w = t.new_var(VK::Ordinary);
        t.unify(&U::Var(w), &U::Prim(P::Char), Span::default(), "").unwrap();
        assert_eq!(t.check_constraint(w, ConstraintKind::Ordered, Span::default()).unwrap(), ConstraintState::Satisfied);
        // Still-polymorphic: deferred (the M3 leftover path).
        let u = t.new_var(VK::Ordinary);
        assert_eq!(t.check_constraint(u, ConstraintKind::EqSafe, Span::default()).unwrap(), ConstraintState::Deferred);
        // Free integer-kind variable: defaulted to i8 → satisfied.
        let k = t.new_var(VK::Int);
        assert_eq!(t.check_constraint(k, ConstraintKind::EqSafe, Span::default()).unwrap(), ConstraintState::Satisfied);
        // `file` is not equality-safe.
        let x = t.new_var(VK::Ordinary);
        t.unify(&U::Var(x), &U::Prim(P::File), Span::default(), "").unwrap();
        assert!(t.check_constraint(x, ConstraintKind::EqSafe, Span::default()).is_err());
    }

    #[test]
    fn shared_dag_resolution_is_linear_not_exponential() {
        // F2 regression: a tuple-doubling chain must resolve in time linear
        // in the chain length, not the expanded tree size (2^K leaves).
        let mut t = Typer::new();
        let k = 18;
        // Build t_0 = (i8, i8); t_{i} = (t_{i-1}, t_{i-1}) through binding
        // chains, then resolve the top: sharing keeps this O(k).
        let mut cur = U::tuple(vec![U::Prim(P::I8), U::Prim(P::I8)]);
        for _ in 0..k {
            let v = t.new_var(VK::Ordinary);
            t.unify(&U::Var(v), &cur, Span::default(), "").unwrap();
            cur = U::tuple(vec![U::Var(v), U::Var(v)]);
        }
        let start = std::time::Instant::now();
        let r = t.resolve(&cur);
        let elapsed = start.elapsed();
        assert!(elapsed.as_secs() < 2, "resolve took {elapsed:?} on a depth-{k} DAG");
        // The resolved top is closed and its two halves are the SAME node.
        assert!(t.is_closed(&r));
        match &r {
            U::Tuple(items) => {
                assert_eq!(items.len(), 2);
                let p0 = U::node_ptr(&items[0]).unwrap();
                let p1 = U::node_ptr(&items[1]).unwrap();
                assert_eq!(p0, p1, "shared children must stay shared");
            }
            other => panic!("expected tuple, got {other:?}"),
        }
    }

    #[test]
    fn render_is_capped_on_large_types() {
        let mut t = Typer::new();
        // A deep chain type would render exponentially if uncapped.
        let mut cur = U::tuple(vec![U::Prim(P::I8), U::Prim(P::I8)]);
        for _ in 0..30 {
            let v = t.new_var(VK::Ordinary);
            t.unify(&U::Var(v), &cur, Span::default(), "").unwrap();
            cur = U::tuple(vec![U::Var(v), U::Var(v)]);
        }
        let s = t.render(&cur);
        assert!(s.len() < 2 * (RENDER_CAP as usize) + 8, "rendered {} chars", s.len());
        assert!(s.contains('…'), "large render must be marked truncated: {s}");
    }
}

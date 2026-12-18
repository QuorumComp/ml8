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
use crate::types::{ConstraintKind, Prim, UType, VarKind};

/// Rendering budget (characters) for any diagnostic/summary type string.
pub const RENDER_CAP: i64 = 512;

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

    // -- closedness cache + resolution --------------------------------------------

    /// Retain a closed node: pushes it into the arena (address stability for
    /// the `closed` cache) and records it.
    fn retain_closed(&mut self, ty: &UType) {
        if let Some(ptr) = UType::node_ptr(ty) {
            if !self.closed.contains(&ptr) {
                self.arena.push(ty.clone());
                self.closed.insert(ptr);
            }
        }
    }

    /// Is `ty` closed (every variable in its subtree bound)? Uses the global
    /// cache plus a per-call done map (share-aware: O(distinct nodes)).
    pub fn is_closed(&mut self, ty: &UType) -> bool {
        let mut done: HashMap<usize, bool> = HashMap::new();
        self.is_closed_walk(ty, &mut done)
    }

    fn is_closed_walk(&mut self, ty: &UType, done: &mut HashMap<usize, bool>) -> bool {
        if let Some(ptr) = UType::node_ptr(ty) {
            if self.closed.contains(&ptr) {
                return true;
            }
            if let Some(&r) = done.get(&ptr) {
                return r;
            }
            let r = self.is_closed_inner(ty, done);
            done.insert(ptr, r);
            if r {
                self.retain_closed(ty);
            }
            r
        } else {
            self.is_closed_inner(ty, done)
        }
    }

    fn is_closed_inner(&mut self, ty: &UType, done: &mut HashMap<usize, bool>) -> bool {
        match ty {
            UType::Var(id) => {
                let r = self.find(*id);
                let st = self.vars[r as usize].state.clone();
                match st {
                    VarState::Free => false,
                    VarState::Bound(t) => self.is_closed_walk(&t, done),
                    VarState::Linked(n) => self.is_closed_walk(&UType::Var(n), done),
                }
            }
            UType::Prim(_) => true,
            UType::Adt(_, args) | UType::Tuple(args) => {
                args.iter().all(|a| self.is_closed_walk(a, done))
            }
            UType::Fun(f) => {
                self.is_closed_walk(&f.arg, done) && self.is_closed_walk(&f.res, done)
            }
        }
    }

    /// Deep-resolve a type: follow variable bindings, collapse bound chains,
    /// and PRESERVE SHARING — closed subtrees are returned as-is (O(1)
    /// clones), so resolving a deep chain type costs O(new nodes), not
    /// O(expanded tree) (F2).
    pub fn resolve(&mut self, ty: &UType) -> UType {
        let mut memo: HashMap<usize, (UType, bool)> = HashMap::new();
        self.resolve_walk(ty, &mut memo).0
    }

    /// Resolve a type, also reporting whether the result is closed.
    fn resolve_walk(
        &mut self,
        ty: &UType,
        memo: &mut HashMap<usize, (UType, bool)>,
    ) -> (UType, bool) {
        if let Some(ptr) = UType::node_ptr(ty) {
            if self.closed.contains(&ptr) {
                return (ty.clone(), true);
            }
            if let Some(r) = memo.get(&ptr) {
                return r.clone();
            }
        }
        let (out, closed) = match ty {
            UType::Var(id) => {
                let r = self.find(*id);
                let st = self.vars[r as usize].state.clone();
                match st {
                    VarState::Free => (UType::Var(r), false),
                    VarState::Bound(t) => self.resolve_walk(&t, memo),
                    VarState::Linked(n) => (UType::Var(n), false),
                }
            }
            UType::Prim(p) => (UType::Prim(*p), true),
            UType::Adt(def, args) => {
                let mut ra = Vec::with_capacity(args.len());
                let mut closed = true;
                for a in args.iter() {
                    let (r, c) = self.resolve_walk(a, memo);
                    ra.push(r);
                    closed &= c;
                }
                (UType::adt(def.clone(), ra), closed)
            }
            UType::Tuple(items) => {
                let mut ri = Vec::with_capacity(items.len());
                let mut closed = true;
                for a in items.iter() {
                    let (r, c) = self.resolve_walk(a, memo);
                    ri.push(r);
                    closed &= c;
                }
                (UType::tuple(ri), closed)
            }
            UType::Fun(f) => {
                let (a, ca) = self.resolve_walk(&f.arg, memo);
                let (b, cb) = self.resolve_walk(&f.res, memo);
                (UType::fun(a, b), ca && cb)
            }
        };
        if let Some(ptr) = UType::node_ptr(ty) {
            memo.insert(ptr, (out.clone(), closed));
        }
        if closed {
            self.retain_closed(&out);
        }
        (out, closed)
    }

    /// Retained-node count (the closed cache's retention arena) — bounded by
    /// the sharing discipline; exposed for the scaling tests (F2).
    pub fn arena_len(&self) -> usize {
        self.arena.len()
    }

    // -- rendering (capped, read-only) ------------------------------------------------

    /// Render a type for diagnostics, CAPPED at [`RENDER_CAP`] characters
    /// (every emitted character spends budget; on exhaustion rendering stops
    /// and the caller-visible result is marked `…`). A diagnostic never
    /// builds an unbounded string, however large the type DAG (F2).
    pub fn render(&self, ty: &UType) -> String {
        let mut left: i64 = RENDER_CAP;
        let s = self.render_b(ty, &mut left);
        if left <= 0 {
            format!("{s}…")
        } else {
            s
        }
    }

    fn render_b(&self, ty: &UType, b: &mut i64) -> String {
        if *b <= 0 {
            return String::new();
        }
        // Entry cost: every node visit spends budget even before emitting,
        // so pure structural descent into a deep spine is bounded too
        // (without this, rendering a depth-K chain costs O(K) even when the
        // output cap stops emission early — F2).
        *b -= 1;
        match ty {
            UType::Var(id) => {
                let r = self.find_ro(*id);
                let st = self.vars[r as usize].state.clone();
                match st {
                    VarState::Free => {
                        let s = if self.vars[r as usize].kind == VarKind::Int {
                            "integer".to_string()
                        } else {
                            let n = self.vars[r as usize].name.clone();
                            if n.is_empty() { "'_".to_string() } else { format!("'{n}") }
                        };
                        *b -= s.chars().count() as i64;
                        s
                    }
                    VarState::Bound(t) => {
                        let t = t.clone();
                        self.render_b(&t, b)
                    }
                    VarState::Linked(n) => self.render_b(&UType::Var(n), b),
                }
            }
            UType::Prim(p) => {
                let s = p.name().to_string();
                *b -= s.len() as i64;
                s
            }
            UType::Adt(def, args) => {
                if args.is_empty() {
                    let s = def.name.clone();
                    *b -= s.len() as i64;
                    return s;
                }
                let mut out = String::new();
                out.push_str(&def.name);
                *b -= def.name.len() as i64;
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
                    out.push_str(&self.render_atom_b(a, b));
                }
                out
            }
            UType::Tuple(items) => {
                let mut out = String::new();
                for (i, a) in items.iter().enumerate() {
                    if i > 0 {
                        if *b <= 0 {
                            return out;
                        }
                        out.push_str(" * ");
                        *b -= 3;
                    }
                    out.push_str(&self.render_atom_b(a, b));
                }
                out
            }
            UType::Fun(f) => {
                let mut out = self.render_atom_b(&f.arg, b);
                if *b <= 0 {
                    return out;
                }
                out.push_str(" -> ");
                *b -= 4;
                out.push_str(&self.render_b(&f.res, b));
                out
            }
        }
    }

    /// Render a type operand (parenthesising function/tuple/applied-ADT
    /// shapes so nested signatures stay readable).
    fn render_atom_b(&self, ty: &UType, b: &mut i64) -> String {
        let shaped = self.head_is_shaped(ty);
        let r = self.render_b(ty, b);
        if shaped && *b > 0 {
            *b -= 2; // the parentheses themselves spend budget
            format!("({r})")
        } else {
            r
        }
    }

    /// Does the head of `ty` (after following bindings) need parenthesisation
    /// as an operand? Read-only.
    fn head_is_shaped(&self, ty: &UType) -> bool {
        match ty {
            UType::Var(id) => {
                let r = self.find_ro(*id);
                match &self.vars[r as usize].state {
                    VarState::Bound(t) => {
                        let t = t.clone();
                        self.head_is_shaped(&t)
                    }
                    _ => false,
                }
            }
            UType::Fun(_) | UType::Tuple(_) => true,
            UType::Adt(_, args) => !args.is_empty(),
            UType::Prim(_) => false,
        }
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

    // -- defaulting -------------------------------------------------------------------

    /// Default every unresolved integer-kind variable inside `ty` to `i8`
    /// (brief §3.1 — applied at each let-generalization boundary and at
    /// top-level finalisation). Share-aware: closed subtrees and revisited
    /// nodes are skipped (F2).
    pub fn default_ints_in(&mut self, ty: &UType) {
        let mut seen: HashSet<usize> = HashSet::new();
        self.default_walk(ty, &mut seen);
    }

    fn default_walk(&mut self, ty: &UType, seen: &mut HashSet<usize>) {
        if let Some(ptr) = UType::node_ptr(ty) {
            if self.closed.contains(&ptr) {
                return;
            }
            if !seen.insert(ptr) {
                return;
            }
        }
        match ty {
            UType::Var(id) => {
                let r = self.find(*id);
                let is_int = self.vars[r as usize].kind == VarKind::Int;
                let st = self.vars[r as usize].state.clone();
                match st {
                    VarState::Free if is_int => self.bind(r, UType::Prim(Prim::I8)),
                    VarState::Free => {}
                    VarState::Bound(t) => self.default_walk(&t, seen),
                    VarState::Linked(_) => {}
                }
            }
            UType::Prim(_) => {}
            UType::Adt(_, args) | UType::Tuple(args) => {
                for a in args.iter() {
                    self.default_walk(a, seen);
                }
            }
            UType::Fun(f) => {
                self.default_walk(&f.arg, seen);
                self.default_walk(&f.res, seen);
            }
        }
    }

    /// Default one variable to `i8` if it is a free integer-kind variable.
    pub fn default_var_if_int(&mut self, id: u32) {
        let r = self.find(id);
        if matches!(self.vars[r as usize].state, VarState::Free)
            && self.vars[r as usize].kind == VarKind::Int
        {
            self.bind(r, UType::Prim(Prim::I8));
        }
    }

    // -- constraints ---------------------------------------------------------------------

    /// Record a constraint obligation on `var` (called when a structural
    /// equality / ordering comparison touches the operand type).
    pub fn record_constraint(&mut self, var: u32, kind: ConstraintKind, span: Span) {
        self.constraints.push(PendingConstraint { var, kind, span });
    }

    /// Resolve one constraint against the current state:
    /// - free integer-kind variable → defaulted to `i8` → satisfied;
    /// - concrete type → verified now (a violation is an M2 error);
    /// - still-polymorphic (free ordinary variable, or a structure with free
    ///   variables) → [`ConstraintState::Deferred`] (leftover — M3 interface).
    pub fn check_constraint(
        &mut self,
        var: u32,
        kind: ConstraintKind,
        span: Span,
    ) -> Result<ConstraintState, TypeError> {
        self.default_var_if_int(var);
        let r = self.find(var);
        match &self.vars[r as usize].state {
            VarState::Free => Ok(ConstraintState::Deferred),
            VarState::Bound(t) => {
                let t = t.clone();
                // A concrete violation is detected even when the structure
                // still carries free variables elsewhere (the violating
                // marker — a function or `file` for EqSafe, a non-ordered
                // shape for Ordered — is itself concrete).
                let violated = match kind {
                    ConstraintKind::EqSafe => self.contains_fun_or_file(&t),
                    ConstraintKind::Ordered => !self.is_ordered_type(&t),
                };
                if violated {
                    let got = self.render(&t);
                    let extra = match kind {
                        ConstraintKind::EqSafe => "",
                        ConstraintKind::Ordered => " — only integers, `char` and `string` are ordered",
                    };
                    Err(TypeError::new(
                        span,
                        format!(
                            "this comparison requires an {} type, but `{got}` is not{extra}",
                            kind.name()
                        ),
                    ))
                } else if self.has_free_var(&t) {
                    Ok(ConstraintState::Deferred)
                } else {
                    Ok(ConstraintState::Satisfied)
                }
            }
            // `find` never returns a Linked representative.
            VarState::Linked(_) => unreachable!("find returns a representative"),
        }
    }

    /// Concrete equality-safety check: a function value or `file` anywhere
    /// inside the compared type is a static error — even when other parts
    /// of the type are still free variables (share-aware walk).
    pub fn check_eq_safe_concrete(&self, ty: &UType, span: Span) -> Result<(), TypeError> {
        if self.contains_fun_or_file(ty) {
            let got = self.render(ty);
            return Err(TypeError::new(
                span,
                format!(
                    "this comparison requires an equality-safe type, but `{got}` contains a function value or the opaque `file` handle"
                ),
            ));
        }
        Ok(())
    }

    /// Concrete ordered-domain check: only integers, `char` and `string` are
    /// ordered. The caller must have established the type carries no free
    /// variables (a free variable makes the verdict undecidable here — that
    /// case goes through [`Typer::check_constraint`] as leftover).
    pub fn check_ordered_concrete(&self, ty: &UType, span: Span) -> Result<(), TypeError> {
        if !self.is_ordered_type(ty) {
            let got = self.render(ty);
            return Err(TypeError::new(
                span,
                format!(
                    "this comparison requires an ordered type (integer, `char` or `string`), but `{got}` is not"
                ),
            ));
        }
        Ok(())
    }

    /// Does any free variable occur in `ty`? (share-aware; `ty` need not be
    /// pre-resolved — bindings are followed.)
    pub fn has_free_var(&self, ty: &UType) -> bool {
        let mut seen = HashSet::new();
        self.has_free_var_walk(ty, &mut seen)
    }

    fn has_free_var_walk(&self, ty: &UType, seen: &mut HashSet<usize>) -> bool {
        if let Some(ptr) = UType::node_ptr(ty) {
            if !seen.insert(ptr) {
                return false;
            }
        }
        match ty {
            UType::Var(id) => {
                let r = self.find_ro(*id);
                match &self.vars[r as usize].state {
                    VarState::Free => true,
                    VarState::Bound(t) => {
                        let t = t.clone();
                        self.has_free_var_walk(&t, seen)
                    }
                    VarState::Linked(n) => {
                        let n = *n;
                        self.has_free_var_walk(&UType::Var(n), seen)
                    }
                }
            }
            UType::Prim(_) => false,
            UType::Adt(_, args) | UType::Tuple(args) => {
                args.iter().any(|a| self.has_free_var_walk(a, seen))
            }
            UType::Fun(f) => self.has_free_var_walk(&f.arg, seen) || self.has_free_var_walk(&f.res, seen),
        }
    }

    /// Structural equality-safety violation: a function value or `file`
    /// anywhere inside (brief §3.1). Share-aware: revisit = already checked
    /// with no violation found (violations short-circuit the whole walk).
    pub fn contains_fun_or_file(&self, ty: &UType) -> bool {
        let mut seen = HashSet::new();
        self.contains_fun_or_file_walk(ty, &mut seen)
    }

    fn contains_fun_or_file_walk(&self, ty: &UType, seen: &mut HashSet<usize>) -> bool {
        if let Some(ptr) = UType::node_ptr(ty) {
            if !seen.insert(ptr) {
                return false;
            }
        }
        match ty {
            UType::Var(id) => {
                let r = self.find_ro(*id);
                match &self.vars[r as usize].state {
                    VarState::Bound(t) => {
                        let t = t.clone();
                        self.contains_fun_or_file_walk(&t, seen)
                    }
                    _ => false,
                }
            }
            UType::Prim(Prim::File) => true,
            UType::Prim(_) => false,
            // A function value anywhere inside is the violation itself.
            UType::Fun(_) => true,
            UType::Adt(_, args) | UType::Tuple(args) => {
                args.iter().any(|a| self.contains_fun_or_file_walk(a, seen))
            }
        }
    }

    /// Ordered-domain check: only integer types, `char` and `string` are
    /// ordered (brief §3.1). Share-aware; free variables read as "not
    /// ordered" — callers deciding leftover-ness use [`Typer::has_free_var`]
    /// separately.
    pub fn is_ordered_type(&self, ty: &UType) -> bool {
        let mut seen = HashSet::new();
        self.is_ordered_walk(ty, &mut seen)
    }

    fn is_ordered_walk(&self, ty: &UType, seen: &mut HashSet<usize>) -> bool {
        if let Some(ptr) = UType::node_ptr(ty) {
            if !seen.insert(ptr) {
                // Revisit: the first visit completed without a violation
                // (violations short-circuit), so treat as ordered-ok here.
                return true;
            }
        }
        match ty {
            UType::Var(id) => {
                let r = self.find_ro(*id);
                match &self.vars[r as usize].state {
                    VarState::Bound(t) => {
                        let t = t.clone();
                        self.is_ordered_walk(&t, seen)
                    }
                    _ => false,
                }
            }
            UType::Prim(p) => p.is_integer() || *p == Prim::Char || *p == Prim::String,
            UType::Fun(_) | UType::Adt(..) | UType::Tuple(_) => false,
        }
    }

    // -- integer-literal range obligations ------------------------------------------------

    /// Range-check one integer-literal obligation after defaulting: the
    /// variable's resolved type must be a concrete integer whose range
    /// contains the literal value (signed/unsigned ranges; negatives, min,
    /// max and the huge-literal sentinel included).
    pub fn check_int_obligation(&mut self, obl: &IntObligation) -> Result<(), TypeError> {
        self.default_var_if_int(obl.var);
        let r = self.find(obl.var);
        let ty = match &self.vars[r as usize].state {
            VarState::Bound(t) => {
                let t = t.clone();
                self.resolve(&t)
            }
            VarState::Free => {
                // A free integer-kind variable was just defaulted above, so
                // this arm is an ordinary variable carrying a literal — it
                // cannot arise for well-formed obligations; treat as i8.
                UType::Prim(Prim::I8)
            }
            VarState::Linked(n) => {
                let n = *n;
                UType::Var(n)
            }
        };
        match &ty {
            UType::Prim(p) => {
                let (lo, hi) = p.int_range().unwrap_or((0, 0));
                if obl.value < lo || obl.value > hi {
                    let shown = if obl.value == i128::MAX {
                        "too large to represent".to_string()
                    } else {
                        obl.value.to_string()
                    };
                    return Err(TypeError::new(
                        obl.span,
                        format!(
                            "integer literal {shown} is out of range for `{}` ({}..{})",
                            p.name(),
                            lo,
                            hi
                        ),
                    ));
                }
                Ok(())
            }
            other => {
                let got = self.render(other);
                let shown = if obl.value == i128::MAX {
                    "too large to represent".to_string()
                } else {
                    obl.value.to_string()
                };
                Err(TypeError::new(
                    obl.span,
                    format!("integer literal {shown} was typed `{got}`, not an integer type"),
                ))
            }
        }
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


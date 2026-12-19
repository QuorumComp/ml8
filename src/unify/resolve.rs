use std::collections::{HashMap, HashSet};

use crate::types::{Prim, UType, VarKind};

use super::{Typer, VarState};

impl Typer {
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
}

use std::collections::HashSet;

use crate::types::{Scheme, UType};

use super::typed::*;
use super::Infer;

impl Infer {
    // -- generalization ------------------------------------------------------------------

    /// Generalize a binding type at its boundary: default integer kinds to
    /// `i8`, quantify the variables born inside the binding (level-based —
    /// outer-scope variables stay monomorphic), and move the constraints on
    /// quantified variables onto the scheme (the M2→M3 constraint interface).
    pub(super) fn generalize(&mut self, ty: &UType, level: u32) -> Scheme {
        self.typer.default_ints_in(ty);
        let rty = self.typer.resolve(ty);
        let mut quant = vec![];
        // A closed type has no free variables — nothing to quantify (F2:
        // O(1) via the closed cache on deep chain types).
        if !self.typer.is_closed(&rty) {
            let mut seen = HashSet::new();
            self.collect_quantified(&rty, level, &mut quant, &mut seen);
        }
        let quant_repr: Vec<u32> = quant.iter().map(|v| self.typer.find(*v)).collect();
        // Move the constraints on quantified variables onto the scheme.
        // (Copy the var ids out first: the closure must not borrow
        // `self.typer` while `constraints` is borrowed.)
        let cvars: Vec<u32> = self.typer.constraints.iter().map(|c| c.var).collect();
        let reps: Vec<u32> = cvars.iter().map(|v| self.typer.find(*v)).collect();
        let mut scheme_constraints = vec![];
        let mut kept = vec![];
        for (c, rv) in self.typer.constraints.drain(..).zip(reps) {
            if quant_repr.contains(&rv) {
                scheme_constraints.push((rv, c.kind));
            } else {
                kept.push(c);
            }
        }
        self.typer.constraints = kept;
        Scheme { ty: rty, quantified: quant_repr, constraints: scheme_constraints }
    }

    /// Collect the free variable representatives born at/after `level`
    /// (share-aware: each distinct node visited once — F2).
    fn collect_quantified(&mut self, ty: &UType, level: u32, out: &mut Vec<u32>, seen: &mut HashSet<usize>) {
        if let Some(ptr) = UType::node_ptr(ty) {
            if !seen.insert(ptr) {
                return;
            }
        }
        match ty {
            UType::Var(id) => {
                let r = self.typer.find(*id);
                if self.typer.born(r) >= level && !out.contains(&r) {
                    out.push(r);
                }
            }
            UType::Prim(_) => {}
            UType::Adt(_, args) | UType::Tuple(args) => {
                for a in args.iter() {
                    self.collect_quantified(a, level, out, seen);
                }
            }
            UType::Fun(f) => {
                self.collect_quantified(&f.arg, level, out, seen);
                self.collect_quantified(&f.res, level, out, seen);
            }
        }
    }

    // -- small helpers ---------------------------------------------------------------------

    /// Deeply resolve every type in the typed AST (the M2→M3 handoff
    /// finalisation): bound chains — integer-kind defaults, concrete
    /// unifications — collapse to concrete primitives; only free variables
    /// (scheme-quantified ids) remain as [`UType::Var`]. Recursion is safe:
    /// accepted programs have AST nesting depth ≤ 256 (brief §3.7).
    pub(super) fn resolve_typed(&mut self, decls: &mut [TypedDecl]) {
        for d in decls.iter_mut() {
            match d {
                TypedDecl::Let { b, .. } => self.resolve_binding(b),
                TypedDecl::LetRec { members, .. } => {
                    for b in members.iter_mut() {
                        self.resolve_binding(b);
                    }
                }
                TypedDecl::Type { .. } => {}
                TypedDecl::Extern { ty, .. } => {
                    let t = ty.clone();
                    *ty = self.typer.resolve(&t);
                }
            }
        }
    }

    fn resolve_binding(&mut self, b: &mut TypedBinding) {
        self.resolve_expr(&mut b.rhs);
        for p in b.params.iter_mut() {
            self.resolve_pat(p);
        }
        if let Some(a) = b.annotation.clone() {
            b.annotation = Some(self.typer.resolve(&a));
        }
        // The scheme body was resolved at generalisation time; its quantified
        // variable ids are the M3 instantiation interface — leave them.
    }

    fn resolve_pat(&mut self, tp: &mut TypedPat) {
        tp.ty = self.typer.resolve(&tp.ty);
        match &mut tp.node {
            TPat::Ctor { args, .. } => {
                for a in args.iter_mut() {
                    self.resolve_pat(a);
                }
            }
            TPat::Tuple { items, .. } | TPat::List { items, .. } => {
                for a in items.iter_mut() {
                    self.resolve_pat(a);
                }
            }
            TPat::Cons { head, tail, .. } => {
                self.resolve_pat(head);
                self.resolve_pat(tail);
            }
            TPat::As { pat, .. } => self.resolve_pat(pat),
            TPat::Annotated { pat, ann, .. } => {
                self.resolve_pat(pat);
                let a = ann.clone();
                *ann = self.typer.resolve(&a);
            }
            _ => {}
        }
    }

    fn resolve_expr(&mut self, te: &mut TypedE) {
        te.ty = self.typer.resolve(&te.ty);
        match &mut te.node {
            TypedExpr::Tuple { items, .. } | TypedExpr::List { items, .. } => {
                for i in items.iter_mut() {
                    self.resolve_expr(i);
                }
            }
            TypedExpr::App { head, args, .. } => {
                self.resolve_expr(head);
                for a in args.iter_mut() {
                    self.resolve_expr(a);
                }
            }
            TypedExpr::Cons { head, tail, .. } => {
                self.resolve_expr(head);
                self.resolve_expr(tail);
            }
            TypedExpr::Unary { operand, .. } => self.resolve_expr(operand),
            TypedExpr::Binary { lhs, rhs, .. } => {
                self.resolve_expr(lhs);
                self.resolve_expr(rhs);
            }
            TypedExpr::Assign { value, .. } => self.resolve_expr(value),
            TypedExpr::Sequence { lhs, rhs, .. } => {
                self.resolve_expr(lhs);
                self.resolve_expr(rhs);
            }
            TypedExpr::If(ti) => {
                self.resolve_expr(&mut ti.cond);
                self.resolve_expr(&mut ti.then_branch);
                self.resolve_expr(&mut ti.else_branch);
                for (c, b) in ti.elifs.iter_mut() {
                    self.resolve_expr(c);
                    self.resolve_expr(b);
                }
            }
            TypedExpr::Match { scrutinee, arms, .. } => {
                self.resolve_expr(scrutinee);
                for arm in arms.iter_mut() {
                    self.resolve_pat(&mut arm.pat);
                    self.resolve_expr(&mut arm.body);
                }
            }
            TypedExpr::Fun { params, body, .. } => {
                for p in params.iter_mut() {
                    self.resolve_pat(p);
                }
                self.resolve_expr(body);
            }
            TypedExpr::LetIn { binding, body, .. } => {
                self.resolve_binding(binding);
                self.resolve_expr(body);
            }
            TypedExpr::Block { bindings, body, .. } => {
                for b in bindings.iter_mut() {
                    self.resolve_binding(b);
                }
                self.resolve_expr(body);
            }
            TypedExpr::Annotated { expr, ann, .. } => {
                self.resolve_expr(expr);
                let a = ann.clone();
                *ann = self.typer.resolve(&a);
            }
            _ => {}
        }
    }

    pub(super) fn first_free_var(&mut self, ty: &UType) -> Option<u32> {
        let mut out = vec![];
        self.free_vars_of(ty, &mut out);
        out.into_iter().next()
    }

    /// Collect the free variable representatives of a type (share-aware —
    /// F2: bindings are followed, each distinct node visited once).
    pub(super) fn free_vars_of(&mut self, ty: &UType, out: &mut Vec<u32>) {
        let mut seen = HashSet::new();
        self.free_vars_walk(ty, out, &mut seen);
    }

    fn free_vars_walk(&mut self, ty: &UType, out: &mut Vec<u32>, seen: &mut HashSet<usize>) {
        if let Some(ptr) = UType::node_ptr(ty) {
            if !seen.insert(ptr) {
                return;
            }
        }
        match ty {
            UType::Var(id) => {
                let r = self.typer.find(*id);
                if !out.contains(&r) {
                    out.push(r);
                }
            }
            UType::Prim(_) => {}
            UType::Adt(_, args) | UType::Tuple(args) => {
                for a in args.iter() {
                    self.free_vars_walk(a, out, seen);
                }
            }
            UType::Fun(f) => {
                self.free_vars_walk(&f.arg, out, seen);
                self.free_vars_walk(&f.res, out, seen);
            }
        }
    }
}

pub(super) fn fold_fun(params: &[UType], res: UType) -> UType {
    let mut t = res;
    for p in params.iter().rev() {
        t = UType::fun(p.clone(), t);
    }
    t
}

pub(super) fn hint_ctx(ctx: &str, s: &str) -> String {
    if ctx.is_empty() {
        s.to_string()
    } else {
        format!("{s} ({ctx})")
    }
}

use std::collections::HashMap;
use std::sync::Arc;

use crate::core::{CoreError, CoreType, IntTy, describe_type};
use crate::span::Span;
use crate::types::{ConstraintKind, UType};

use super::MonoCtx;
use super::mangle::prim_core;

impl<'p> MonoCtx<'p> {
    // -- scheme matching + conversion -------------------------------------------

    /// One-way structural match of a use-site type against a scheme body:
    /// quantified variables bind to the corresponding subtrees of `target`.
    /// (`&self`: matching is pure — conversion happens afterwards.)
    pub(super) fn match_scheme(
        &self,
        body: &UType,
        target: &UType,
        binds: &mut HashMap<u32, UType>,
        span: Span,
        name: &str,
    ) -> Result<(), CoreError> {
        match (body, target) {
            (UType::Var(q), t) => {
                binds.insert(*q, t.clone());
                Ok(())
            }
            (UType::Prim(p), UType::Prim(q)) if p == q => Ok(()),
            (UType::Adt(d1, a1), UType::Adt(d2, a2)) if Arc::ptr_eq(d1, d2) && a1.len() == a2.len() => {
                for (x, y) in a1.iter().zip(a2.iter()) {
                    self.match_scheme(x, y, binds, span, name)?;
                }
                Ok(())
            }
            (UType::Tuple(x), UType::Tuple(y)) if x.len() == y.len() => {
                for (a, b) in x.iter().zip(y.iter()) {
                    self.match_scheme(a, b, binds, span, name)?;
                }
                Ok(())
            }
            (UType::Fun(f1), UType::Fun(f2)) => {
                self.match_scheme(&f1.arg, &f2.arg, binds, span, name)?;
                self.match_scheme(&f1.res, &f2.res, binds, span, name)?;
                Ok(())
            }
            _ => Err(CoreError::new(
                span,
                format!("internal: use site of `{name}` does not match its declared scheme"),
            )),
        }
    }

    /// Convert a UType under the current substitution (fresh memo per top
    /// call; shared DAG nodes convert once per call — never exponentially).
    pub(super) fn conv_top(&mut self, ty: &UType, span: Span) -> Result<CoreType, CoreError> {
        let mut memo = HashMap::new();
        self.conv_walk(ty, &mut memo, span)
    }

    pub(super) fn conv_walk(
        &mut self,
        ty: &UType,
        memo: &mut HashMap<usize, CoreType>,
        span: Span,
    ) -> Result<CoreType, CoreError> {
        if let Some(ptr) = UType::node_ptr(ty) {
            if let Some(c) = memo.get(&ptr) {
                return Ok(c.clone());
            }
        }
        let out = match ty {
            UType::Var(id) => self.conv_var(*id)?,
            UType::Prim(p) => self.interner.intern(prim_core(*p)),
            UType::Adt(def, args) => {
                let mut cas = Vec::with_capacity(args.len());
                for a in args.iter() {
                    cas.push(self.conv_walk(a, memo, span)?);
                }
                let ct = self.interner.intern(CoreType::adt(def.clone(), cas));
                self.ensure_adt_instance(&ct, span)?;
                ct
            }
            UType::Tuple(items) => {
                let mut cis = Vec::with_capacity(items.len());
                for a in items.iter() {
                    cis.push(self.conv_walk(a, memo, span)?);
                }
                self.interner.intern(CoreType::tuple(cis))
            }
            UType::Fun(f) => {
                let a = self.conv_walk(&f.arg, memo, span)?;
                let r = self.conv_walk(&f.res, memo, span)?;
                self.interner.intern(CoreType::fun(a, r))
            }
        };
        if let Some(ptr) = UType::node_ptr(ty) {
            memo.insert(ptr, out.clone());
        }
        Ok(out)
    }

    /// A variable under the current substitution: instance sigma → escaped
    /// default (memoised, constraint-verified — module docs).
    fn conv_var(&mut self, id: u32) -> Result<CoreType, CoreError> {
        if let Some(t) = self.sigma.get(&id) {
            return Ok(t.clone());
        }
        if let Some(t) = self.escaped.get(&id) {
            return Ok(t.clone());
        }
        let t = self.default_for_var(id)?;
        self.escaped.insert(id, t.clone());
        Ok(t)
    }

    /// The deterministic default for an escaping (never-constrained) variable:
    /// `i8` when an Ordered constraint is recorded on it, `unit` otherwise —
    /// both satisfy every recorded constraint, which is verified here.
    fn default_for_var(&mut self, var: u32) -> Result<CoreType, CoreError> {
        let entries = self.residuals_for(var);
        let has_ordered = entries.iter().any(|(k, _)| *k == ConstraintKind::Ordered);
        let ty = if has_ordered {
            CoreType::Int(IntTy::I8)
        } else {
            CoreType::Unit
        };
        for (kind, rsp) in &entries {
            self.check_kind(*kind, &ty, *rsp, "<unconstrained variable>")?;
        }
        Ok(ty)
    }
}

/// Peel `n` arrows off a concrete function type.
pub(super) fn peel_fun(ty: &CoreType, n: usize, span: Span, what: &str) -> Result<CoreType, CoreError> {
    let mut cur = ty.clone();
    for i in 0..n {
        match cur {
            CoreType::Fun(f) => cur = f.res.clone(),
            other => {
                return Err(CoreError::new(
                    span,
                    format!("internal: `{what}` is not a function at argument {i}: {}", describe_type(&other)),
                ))
            }
        }
    }
    Ok(cur)
}

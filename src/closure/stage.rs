use std::collections::HashSet;

use crate::core::{
    CoreError, CoreExpr, CoreFn, CoreFnAbi, CoreFnKind, CoreParam, CoreProject, CoreType, FnId,
    LocalId, TailMark, esc, peel_arrow,
};

use crate::span::Span;

use super::Ctx;
use super::scan::free_vars;
use super::{Binding, PrefixInfo, StageInfo, Target, fold_fun};

impl Ctx {
    // -- target facts -------------------------------------------------------------

    /// `(prefix_len m, original_arity n)` of a target.
    pub(super) fn target_arity(&self, t: Target, span: Span) -> Result<(usize, usize), CoreError> {
        match t {
            Target::Func(fid) => {
                let f = &self.prog.functions[fid as usize];
                let m = self.prefix.get(&fid).map(|p| p.len()).unwrap_or(0);
                if m > f.params.len() {
                    return Err(CoreError::new(span, "internal: prefix longer than the parameter list"));
                }
                Ok((m, f.params.len() - m))
            }
            Target::Builtin(bid) => {
                let b = &self.prog.builtins[bid as usize];
                let (args, _) = peel_arrow(&b.ty, b.span, &format!("builtin `{}`", b.label))?;
                Ok((0, args.len()))
            }
            Target::Extern(eid) => {
                let x = &self.prog.externs[eid as usize];
                let (args, _) = peel_arrow(&x.ty, x.span, &format!("extern `{}`", x.name))?;
                Ok((0, args.len()))
            }
        }
    }

    /// The prefix free-var cell expressions for a target, resolved against
    /// the CURRENT scope: a plain local reads its cell; an aliased function
    /// reference (no cell — the binding aliased away) materialises the
    /// record. Empty for top-level/builtin/extern targets.
    pub(super) fn prefix_cells(&mut self, t: Target, span: Span) -> Result<Vec<CoreExpr>, CoreError> {
        let fid = match t {
            Target::Func(fid) => fid,
            _ => return Ok(vec![]),
        };
        let pfx = match self.prefix.get(&fid) {
            Some(p) => p.clone(),
            None => return Ok(vec![]),
        };
        let mut out = Vec::with_capacity(pfx.locals.len());
        for (l, ty) in pfx.locals.iter().zip(pfx.tys.iter()) {
            match self.lookup(*l) {
                Some(Binding::Ref(rt)) => out.push(self.materialise(rt, ty, span)?),
                _ => out.push(CoreExpr::Var {
                    local: *l,
                    name: format!("_cap{l}"),
                    ty: ty.clone(),
                    span,
                }),
            }
        }
        Ok(out)
    }

    /// Argument types + result of a target (for wrapper generation).
    pub(super) fn target_signature(&self, t: Target, span: Span) -> Result<(Vec<CoreType>, CoreType), CoreError> {
        match t {
            Target::Func(fid) => {
                let f = &self.prog.functions[fid as usize];
                let tys: Vec<CoreType> = f.params.iter().map(|p| p.ty.clone()).collect();
                Ok((tys, f.ret.clone()))
            }
            Target::Builtin(bid) => {
                let b = &self.prog.builtins[bid as usize];
                peel_arrow(&b.ty, span, &format!("builtin `{}`", b.label))
            }
            Target::Extern(eid) => {
                let x = &self.prog.externs[eid as usize];
                peel_arrow(&x.ty, span, &format!("extern `{}`", x.name))
            }
        }
    }

    // -- wrapper generation ---------------------------------------------------------

    /// Lookup-or-create the stage wrapper `stage(target, p)`.
    pub(super) fn stage_for(&mut self, target: Target, p: usize, span: Span) -> Result<FnId, CoreError> {
        let key = (target.tag(), target.id(), p);
        if let Some(&fid) = self.stage_cache.get(&key) {
            return Ok(fid);
        }
        let (m, n) = self.target_arity(target, span)?;
        if p >= n {
            return Err(CoreError::new(
                span,
                format!("internal: stage {p} of a {n}-ary target is saturated — no wrapper needed"),
            ));
        }
        // Generate the next stage FIRST (this stage's body references its id);
        // the stage index strictly increases, so this terminates.
        let next_code = if p + 1 < n { Some(self.stage_for(target, p + 1, span)?) } else { None };
        let (all_tys, ret) = self.target_signature(target, span)?;
        if m + p >= all_tys.len() {
            return Err(CoreError::new(span, "internal: stage capture layout out of range"));
        }
        // Capture types of this stage's record: [prefix(m), applied(p)].
        let mut cap_tys: Vec<CoreType> = Vec::with_capacity(m + p);
        if let Target::Func(fid) = target {
            if let Some(pfx) = self.prefix.get(&fid) {
                cap_tys.extend(pfx.tys.iter().cloned());
            }
        }
        cap_tys.extend(all_tys[m..m + p].iter().cloned());
        debug_assert_eq!(cap_tys.len(), m + p);

        let base = self.fresh_locals(2);
        let env_local = base;
        let x_local = base + 1;

        // The record type this wrapper is entered through: the target applied
        // to `p` original args → the remaining arrow chain.
        let rec_ty = fold_fun(all_tys[m + p..].to_vec(), ret.clone());
        let x_ty = all_tys[m + p].clone();

        // reads: the env record's captures, in layout order.
        let mut reads: Vec<CoreExpr> = (0..m + p)
            .map(|i| CoreExpr::Project {
                target: env_local,
                kind: CoreProject::ClosureField { index: i },
                ty: cap_tys[i].clone(),
                span,
            })
            .collect();
        let x_expr = CoreExpr::Var { local: x_local, name: "x".to_string(), ty: x_ty.clone(), span };
        reads.push(x_expr);

        let body = if let Some(next) = next_code {
            let ty = fold_fun(all_tys[m + p + 1..].to_vec(), ret.clone());
            CoreExpr::ClosureConstruct { code: next, captures: reads, ty, span }
        } else {
            CoreExpr::App {
                callee: target.callee(),
                args: reads,
                tail: TailMark::DirectTail,
                ty: ret.clone(),
                span,
            }
        };
        // The wrapper's declared result type is its OWN body's type: a
        // mid-stage wrapper returns the next stage's record; the final-stage
        // wrapper returns the target's result.
        let body_ty = body.ty().clone();

        let (name, label) = match target {
            Target::Func(fid) => {
                let fname = self.prog.functions[fid as usize].name.clone();
                (format!("{fname}@stage{p}"), format!("ml8_wrap_{fid}_{p}"))
            }
            Target::Builtin(bid) => {
                let b = &self.prog.builtins[bid as usize];
                let nm = if b.primitive {
                    // M5 internal primitive: the label IS the name.
                    b.label.clone()
                } else {
                    match (b.ns.as_ref(), b.member.as_deref(), b.conv) {
                        (Some(ns), Some(mem), _) => format!("{ns}.{mem}"),
                        (None, None, Some((a, c))) => format!("{} to {}", a.name(), c.name()),
                        _ => "?".to_string(),
                    }
                };
                (format!("{nm}@stage{p}"), format!("ml8_wrap_b{bid}_{p}"))
            }
            Target::Extern(eid) => {
                let x = self.prog.externs[eid as usize].name.clone();
                (format!("{x}@stage{p}"), format!("ml8_wrap_x{eid}_{p}"))
            }
        };
        let seq = self.next_wrap_seq;
        self.next_wrap_seq += 1;
        let fid = self.prog.functions.len() as FnId;
        self.prog.functions.push(CoreFn {
            id: fid,
            label,
            name,
            kind: CoreFnKind::Wrapper { seq },
            params: vec![
                CoreParam { name: "_env".to_string(), local: env_local, ty: rec_ty, span },
                CoreParam { name: "x".to_string(), local: x_local, ty: x_ty, span },
            ],
            ret: body_ty,
            body: Some(Box::new(body)),
            type_args: vec![],
            decl_idx: self.cur_decl_idx,
            span,
            abi: CoreFnAbi::direct_placeholder(2),
        });
        self.stage_info.insert(fid, StageInfo { target, m, p });
        self.stage_cache.insert(key, fid);
        Ok(fid)
    }

    /// Materialise a function-value record for `target` at stage 0 (the
    /// escaping / passed-as-value shape).
    pub(super) fn materialise(&mut self, target: Target, ty: &CoreType, span: Span) -> Result<CoreExpr, CoreError> {
        let code = self.stage_for(target, 0, span)?;
        let captures = self.prefix_cells(target, span)?;
        Ok(CoreExpr::ClosureConstruct { code, captures, ty: ty.clone(), span })
    }

    // -- lambda lifting ---------------------------------------------------------------

    /// Lift one lambda (already transformed) into a direct function instance.
    /// Takes the lambda's parameter list / result type as small owned values
    /// (never the lambda node itself — cloning a body with a deep chain would
    /// recurse). Returns the lifted instance's FnId and its original parameter
    /// count; the stage-0 record is materialised lazily by the caller (a
    /// saturated lambda alias that is dropped must not generate dead wrappers).
    pub(super) fn lift_lambda(
        &mut self,
        params: &[CoreParam],
        ret: &CoreType,
        body_tx: CoreExpr,
        span: Span,
    ) -> Result<(FnId, usize), CoreError> {
        // Free vars of the TRANSFORMED body (nested lambdas are already
        // lifted; their capture refs are Var reads and count as free).
        let own_binds: HashSet<LocalId> = params.iter().map(|p| p.local).collect();
        let fvs = free_vars(&body_tx, &own_binds, false, &self.prog);
        let seq = self.next_lift_seq;
        self.next_lift_seq += 1;
        let mut new_params: Vec<CoreParam> = Vec::with_capacity(fvs.len() + params.len());
        let mut fv_tys: Vec<CoreType> = Vec::with_capacity(fvs.len());
        for r in &fvs {
            let ty = r.ty.clone().ok_or_else(|| {
                CoreError::new(
                    r.span.unwrap_or(span),
                    format!(
                        "internal: free variable {} of lambda `{}` is referenced only through field projections — \
                         its type is not recoverable in Core; reference it through a variable read somewhere in scope",
                        r.local, self.cur_name
                    ),
                )
            })?;
            new_params.push(CoreParam {
                name: r.name.clone().unwrap_or_else(|| format!("_fv{}", r.local)),
                local: r.local,
                ty: ty.clone(),
                span: r.span.unwrap_or(span),
            });
            fv_tys.push(ty);
        }
        new_params.extend(params.iter().cloned());
        let label = format!("ml8_lam_{seq}_{}", esc(&self.cur_name));
        let fid = self.prog.functions.len() as FnId;
        self.prog.functions.push(CoreFn {
            id: fid,
            label,
            name: self.cur_name.clone(),
            kind: CoreFnKind::Lifted { seq },
            params: new_params,
            ret: ret.clone(),
            body: Some(Box::new(body_tx)),
            type_args: vec![],
            decl_idx: self.cur_decl_idx,
            span,
            abi: CoreFnAbi::direct_placeholder(0),
        });
        self.prefix.insert(fid, PrefixInfo { locals: fvs.iter().map(|r| r.local).collect(), tys: fv_tys });
        Ok((fid, params.len()))
    }
}

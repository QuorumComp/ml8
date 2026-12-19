use std::collections::HashMap;
use std::sync::Arc;

use crate::ast::{BinOp as ABinOp, UnaryOp};
use crate::core::{
    CoreArm, CoreBinOp, CoreCallee, CoreError, CoreExpr, CoreLogicOp, CoreOrdered, CoreOrdOp,
    CoreProject, CoreScalar, CoreType, GlobalId, TailMark, TypeId, describe_type, is_eq_safe,
};
use crate::infer::{Callee, RefTarget, TypedArm, TypedBinding, TypedE, TypedExpr, TypedIf, TypedPat, TPat};
use crate::span::Span;
use crate::types::{CtorInfo, RefKind, UType};

use super::MonoCtx;
use super::env::{InstRef, LowerEnv, PendingLet, SlotInfo, wrap_lets};
use super::function_form;
use super::mangle::parse_conversion;

// ---------------------------------------------------------------------------
// Span / name helpers
// ---------------------------------------------------------------------------

pub(super) fn expr_span(e: &TypedE) -> Span {
    match &e.node {
        TypedExpr::Unit(s)
        | TypedExpr::Int { span: s, .. }
        | TypedExpr::Str { span: s, .. }
        | TypedExpr::Char { span: s, .. }
        | TypedExpr::Bool { span: s, .. }
        | TypedExpr::Var { span: s, .. }
        | TypedExpr::Qualified { span: s, .. }
        | TypedExpr::Tuple { span: s, .. }
        | TypedExpr::List { span: s, .. }
        | TypedExpr::App { span: s, .. }
        | TypedExpr::Cons { span: s, .. }
        | TypedExpr::Unary { span: s, .. }
        | TypedExpr::Binary { span: s, .. }
        | TypedExpr::Assign { span: s, .. }
        | TypedExpr::Sequence { span: s, .. }
        | TypedExpr::Match { span: s, .. }
        | TypedExpr::Fun { span: s, .. }
        | TypedExpr::LetIn { span: s, .. }
        | TypedExpr::Block { span: s, .. }
        | TypedExpr::Annotated { span: s, .. } => *s,
        TypedExpr::If(i) => i.span,
    }
}

pub(super) fn pat_span(p: &TypedPat) -> Span {
    match &p.node {
        TPat::Wild(s)
        | TPat::Unit(s)
        | TPat::Var { span: s, .. }
        | TPat::LitInt { span: s, .. }
        | TPat::Char { span: s, .. }
        | TPat::Str { span: s, .. }
        | TPat::Bool { span: s, .. }
        | TPat::Ctor { span: s, .. }
        | TPat::Tuple { span: s, .. }
        | TPat::List { span: s, .. }
        | TPat::Cons { span: s, .. }
        | TPat::As { span: s, .. }
        | TPat::Annotated { span: s, .. } => *s,
    }
}

pub(super) fn param_display_name(p: &TypedPat, i: usize) -> String {
    match &p.node {
        TPat::Var { name, .. } => name.clone(),
        TPat::As { name, .. } => name.clone(),
        _ => format!("_p{i}"),
    }
}

fn map_binop(op: ABinOp) -> Option<CoreBinOp> {
    Some(match op {
        ABinOp::Add => CoreBinOp::Add,
        ABinOp::Sub => CoreBinOp::Sub,
        ABinOp::Mul => CoreBinOp::Mul,
        ABinOp::Div => CoreBinOp::Div,
        ABinOp::Mod => CoreBinOp::Mod,
        ABinOp::Land => CoreBinOp::Land,
        ABinOp::Lor => CoreBinOp::Lor,
        ABinOp::Lxor => CoreBinOp::Lxor,
        ABinOp::Lsl => CoreBinOp::Lsl,
        ABinOp::Lsr => CoreBinOp::Lsr,
        ABinOp::Asr => CoreBinOp::Asr,
        _ => return None,
    })
}

fn map_cmpop(op: ABinOp) -> Option<CoreOrdOp> {
    Some(match op {
        ABinOp::Lt => CoreOrdOp::Lt,
        ABinOp::Le => CoreOrdOp::Le,
        ABinOp::Gt => CoreOrdOp::Gt,
        ABinOp::Ge => CoreOrdOp::Ge,
        _ => return None,
    })
}

/// Re-synthesize an application head's full instantiated function type:
/// `A1 -> (A2 -> … -> R)`. The head node carries its own instantiated
/// function type (M2's `infer_app` keeps it unmutated — the currently
/// consumed type lives in a local there), but synthesis from the argument
/// node types plus the application's result type stays the single source for
/// use-site matching: it is uniform across named, qualified and computed
/// heads and independent of any unification-state drift on the head cell.
pub(super) fn synth_head_ty(args: &[TypedE], result: &UType) -> UType {
    let mut cur = result.clone();
    for a in args.iter().rev() {
        cur = UType::fun(a.ty.clone(), cur);
    }
    cur
}

/// Peel annotation wrappers off a head node (annotations are dropped by
/// lowering, but M2 classifies an annotated head as `None` — the inner
/// reference is what resolves).
pub(super) fn peel_annotated(e: &TypedE) -> &TypedE {
    let mut cur = e;
    while let TypedExpr::Annotated { expr, .. } = &cur.node {
        cur = expr;
    }
    cur
}

/// The Core type of a scalar endpoint.
fn scalar_core(s: CoreScalar) -> CoreType {
    match s {
        CoreScalar::Int(t) => CoreType::Int(t),
        CoreScalar::Char => CoreType::Char,
    }
}

// ---------------------------------------------------------------------------
// Expression lowering
// ---------------------------------------------------------------------------

/// What an application head resolved to.
enum HeadResolution {
    Callee(CoreCallee),
    /// A flat prelude conversion applied to its single argument.
    Convert { from: CoreScalar, to: CoreScalar },
}

impl<'p> MonoCtx<'p> {
    pub(super) fn lower_expr(&mut self, e: &TypedE, env: &mut LowerEnv) -> Result<CoreExpr, CoreError> {
        let span = expr_span(e);
        let ty = self.conv_top(&e.ty, span)?;
        match &e.node {
            TypedExpr::Unit(_) => Ok(CoreExpr::Unit { ty, span }),
            TypedExpr::Int { value, .. } => Ok(CoreExpr::Int { value: *value, ty, span }),
            TypedExpr::Str { value, .. } => {
                let sid = self.ensure_str_static(value)?;
                Ok(CoreExpr::Str { static_id: sid, ty, span })
            }
            TypedExpr::Char { value, .. } => Ok(CoreExpr::Char { value: *value, ty, span }),
            TypedExpr::Bool { value, .. } => Ok(CoreExpr::Bool { value: *value, ty, span }),
            TypedExpr::Var { target, .. } => self.lower_var_ref(e, target, ty, span, env),
            TypedExpr::Qualified { ns, member, .. } => {
                let bid = self.ensure_ns_builtin(ns, member, ty.clone(), span)?;
                Ok(CoreExpr::BuiltinRef { builtin: bid, ty, span })
            }
            TypedExpr::Tuple { items, .. } => {
                let mut lets = vec![];
                let mut fs = vec![];
                for it in items {
                    fs.push(self.lower_operand(it, env, &mut lets)?);
                }
                Ok(wrap_lets(lets, CoreExpr::TupleConstruct { fields: fs, ty: ty.clone(), span }, ty))
            }
            TypedExpr::List { items, .. } => self.lower_list(items, ty, span, env),
            TypedExpr::App { args, .. } => {
                let head_use = synth_head_ty(args, &e.ty);
                self.lower_app(e, ty, &head_use, env)
            }
            TypedExpr::Cons { head, tail, .. } => {
                let inst = self.list_inst_of(&ty, span)?;
                let (_, cons_tag) = self.list_tags(inst, span)?;
                let mut lets = vec![];
                let h = self.lower_operand(head, env, &mut lets)?;
                let t = self.lower_operand(tail, env, &mut lets)?;
                let c = CoreExpr::CtorConstruct { adt: inst, tag: cons_tag, fields: vec![h, t], ty: ty.clone(), span };
                Ok(wrap_lets(lets, c, ty))
            }
            TypedExpr::Unary { op, operand, .. } => self.lower_unary(*op, operand, ty, span, env),
            TypedExpr::Binary { op, lhs, rhs, .. } => self.lower_binary(*op, lhs, rhs, ty, span, env),
            TypedExpr::Assign { global, global_id, value, .. } => {
                let gid = *self.mono_globals.get(global_id).ok_or_else(|| {
                    CoreError::new(span, format!("internal: mutable global `{global}` has no cell"))
                })?;
                let v = self.lower_expr(value, env)?;
                Ok(CoreExpr::Assign { global: gid, value: Box::new(v), ty, span })
            }
            TypedExpr::Sequence { lhs, rhs, .. } => {
                let l = self.lower_expr(lhs, env)?;
                let r = self.lower_expr(rhs, env)?;
                Ok(CoreExpr::Sequence { lhs: Box::new(l), rhs: Box::new(r), ty, span })
            }
            TypedExpr::If(ti) => self.lower_if(ti, ty, span, env),
            TypedExpr::Match { scrutinee, arms, .. } => {
                self.lower_match(scrutinee, arms, ty, span, env)
            }
            TypedExpr::Fun { params, body, .. } => self.lower_lambda(params, body, &ty, span, env),
            TypedExpr::LetIn { binding, body, .. } => {
                self.lower_locals(std::slice::from_ref(binding), body, env)
            }
            TypedExpr::Block { bindings, body, .. } => self.lower_locals(bindings, body, env),
            TypedExpr::Annotated { expr, .. } => self.lower_expr(expr, env),
        }
    }

    /// One operand of a multi-evaluation-point position: atoms stay inline,
    /// everything else becomes a let-temp (the explicit evaluation-order
    /// contract — [`crate::core`]).
    fn lower_operand(&mut self, e: &TypedE, env: &mut LowerEnv, lets: &mut Vec<PendingLet>) -> Result<CoreExpr, CoreError> {
        let span = expr_span(e);
        let core = self.lower_expr(e, env)?;
        if self.is_atomic_operand(&core) {
            return Ok(core);
        }
        let local = self.fresh_local("");
        let name = format!("_t{local}");
        lets.push(PendingLet { local, name: name.clone(), value: core, span });
        let ty = self.conv_top(&e.ty, span)?;
        Ok(CoreExpr::Var { local, name, ty, span })
    }

    /// Atomic = pure and order-free (module docs): literals, unit, local
    /// reads, immutable-global reads, pure references and nullary-constructor
    /// references. Mutable-global reads are deliberately NOT atomic (a read
    /// must never slide past a temped store).
    fn is_atomic_operand(&self, core: &CoreExpr) -> bool {
        match core {
            CoreExpr::Unit { .. }
            | CoreExpr::Int { .. }
            | CoreExpr::Char { .. }
            | CoreExpr::Bool { .. }
            | CoreExpr::Str { .. }
            | CoreExpr::Var { .. }
            | CoreExpr::FuncRef { .. }
            | CoreExpr::BuiltinRef { .. }
            | CoreExpr::ExternRef { .. }
            | CoreExpr::CtorNullary { .. } => true,
            CoreExpr::GlobalRead { global, .. } => !self.globals[*global as usize].mutable,
            _ => false,
        }
    }

    fn lower_var_ref(
        &mut self,
        e: &TypedE,
        target: &RefTarget,
        ty: CoreType,
        span: Span,
        env: &mut LowerEnv,
    ) -> Result<CoreExpr, CoreError> {
        match target {
            RefTarget::Local { slot } => {
                let info = env.get(*slot)?;
                match info {
                    SlotInfo::Mono { local, name } => Ok(CoreExpr::Var { local, name, ty, span }),
                    SlotInfo::Poly { scheme, instances, name, .. } => {
                        let inst = self.resolve_poly_instance(&scheme, &instances, &e.ty, span, &name)?;
                        match inst {
                            InstRef::LocFn(fid) => Ok(CoreExpr::FuncRef { func: fid, ty, span }),
                            InstRef::LocValue(l) => Ok(CoreExpr::Var { local: l, name, ty, span }),
                            _ => Err(CoreError::new(span, "internal: unexpected local instance kind")),
                        }
                    }
                }
            }
            RefTarget::Top { id, .. } => {
                let kind = self.prog.top_values[*id as usize].kind;
                if kind == RefKind::Extern {
                    let eid = *self
                        .extern_by_top
                        .get(id)
                        .ok_or_else(|| CoreError::new(span, "internal: extern without registration"))?;
                    return Ok(CoreExpr::ExternRef { extern_id: eid, ty, span });
                }
                let inst = self.ensure_top_instance(*id, &e.ty, span)?;
                match inst {
                    InstRef::TopFn(fid) => Ok(CoreExpr::FuncRef { func: fid, ty, span }),
                    InstRef::TopValue(gid) => Ok(CoreExpr::GlobalRead { global: gid, ty, span }),
                    _ => Err(CoreError::new(span, "internal: unexpected local instance kind")),
                }
            }
            RefTarget::MutableGlobal { id, .. } => {
                let gid = *self
                    .mono_globals
                    .get(id)
                    .ok_or_else(|| CoreError::new(span, "internal: mutable global without cell"))?;
                Ok(CoreExpr::GlobalRead { global: gid, ty, span })
            }
            RefTarget::Extern { id, .. } => {
                let eid = *self
                    .extern_by_top
                    .get(id)
                    .ok_or_else(|| CoreError::new(span, "internal: extern without registration"))?;
                Ok(CoreExpr::ExternRef { extern_id: eid, ty, span })
            }
            RefTarget::Ctor(info) => {
                // A nullary constructor as a value (M2 rejects bare non-nullary).
                let (inst, tag) = self.core_ctor_inst_tag(&ty, info, span)?;
                Ok(CoreExpr::CtorNullary { adt: inst, tag, ty, span })
            }
            RefTarget::Builtin { name } => {
                let bid = self.ensure_conv_builtin(name, ty.clone(), span)?;
                Ok(CoreExpr::BuiltinRef { builtin: bid, ty, span })
            }
        }
    }

    fn lower_list(&mut self, items: &[TypedE], ty: CoreType, span: Span, env: &mut LowerEnv) -> Result<CoreExpr, CoreError> {
        let inst = self.list_inst_of(&ty, span)?;
        let (nil_tag, cons_tag) = self.list_tags(inst, span)?;
        let mut lets = vec![];
        let mut elems = Vec::with_capacity(items.len());
        for it in items {
            elems.push(self.lower_operand(it, env, &mut lets)?);
        }
        // Right-associative cons chain; elements were evaluated left to
        // right. Cells allocate innermost-first when M4 emits post-order.
        let mut cur = CoreExpr::CtorNullary { adt: inst, tag: nil_tag, ty: ty.clone(), span };
        for f in elems.into_iter().rev() {
            cur = CoreExpr::CtorConstruct { adt: inst, tag: cons_tag, fields: vec![f, cur], ty: ty.clone(), span };
        }
        Ok(wrap_lets(lets, cur, ty))
    }

    fn lower_unary(&mut self, op: UnaryOp, operand: &TypedE, ty: CoreType, span: Span, env: &mut LowerEnv) -> Result<CoreExpr, CoreError> {
        match op {
            UnaryOp::Neg => {
                // Fold a negated integer literal (M2 range-checked the negated
                // value); everything else stays an explicit Neg at the width.
                if let TypedExpr::Int { value, .. } = &operand.node {
                    let v = *value;
                    if v == i128::MIN || v == i128::MAX {
                        return Err(CoreError::new(span, "internal: out-of-range integer literal"));
                    }
                    return Ok(CoreExpr::Int { value: -v, ty, span });
                }
                if ty.as_int().is_none() {
                    return Err(CoreError::new(span, "internal: unary `-` on a non-integer"));
                }
                let v = self.lower_expr(operand, env)?;
                Ok(CoreExpr::Neg { ty, value: Box::new(v), span })
            }
            UnaryOp::Not => {
                let v = self.lower_expr(operand, env)?;
                Ok(CoreExpr::Not { value: Box::new(v), ty, span })
            }
        }
    }

    fn lower_binary(&mut self, op: ABinOp, lhs: &TypedE, rhs: &TypedE, ty: CoreType, span: Span, env: &mut LowerEnv) -> Result<CoreExpr, CoreError> {
        match op {
            ABinOp::Pipe => {
                // `x |> f` = `f x`: the left operand evaluates first (LTR).
                let mut lets = vec![];
                let l = self.lower_operand(lhs, env, &mut lets)?;
                let head_res = self.resolve_head_callee(rhs, &rhs.ty, None, &mut lets, span, env)?;
                let app = match head_res {
                    HeadResolution::Convert { from, to } => {
                        CoreExpr::Convert { from, to, value: Box::new(l), ty: ty.clone(), span }
                    }
                    HeadResolution::Callee(cs) => {
                        CoreExpr::App { callee: cs, args: vec![l], tail: TailMark::NonTail, ty: ty.clone(), span }
                    }
                };
                Ok(wrap_lets(lets, app, ty))
            }
            ABinOp::Eq | ABinOp::Ne => {
                let cmp_ty = self.conv_top(&lhs.ty, expr_span(lhs))?;
                // Defensive re-check (M2 + instantiation checks are the real
                // gates; this pins the invariant at the node).
                if !is_eq_safe(&cmp_ty) {
                    return Err(CoreError::new(
                        span,
                        format!(
                            "this comparison requires an equality-safe type, but `{}` contains a function value or the opaque `file` handle",
                            describe_type(&cmp_ty)
                        ),
                    ));
                }
                let mut lets = vec![];
                let l = self.lower_operand(lhs, env, &mut lets)?;
                let r = self.lower_operand(rhs, env, &mut lets)?;
                let eq = CoreExpr::Eq {
                    cmp_ty,
                    negated: op == ABinOp::Ne,
                    lhs: Box::new(l),
                    rhs: Box::new(r),
                    ty: CoreType::Bool,
                    span,
                };
                Ok(wrap_lets(lets, eq, CoreType::Bool))
            }
            ABinOp::Lt | ABinOp::Le | ABinOp::Gt | ABinOp::Ge => {
                let cop = map_cmpop(op).expect("comparison op");
                let dom_ty = self.conv_top(&lhs.ty, expr_span(lhs))?;
                let domain = match &dom_ty {
                    CoreType::Int(t) => CoreOrdered::Int(*t),
                    CoreType::Char => CoreOrdered::Char,
                    CoreType::String => CoreOrdered::String,
                    _ => {
                        return Err(CoreError::new(
                            span,
                            format!(
                                "this comparison requires an ordered type (integer, `char` or `string`), but `{}` is not",
                                describe_type(&dom_ty)
                            ),
                        ))
                    }
                };
                let mut lets = vec![];
                let l = self.lower_operand(lhs, env, &mut lets)?;
                let r = self.lower_operand(rhs, env, &mut lets)?;
                let ord = CoreExpr::Ord {
                    op: cop,
                    domain,
                    lhs: Box::new(l),
                    rhs: Box::new(r),
                    ty: CoreType::Bool,
                    span,
                };
                Ok(wrap_lets(lets, ord, CoreType::Bool))
            }
            ABinOp::And | ABinOp::Or => {
                // Short-circuit: the sub-expressions stay inside the node —
                // the RHS must NOT be evaluated when the LHS determines the
                // result (no effects, no traps — M4 task 10 witness).
                let lop = if op == ABinOp::And { CoreLogicOp::And } else { CoreLogicOp::Or };
                let l = self.lower_expr(lhs, env)?;
                let r = self.lower_expr(rhs, env)?;
                Ok(CoreExpr::ShortCircuit {
                    op: lop,
                    lhs: Box::new(l),
                    rhs: Box::new(r),
                    ty: CoreType::Bool,
                    span,
                })
            }
            _ => {
                // arithmetic / bitwise / shift at the concrete width
                let bop = map_binop(op)
                    .ok_or_else(|| CoreError::new(span, format!("internal: unknown operator `{}`", op.symbol())))?;
                if ty.as_int().is_none() {
                    return Err(CoreError::new(
                        span,
                        format!("internal: `{}` operand is not an integer", op.symbol()),
                    ));
                }
                let mut lets = vec![];
                let l = self.lower_operand(lhs, env, &mut lets)?;
                let r = self.lower_operand(rhs, env, &mut lets)?;
                Ok(wrap_lets(lets, CoreExpr::Bin { op: bop, ty: ty.clone(), lhs: Box::new(l), rhs: Box::new(r), span }, ty))
            }
        }
    }

    fn lower_app(
        &mut self,
        e: &TypedE,
        ty: CoreType,
        head_use: &UType,
        env: &mut LowerEnv,
    ) -> Result<CoreExpr, CoreError> {
        let span = expr_span(e);
        let (head, args, callee): (&TypedE, &[TypedE], Option<&Callee>) = match &e.node {
            TypedExpr::App { head, args, callee, .. } => (head, args, callee.as_ref()),
            _ => return Err(CoreError::new(span, "internal: lower_app on a non-application")),
        };
        // Constructor application: tag + packed fields (never a call).
        if let Some(Callee::Ctor(info)) = callee {
            return self.lower_ctor_app(info, args, ty, span, env);
        }
        let mut lets: Vec<PendingLet> = vec![];
        let head_res = self.resolve_head_callee(head, head_use, callee, &mut lets, span, env)?;
        match head_res {
            HeadResolution::Convert { from, to } => {
                if args.len() != 1 {
                    return Err(CoreError::new(
                        span,
                        format!("internal: conversion applied to {} argument(s)", args.len()),
                    ));
                }
                // Defensive endpoint check against the typed nodes.
                let arg_ty = self.conv_top(&args[0].ty, expr_span(&args[0]))?;
                let want_from = scalar_core(from);
                let want_to = scalar_core(to);
                if self.interner.id_of(&arg_ty) != self.interner.id_of(&want_from)
                    || self.interner.id_of(&ty) != self.interner.id_of(&want_to)
                {
                    return Err(CoreError::new(
                        span,
                        "internal: conversion endpoints do not match the typed application",
                    ));
                }
                let v = self.lower_operand(&args[0], env, &mut lets)?;
                let cv = CoreExpr::Convert { from, to, value: Box::new(v), ty: ty.clone(), span };
                Ok(wrap_lets(lets, cv, ty))
            }
            HeadResolution::Callee(cs) => {
                let mut arg_ops = Vec::with_capacity(args.len());
                for a in args {
                    arg_ops.push(self.lower_operand(a, env, &mut lets)?);
                }
                let app = CoreExpr::App { callee: cs, args: arg_ops, tail: TailMark::NonTail, ty: ty.clone(), span };
                Ok(wrap_lets(lets, app, ty))
            }
        }
    }

    fn lower_ctor_app(
        &mut self,
        info: &Arc<CtorInfo>,
        args: &[TypedE],
        ty: CoreType,
        span: Span,
        env: &mut LowerEnv,
    ) -> Result<CoreExpr, CoreError> {
        if args.len() != 1 {
            return Err(CoreError::new(
                span,
                format!("internal: constructor `{}` applied to {} argument group(s)", info.name, args.len()),
            ));
        }
        let (inst, tag) = self.core_ctor_inst_tag(&ty, info, span)?;
        let arity = info.arity();
        let mut lets = vec![];
        let fields: Vec<CoreExpr> = if arity <= 1 {
            vec![self.lower_operand(&args[0], env, &mut lets)?]
        } else if let TypedExpr::Tuple { items, .. } = &args[0].node {
            if items.len() != arity {
                return Err(CoreError::new(
                    span,
                    format!("internal: constructor `{}` takes {arity} field(s)", info.name),
                ));
            }
            let mut fs = Vec::with_capacity(items.len());
            for it in items {
                fs.push(self.lower_operand(it, env, &mut lets)?);
            }
            fs
        } else {
            // A tuple-typed value passed as the field bundle: extract the
            // fields from it (uniform semantics with the syntactic form).
            // The bundle must live in a local: an atom that is not already a
            // reference (e.g. an immutable-global read) is temped here.
            let bundle = self.lower_operand(&args[0], env, &mut lets)?;
            let bl = match bundle {
                CoreExpr::Var { local, .. } => local,
                other => {
                    let l = self.fresh_local("b");
                    lets.push(PendingLet {
                        local: l,
                        name: "_b".to_string(),
                        value: other,
                        span: expr_span(&args[0]),
                    });
                    l
                }
            };
            let bty = self.conv_top(&args[0].ty, expr_span(&args[0]))?;
            let items = match &bty {
                CoreType::Tuple(items) => items.clone(),
                _ => {
                    return Err(CoreError::new(
                        span,
                        format!("internal: constructor `{}` bundle is not a tuple", info.name),
                    ))
                }
            };
            if items.len() != arity {
                return Err(CoreError::new(
                    span,
                    format!("internal: constructor `{}` takes {arity} field(s)", info.name),
                ));
            }
            (0..arity)
                .map(|i| {
                    CoreExpr::Project {
                        target: bl,
                        kind: CoreProject::TupleField { index: i },
                        ty: items[i].clone(),
                        span,
                    }
                })
                .collect()
        };
        let c = CoreExpr::CtorConstruct { adt: inst, tag, fields, ty: ty.clone(), span };
        Ok(wrap_lets(lets, c, ty))
    }

    /// Resolve an application head (App callee or `|>` right operand) to a
    /// Core callee or a conversion.
    fn resolve_head_callee(
        &mut self,
        head: &TypedE,
        use_ty: &UType,
        callee: Option<&Callee>,
        lets: &mut Vec<PendingLet>,
        span: Span,
        env: &mut LowerEnv,
    ) -> Result<HeadResolution, CoreError> {
        let eff: Option<Callee> = match callee {
            Some(c) => Some(c.clone()),
            None => match &peel_annotated(head).node {
                TypedExpr::Var { target, .. } => Some(target.callee()),
                TypedExpr::Qualified { ns, member, .. } => {
                    Some(Callee::Namespace { ns: ns.clone(), member: member.clone() })
                }
                _ => None,
            },
        };
        match eff {
            Some(Callee::Top { id }) => {
                let kind = self.prog.top_values[id as usize].kind;
                match kind {
                    RefKind::Extern => Ok(HeadResolution::Callee(CoreCallee::Extern {
                        extern_id: *self
                            .extern_by_top
                            .get(&id)
                            .ok_or_else(|| CoreError::new(span, "internal: extern without registration"))?,
                    })),
                    RefKind::MutableGlobal => {
                        let gid = *self
                            .mono_globals
                            .get(&id)
                            .ok_or_else(|| CoreError::new(span, "internal: mutable global without cell"))?;
                        Ok(HeadResolution::Callee(self.global_value_callee(gid, span, lets)))
                    }
                    RefKind::TopValue => {
                        let inst = self.ensure_top_instance(id, use_ty, span)?;
                        match inst {
                            InstRef::TopFn(fid) => Ok(HeadResolution::Callee(CoreCallee::Func { func: fid })),
                            InstRef::TopValue(gid) => {
                                Ok(HeadResolution::Callee(self.global_value_callee(gid, span, lets)))
                            }
                            _ => Err(CoreError::new(span, "internal: unexpected local instance kind")),
                        }
                    }
                    _ => Err(CoreError::new(span, "internal: unexpected top-level kind in head position")),
                }
            }
            Some(Callee::MutableGlobal { id }) => {
                let gid = *self
                    .mono_globals
                    .get(&id)
                    .ok_or_else(|| CoreError::new(span, "internal: mutable global without cell"))?;
                Ok(HeadResolution::Callee(self.global_value_callee(gid, span, lets)))
            }
            Some(Callee::Extern { id }) => Ok(HeadResolution::Callee(CoreCallee::Extern {
                extern_id: *self
                    .extern_by_top
                    .get(&id)
                    .ok_or_else(|| CoreError::new(span, "internal: extern without registration"))?,
            })),
            Some(Callee::Local { slot }) => {
                let info = env.get(slot)?;
                match info {
                    SlotInfo::Mono { local, .. } => Ok(HeadResolution::Callee(CoreCallee::Value { local })),
                    SlotInfo::Poly { scheme, instances, name, .. } => {
                        let inst = self.resolve_poly_instance(&scheme, &instances, use_ty, span, &name)?;
                        match inst {
                            InstRef::LocFn(fid) => Ok(HeadResolution::Callee(CoreCallee::Func { func: fid })),
                            InstRef::LocValue(l) => Ok(HeadResolution::Callee(CoreCallee::Value { local: l })),
                            _ => Err(CoreError::new(span, "internal: unexpected local instance kind")),
                        }
                    }
                }
            }
            Some(Callee::Namespace { ns, member }) => {
                let hty = self.conv_top(use_ty, span)?;
                let bid = self.ensure_ns_builtin(&ns, &member, hty, span)?;
                Ok(HeadResolution::Callee(CoreCallee::Builtin { builtin: bid }))
            }
            Some(Callee::Builtin { name }) => {
                // M5: reserved `__ml8_*` primitives are runtime targets —
                // head position lowers to a direct builtin call (the same
                // shape as the namespace-member builtin path).
                if crate::stdlib::is_primitive(&name) {
                    let hty = self.conv_top(use_ty, span)?;
                    let bid = self.ensure_primitive_builtin(&name, hty, span)?;
                    Ok(HeadResolution::Callee(CoreCallee::Builtin { builtin: bid }))
                } else {
                    let (from, to) = parse_conversion(&name)
                        .ok_or_else(|| CoreError::new(span, format!("unknown builtin conversion `{name}`")))?;
                    Ok(HeadResolution::Convert { from, to })
                }
            }
            Some(Callee::Ctor(_)) => Err(CoreError::new(
                span,
                "internal: constructor as a head outside application",
            )),
            None => {
                // Computed head: lower it, always into a temp (it evaluates
                // before the arguments — source order).
                let h = self.lower_expr(head, env)?;
                let l = self.fresh_local("h");
                lets.push(PendingLet { local: l, name: "_h".to_string(), value: h, span: expr_span(head) });
                Ok(HeadResolution::Callee(CoreCallee::Value { local: l }))
            }
        }
    }

    /// Read a global cell into a fresh temp and return the value callee for it.
    fn global_value_callee(&mut self, gid: GlobalId, span: Span, lets: &mut Vec<PendingLet>) -> CoreCallee {
        let l = self.fresh_local("g");
        let gty = self.globals[gid as usize].ty.clone();
        lets.push(PendingLet {
            local: l,
            name: "_g".to_string(),
            value: CoreExpr::GlobalRead { global: gid, ty: gty, span },
            span,
        });
        CoreCallee::Value { local: l }
    }

    fn lower_if(&mut self, ti: &TypedIf, ty: CoreType, span: Span, env: &mut LowerEnv) -> Result<CoreExpr, CoreError> {
        // Source-order lowering; assembly folds the elif chain into nested
        // Ifs (innermost first).
        let cond = self.lower_expr(&ti.cond, env)?;
        let then_b = self.lower_expr(&ti.then_branch, env)?;
        let mut elif_conds = vec![];
        let mut elif_thens = vec![];
        for (c, b) in ti.elifs.iter() {
            elif_conds.push(self.lower_expr(c, env)?);
            elif_thens.push(self.lower_expr(b, env)?);
        }
        let else_b = self.lower_expr(&ti.else_branch, env)?;
        let mut acc = else_b;
        for (c, b) in elif_conds.into_iter().rev().zip(elif_thens.into_iter().rev()) {
            acc = CoreExpr::If {
                cond: Box::new(c),
                then_branch: Box::new(b),
                else_branch: Box::new(acc),
                ty: ty.clone(),
                span,
            };
        }
        Ok(CoreExpr::If {
            cond: Box::new(cond),
            then_branch: Box::new(then_b),
            else_branch: Box::new(acc),
            ty,
            span,
        })
    }

    fn lower_match(
        &mut self,
        scrutinee: &TypedE,
        arms: &[TypedArm],
        ty: CoreType,
        span: Span,
        env: &mut LowerEnv,
    ) -> Result<CoreExpr, CoreError> {
        let scrut_core = self.lower_expr(scrutinee, env)?;
        let existing = match &scrut_core {
            CoreExpr::Var { local, .. } => Some(*local),
            _ => None,
        };
        let (scrut_local, scrut_wrap) = match existing {
            Some(l) => (l, None),
            None => {
                let l = self.fresh_local("s");
                (l, Some(scrut_core))
            }
        };
        let mut core_arms = Vec::with_capacity(arms.len());
        for arm in arms {
            let mut steps = vec![];
            let mut binds = vec![];
            let mark = env.mark();
            self.lower_pat_steps(&arm.pat, scrut_local, env, &mut steps, &mut binds)?;
            let body = self.lower_expr(&arm.body, env)?;
            env.rollback(mark);
            core_arms.push(CoreArm { steps, binds, body, span: arm.span });
        }
        let m = CoreExpr::Match { scrut: scrut_local, arms: core_arms, ty: ty.clone(), span };
        Ok(match scrut_wrap {
            Some(val) => CoreExpr::Let {
                local: scrut_local,
                name: "_s".to_string(),
                value: Box::new(val),
                body: Box::new(m),
                ty,
                span,
            },
            None => m,
        })
    }

    fn lower_lambda(
        &mut self,
        params: &[TypedPat],
        body: &TypedE,
        ty: &CoreType,
        span: Span,
        env: &mut LowerEnv,
    ) -> Result<CoreExpr, CoreError> {
        let mark = env.mark();
        let lowered = self.lower_function_core(params, body, ty, env, span);
        env.rollback(mark);
        let (ps, body_core, ret) = lowered?;
        Ok(CoreExpr::Lambda { params: ps, ret, body: Box::new(body_core), ty: ty.clone(), span })
    }

    // -- local bindings -----------------------------------------------------------

    /// Lower a block/let-in: bindings in source order become let-temp chains
    /// around the body. Monomorphic bindings lower inline; polymorphic ones
    /// are specialized per concrete type by scanning the rest of the scope
    /// (module docs — the local mirror of top-level monomorphization).
    fn lower_locals(
        &mut self,
        bindings: &[TypedBinding],
        body: &TypedE,
        env: &mut LowerEnv,
    ) -> Result<CoreExpr, CoreError> {
        let mut pending: Vec<PendingLet> = vec![];
        let scope_mark = env.mark();
        for (i, b) in bindings.iter().enumerate() {
            if b.scheme.quantified.is_empty() {
                // Monomorphic local: inline value (or lambda for function-form).
                let local = self.fresh_local(&b.name);
                let init = if function_form(b) {
                    self.build_lambda_value(b, env)?
                } else {
                    self.lower_expr(&b.rhs, env)?
                };
                env.bind(b.slot, SlotInfo::Mono { local, name: b.name.clone() });
                pending.push(PendingLet { local, name: b.name.clone(), value: init, span: b.span });
            } else {
                // Polymorphic local: one instance per concrete type used.
                let uses = self.scan_uses(b.slot, bindings, i + 1, body);
                let mut instances: HashMap<Vec<TypeId>, InstRef> = HashMap::new();
                for (use_ty, use_span) in uses {
                    self.ensure_local_instance(b, &use_ty, use_span, env, &mut pending, &mut instances)?;
                }
                env.bind(
                    b.slot,
                    SlotInfo::Poly {
                        scheme: b.scheme.clone(),
                        instances,
                        name: b.name.clone(),
                        binding: std::rc::Rc::new(b.clone()),
                    },
                );
                // Zero-use polymorphic locals emit nothing (the documented
                // caveat: an effectful polymorphic initializer is not a
                // guaranteed feature — plan M3 design notes).
            }
        }
        let body_ty = self.conv_top(&body.ty, expr_span(body))?;
        let body_core = self.lower_expr(body, env)?;
        let result = wrap_lets(pending, body_core, body_ty);
        env.rollback(scope_mark);
        Ok(result)
    }

    /// Build the lambda VALUE for a monomorphic function-form local binding
    /// (`let f x = …` / `let f = fun x -> …`): parameters destructured into
    /// entry lets inside the lambda body.
    fn build_lambda_value(&mut self, b: &TypedBinding, env: &mut LowerEnv) -> Result<CoreExpr, CoreError> {
        let fun_ty = self.conv_top(&b.scheme.ty, b.span)?;
        let span = b.span;
        let (param_pats, body_expr) = if !b.params.is_empty() {
            (b.params.as_slice(), b.rhs.as_ref())
        } else if let TypedExpr::Fun { params, body, .. } = &b.rhs.node {
            (params.as_slice(), body.as_ref())
        } else {
            return Err(CoreError::new(
                span,
                format!("internal: `{}` is function-form without parameters or a lambda RHS", b.name),
            ));
        };
        let mark = env.mark();
        let lowered = self.lower_function_core(param_pats, body_expr, &fun_ty, env, span);
        env.rollback(mark);
        let (ps, body_core, ret) = lowered?;
        Ok(CoreExpr::Lambda { params: ps, ret, body: Box::new(body_core), ty: fun_ty, span })
    }
}

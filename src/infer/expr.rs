use std::collections::HashSet;
use std::sync::Arc;

use crate::ast::{Arm, BinOp, Expr, IfExpr, LetBinding, Pattern as APat, Type as AType, UnaryOp};
use crate::exhaust::{self, NP};
use crate::span::Span;
use crate::types::{
    instantiate, instantiate_fields, ConstraintKind, CtorInfo, Env, Prim, RefKind, UType, ValueInfo, VarKind,
    NAMESPACES,
};
use crate::unify::{IntObligation, TypeError};

use super::generalize::{fold_fun, hint_ctx};
use super::typed::*;
use super::Infer;

impl Infer {
    // -- binding inference --------------------------------------------------------

    /// Infer a `let` binding (parameters + RHS), generalize at the binding's
    /// boundary, and register it in `scope`. Top-level registration happens in
    /// the callers (duplicate/reserved checks first).
    pub(super) fn infer_binding(&mut self, b: &LetBinding, scope: &mut Env, kind: RefKind) -> Result<TypedBinding, TypeError> {
        if b.mutable && kind != RefKind::TopValue {
            // `let mutable` only routes here from the top level; locals are
            // caught by the caller (infer_let_local) — defensive.
            return Err(TypeError::new(b.name_span, "`let mutable` is only allowed at top level"));
        }
        let level = self.typer.mark();
        let slot = self.next_slot;
        self.next_slot += 1;
        let mut binders = HashSet::new();
        let mut param_typed: Vec<TypedPat> = vec![];
        let mut ann_typed: Option<UType> = None;
        let (rhs, ty) = if !b.params.is_empty() {
            let mut pvars = vec![];
            for p in &b.params {
                let fresh = self.typer.new_var(VarKind::Ordinary);
                let tp = self.type_pattern(p, &UType::Var(fresh), scope, &mut binders)?;
                let np = exhaust::normalize(p, self.env.ctor_table())?;
                if !exhaust::is_irrefutable(&mut self.typer, &tp.ty, &np) {
                    return Err(TypeError::new(
                        p.span(),
                        "refutable pattern in parameter position — `let` parameters must match every value of their type (literal, constructor and cons patterns can fail; bind a variable/wildcard and match inside the body)",
                    ));
                }
                pvars.push(tp.ty.clone());
                param_typed.push(tp);
            }
            let rhs = self.infer_expr(&b.rhs, scope, "binding RHS")?;
            let ty = fold_fun(&pvars, rhs.ty.clone());
            (rhs, ty)
        } else if let Some(ann) = &b.annotation {
            let ann_ty = self.conv_type(ann)?;
            ann_typed = Some(ann_ty.clone());
            let rhs = self.infer_expr(&b.rhs, scope, "binding RHS")?;
            self.typer.unify(&rhs.ty, &ann_ty, b.span, "annotated binding")?;
            (rhs, ann_ty)
        } else {
            let rhs = self.infer_expr(&b.rhs, scope, "binding RHS")?;
            let ty = rhs.ty.clone();
            (rhs, ty)
        };
        let scheme = self.generalize(&ty, level);
        if kind == RefKind::Local {
            scope.insert_local(
                b.name.clone(),
                ValueInfo { scheme: scheme.clone(), kind: RefKind::Local, span: b.span, slot },
            );
        }
        Ok(TypedBinding {
            name: b.name.clone(),
            slot,
            mutable: b.mutable,
            params: param_typed,
            annotation: ann_typed,
            scheme,
            rhs: Box::new(rhs),
            span: b.span,
        })
    }

    // -- expressions ---------------------------------------------------------------

    /// Dispatch to per-construct inference methods.
    ///
    /// F1 (stack safety): every construct lives in its own method, so the
    /// recursion `infer_expr → construct → children` carries one construct's
    /// locals per frame instead of the whole surface's. Combined with the
    /// large-stack worker thread in [`super::typecheck_program`] and the ratified
    /// AST depth budget (≤ 256, brief §3.7), accepted programs typecheck in
    /// any profile. M3/M4 passes may rely on the same budget.
    pub(super) fn infer_expr(&mut self, e: &Expr, env: &Env, ctx: &str) -> Result<TypedE, TypeError> {
        match e {
            Expr::Unit(span) => Ok(self.mk(TypedExpr::Unit(*span), UType::Prim(Prim::Unit))),
            Expr::Int { text, span } => self.infer_int_lit(text, *span),
            Expr::Str { value, span } => self.infer_str_lit(value, *span),
            Expr::Char { value, span } => {
                Ok(self.mk(TypedExpr::Char { value: *value, span: *span }, UType::Prim(Prim::Char)))
            }
            Expr::Bool { value, span } => {
                Ok(self.mk(TypedExpr::Bool { value: *value, span: *span }, UType::Prim(Prim::Bool)))
            }
            Expr::Var { name, span } => {
                let (ty, target) = self.resolve_value_ref(name, *span, env)?;
                Ok(self.mk(TypedExpr::Var { target, span: *span }, ty))
            }
            Expr::Ctor { name, span } => self.infer_ctor_value(name, *span),
            Expr::Qualified { module, item, span } => self.infer_qualified(module, item, *span),
            Expr::Tuple { items, span } => self.infer_tuple(items, *span, env),
            Expr::List { items, span } => self.infer_list(items, *span, env),
            Expr::Cons { head, tail, span } => self.infer_cons(head, tail, *span, env),
            Expr::App { head, args, span } => self.infer_app(head, args, *span, env, ctx),
            Expr::Unary { op, operand, span } => self.infer_unary(*op, operand, *span, env, ctx),
            Expr::Binary { op, lhs, rhs, span } => self.infer_binary(*op, lhs, rhs, *span, env, ctx),
            Expr::Assign { target, value, span } => self.infer_assign(target, value, *span, env, ctx),
            Expr::Sequence { lhs, rhs, span } => self.infer_sequence(lhs, rhs, *span, env, ctx),
            Expr::If(i) => self.infer_if(i, env, ctx),
            Expr::Match { scrutinee, arms, span } => self.infer_match(scrutinee, arms, *span, env, ctx),
            Expr::Fun { params, body, span } => self.infer_fun(params, body, *span, env),
            Expr::LetIn { binding, body, span } => self.infer_let_in(binding, body, *span, env),
            Expr::Block { bindings, body, span } => self.infer_block(bindings, body, *span, env),
            Expr::Annotated { expr, ty, span } => self.infer_annotated(expr, ty, *span, env, ctx),
        }
    }

    fn infer_int_lit(&mut self, text: &str, span: Span) -> Result<TypedE, TypeError> {
        let value = parse_int_literal(text);
        let kappa = self.typer.new_var(VarKind::Int);
        self.typer.int_obligations.push(IntObligation { value, var: kappa, span });
        Ok(self.mk(TypedExpr::Int { text: text.to_string(), value, span }, UType::Var(kappa)))
    }

    fn infer_str_lit(&mut self, value: &[u8], span: Span) -> Result<TypedE, TypeError> {
        if value.len() > MAX_CONTENT_LEN {
            return Err(TypeError::new(
                span,
                format!("string literal exceeds the {}-byte representable content ceiling", MAX_CONTENT_LEN),
            ));
        }
        Ok(self.mk(TypedExpr::Str { value: value.to_vec(), span }, UType::Prim(Prim::String)))
    }

    fn infer_tuple(&mut self, items: &[Box<Expr>], span: Span, env: &Env) -> Result<TypedE, TypeError> {
        let mut typed = vec![];
        let mut tys = vec![];
        for it in items {
            let t = self.infer_expr(it, env, "tuple element")?;
            tys.push(t.ty.clone());
            typed.push(t);
        }
        Ok(self.mk(TypedExpr::Tuple { items: typed, span }, UType::tuple(tys)))
    }

    fn infer_list(&mut self, items: &[Box<Expr>], span: Span, env: &Env) -> Result<TypedE, TypeError> {
        let elem = self.typer.new_var(VarKind::Ordinary);
        let mut typed = vec![];
        for it in items {
            let t = self.infer_expr(it, env, "list element")?;
            self.typer.unify(&t.ty, &UType::Var(elem), span, "list elements must share one type")?;
            typed.push(t);
        }
        let ty = self.list_type(UType::Var(elem));
        Ok(self.mk(TypedExpr::List { items: typed, span }, ty))
    }

    fn infer_cons(&mut self, head: &Expr, tail: &Expr, span: Span, env: &Env) -> Result<TypedE, TypeError> {
        let elem = self.typer.new_var(VarKind::Ordinary);
        let h = self.infer_expr(head, env, "cons head")?;
        self.typer.unify(&h.ty, &UType::Var(elem), span, "cons head/tail")?;
        let t = self.infer_expr(tail, env, "cons tail")?;
        let tail_ty = self.list_type(UType::Var(elem));
        self.typer.unify(&t.ty, &tail_ty, span, "cons tail must be a list")?;
        Ok(self.mk(TypedExpr::Cons { head: Box::new(h), tail: Box::new(t), span }, self.list_type(UType::Var(elem))))
    }

    fn infer_unary(&mut self, op: UnaryOp, operand: &Expr, span: Span, env: &Env, ctx: &str) -> Result<TypedE, TypeError> {
        match op {
            UnaryOp::Neg => {
                // Negative-literal special case: `- <int>` records ONE range
                // obligation for the negated value (so `-128` is a valid i8
                // while `-300` is not; huge literals fail either way). Any
                // other operand unifies into a fresh integer kind.
                if let Expr::Int { text, .. } = operand {
                    let v = parse_int_literal(text);
                    let neg = if v == i128::MAX { i128::MAX } else { -v };
                    let kappa = self.typer.new_var(VarKind::Int);
                    self.typer.int_obligations.push(IntObligation { value: neg, var: kappa, span });
                    let leaf = self.mk(
                        TypedExpr::Int { text: text.clone(), value: v, span: operand.span() },
                        UType::Var(kappa),
                    );
                    return Ok(self.mk(TypedExpr::Unary { op: UnaryOp::Neg, operand: Box::new(leaf), span }, UType::Var(kappa)));
                }
                let o = self.infer_expr(operand, env, "unary `-` operand")?;
                let kappa = self.typer.new_var(VarKind::Int);
                self.typer.unify(&o.ty, &UType::Var(kappa), span, &hint_ctx(ctx, "unary `-` requires an integer"))?;
                Ok(self.mk(TypedExpr::Unary { op: UnaryOp::Neg, operand: Box::new(o), span }, UType::Var(kappa)))
            }
            UnaryOp::Not => {
                let o = self.infer_expr(operand, env, "`not` operand")?;
                self.typer.unify(&o.ty, &UType::Prim(Prim::Bool), span, &hint_ctx(ctx, "`not : bool -> bool`"))?;
                Ok(self.mk(TypedExpr::Unary { op: UnaryOp::Not, operand: Box::new(o), span }, UType::Prim(Prim::Bool)))
            }
        }
    }

    fn infer_assign(&mut self, target: &Expr, value: &Expr, span: Span, env: &Env, ctx: &str) -> Result<TypedE, TypeError> {
        let name = match target {
            Expr::Var { name, .. } => name.clone(),
            other => {
                return Err(TypeError::new(
                    other.span(),
                    "assignment target must be a bare top-level mutable global identifier — compound targets (`(g x) <- 1`), qualified names, locals and immutable/function/extern bindings are rejected in v1",
                ))
            }
        };
        if NAMESPACES.contains(&name.as_str()) {
            return Err(TypeError::new(
                target.span(),
                format!("`{name}` is a compiler-provided namespace — qualified access only; it is not an assignable global"),
            ));
        }
        let info = match env.lookup_value(&name) {
            None => return Err(TypeError::new(target.span(), format!("unknown name `{name}`"))),
            Some(i) => i.clone(),
        };
        match info.kind {
            RefKind::MutableGlobal => {
                let v = self.infer_expr(value, env, "assignment RHS")?;
                self.typer.unify(
                    &v.ty,
                    &info.scheme.ty,
                    span,
                    &hint_ctx(ctx, &format!("assignment `{} <- …` requires the global's declared type", name)),
                )?;
                Ok(self.mk(
                    TypedExpr::Assign { global: name.clone(), global_id: info.slot, value: Box::new(v), span },
                    UType::Prim(Prim::Unit),
                ))
            }
            RefKind::Local => Err(TypeError::new(
                target.span(),
                format!("cannot assign to local binding `{name}` — only top-level `let mutable` globals are assignable in v1"),
            )),
            RefKind::TopValue => Err(TypeError::new(
                target.span(),
                format!("cannot assign to immutable binding `{name}` — only `let mutable` globals are assignable"),
            )),
            RefKind::Extern => Err(TypeError::new(target.span(), format!("cannot assign to extern `{name}`"))),
            RefKind::Builtin => Err(TypeError::new(target.span(), format!("cannot assign to builtin `{name}`"))),
            RefKind::Ctor | RefKind::NamespaceMember => {
                unreachable!("ctors/members are not in the value table")
            }
        }
    }

    fn infer_sequence(&mut self, lhs: &Expr, rhs: &Expr, span: Span, env: &Env, ctx: &str) -> Result<TypedE, TypeError> {
        let l = self.infer_expr(lhs, env, "sequence lhs")?;
        self.typer.unify(&l.ty, &UType::Prim(Prim::Unit), span, &hint_ctx(ctx, "in `e1; e2` — `e1` must have type `unit`"))?;
        let r = self.infer_expr(rhs, env, "sequence rhs")?;
        let ty = r.ty.clone();
        Ok(self.mk(TypedExpr::Sequence { lhs: Box::new(l), rhs: Box::new(r), span }, ty))
    }

    fn infer_if(&mut self, i: &IfExpr, env: &Env, ctx: &str) -> Result<TypedE, TypeError> {
        let c = self.infer_expr(&i.cond, env, "if condition")?;
        self.typer.unify(&c.ty, &UType::Prim(Prim::Bool), i.span, &hint_ctx(ctx, "if condition must be `bool`"))?;
        let thn = self.infer_expr(&i.then_branch, env, "then branch")?;
        let mut elifs = vec![];
        for (cond, br) in &i.elifs {
            let cc = self.infer_expr(cond, env, "elif condition")?;
            self.typer.unify(&cc.ty, &UType::Prim(Prim::Bool), i.span, &hint_ctx(ctx, "elif condition must be `bool`"))?;
            let bb = self.infer_expr(br, env, "elif branch")?;
            self.typer.unify(&bb.ty, &thn.ty, i.span, &hint_ctx(ctx, "if/elif branches must share one type"))?;
            elifs.push((cc, bb));
        }
        let els = self.infer_expr(&i.else_branch, env, "else branch")?;
        self.typer.unify(&els.ty, &thn.ty, i.span, &hint_ctx(ctx, "if/else branches must share one type"))?;
        let ty = thn.ty.clone();
        Ok(self.mk(
            TypedExpr::If(Box::new(TypedIf { cond: c, then_branch: thn, elifs, else_branch: els, span: i.span })),
            ty,
        ))
    }

    fn infer_match(&mut self, scrutinee: &Expr, arms: &[Arm], span: Span, env: &Env, ctx: &str) -> Result<TypedE, TypeError> {
        if arms.is_empty() {
            return Err(TypeError::new(span, "a `match` needs at least one arm"));
        }
        let scr = self.infer_expr(scrutinee, env, "match scrutinee")?;
        // Phase 1: type every arm pattern (this also resolves the scrutinee
        // type for exhaustiveness — every non-catch-all shape constrains it).
        let mut nps: Vec<NP> = vec![];
        let mut typed_pats: Vec<TypedPat> = vec![];
        let mut arm_envs: Vec<Env> = vec![];
        for arm in arms {
            let mut aenv = env.clone();
            let mut binders = HashSet::new();
            let tp = self.type_pattern(&arm.pat, &scr.ty, &mut aenv, &mut binders)?;
            let np = exhaust::normalize(&arm.pat, self.env.ctor_table())?;
            nps.push(np);
            typed_pats.push(tp);
            arm_envs.push(aenv);
        }
        exhaust::check_exhaustive(&mut self.typer, &scr.ty, &nps, span)?;
        // Redundant-pattern warnings (non-fatal; arm spans).
        for j in 1..nps.len() {
            if exhaust::is_redundant(&nps[j], &nps[..j]) {
                self.warnings.push(Warning {
                    kind: "redundant-pattern",
                    span: arms[j].span(),
                    msg: "this pattern is redundant — an earlier arm already covers everything it matches".to_string(),
                });
            }
        }
        // Phase 2: bodies (all arms share one type).
        let mut typed_arms: Vec<TypedArm> = vec![];
        let mut body_ty: Option<UType> = None;
        for (i, arm) in arms.iter().enumerate() {
            let b = self.infer_expr(&arm.body, &arm_envs[i], "match arm body")?;
            match &body_ty {
                None => body_ty = Some(b.ty.clone()),
                Some(t0) => self.typer.unify(&b.ty, t0, arm.span(), &hint_ctx(ctx, "all match arms must share one type"))?,
            }
            typed_arms.push(TypedArm { pat: typed_pats[i].clone(), body: b, span: arm.span() });
        }
        let ty = body_ty.expect("match was checked non-empty, so the first arm set the shared body type");
        Ok(self.mk(TypedExpr::Match { scrutinee: Box::new(scr), arms: typed_arms, span }, ty))
    }

    fn infer_fun(&mut self, params: &[APat], body: &Expr, span: Span, env: &Env) -> Result<TypedE, TypeError> {
        let mut fenv = env.clone();
        let mut typed_params = vec![];
        let mut pvars = vec![];
        let mut binders = HashSet::new();
        for p in params {
            let fresh = self.typer.new_var(VarKind::Ordinary);
            let tp = self.type_pattern(p, &UType::Var(fresh), &mut fenv, &mut binders)?;
            let np = exhaust::normalize(p, self.env.ctor_table())?;
            if !exhaust::is_irrefutable(&mut self.typer, &tp.ty, &np) {
                return Err(TypeError::new(
                    p.span(),
                    "refutable pattern in `fun` parameter position — parameters must match every value of their type",
                ));
            }
            pvars.push(tp.ty.clone());
            typed_params.push(tp);
        }
        let b = self.infer_expr(body, &fenv, "fun body")?;
        let ty = fold_fun(&pvars, b.ty.clone());
        Ok(self.mk(TypedExpr::Fun { params: typed_params, body: Box::new(b), span }, ty))
    }

    fn infer_let_in(&mut self, binding: &LetBinding, body: &Expr, span: Span, env: &Env) -> Result<TypedE, TypeError> {
        let mut benv = env.clone();
        self.check_not_local_mutable(binding)?;
        let tb = self.infer_binding(binding, &mut benv, RefKind::Local)?;
        let b = self.infer_expr(body, &benv, "let-in body")?;
        let ty = b.ty.clone();
        Ok(self.mk(TypedExpr::LetIn { binding: tb, body: Box::new(b), span }, ty))
    }

    fn infer_block(&mut self, bindings: &[LetBinding], body: &Expr, span: Span, env: &Env) -> Result<TypedE, TypeError> {
        let mut benv = env.clone();
        let mut tbs = vec![];
        for binding in bindings {
            self.check_not_local_mutable(binding)?;
            let tb = self.infer_binding(binding, &mut benv, RefKind::Local)?;
            tbs.push(tb);
        }
        let b = self.infer_expr(body, &benv, "block body")?;
        let ty = b.ty.clone();
        Ok(self.mk(TypedExpr::Block { bindings: tbs, body: Box::new(b), span }, ty))
    }

    fn infer_annotated(&mut self, expr: &Expr, ty: &AType, span: Span, env: &Env, ctx: &str) -> Result<TypedE, TypeError> {
        let ann = self.conv_type(ty)?;
        let e2 = self.infer_expr(expr, env, "annotated expression")?;
        self.typer.unify(&e2.ty, &ann, span, &hint_ctx(ctx, "annotation mismatch"))?;
        Ok(self.mk(TypedExpr::Annotated { expr: Box::new(e2), ann: ann.clone(), span }, ann))
    }

    fn check_not_local_mutable(&self, b: &LetBinding) -> Result<(), TypeError> {
        if b.mutable {
            return Err(TypeError::new(
                b.name_span,
                format!("`let mutable` is only allowed at top level — `{}` is a local binding (v1: locals are immutable)", b.name),
            ));
        }
        Ok(())
    }

    fn mk(&self, node: TypedExpr, ty: UType) -> TypedE {
        TypedE { node, ty }
    }

    pub(super) fn list_type(&self, elem: UType) -> UType {
        let def = self
            .env
            .get_type_ctor("list")
            .expect("prelude `list` always registered")
            .def
            .clone();
        UType::adt(def, vec![elem])
    }

    fn infer_app(&mut self, head: &Expr, args: &[Box<Expr>], span: Span, env: &Env, ctx: &str) -> Result<TypedE, TypeError> {
        // Constructor application: unary with tuple fields (brief §4).
        if let Expr::Ctor { name, .. } = head {
            return self.infer_ctor_app(name.as_str(), args, span, env, ctx);
        }
        let hf = self.infer_expr(head, env, "application head")?;
        let callee = match &hf.node {
            TypedExpr::Var { target, .. } => Some(target.callee()),
            // Qualified heads (`List.map f xs`, `raw.peek8 a`) carry their
            // namespace-member classification (F4).
            TypedExpr::Qualified { ns, member, .. } => {
                Some(Callee::Namespace { ns: ns.clone(), member: member.clone() })
            }
            // Computed heads (parenthesised expressions) carry no name
            // resolution — M3 dispatches on the head node itself.
            _ => None,
        };
        let mut arg_typed = vec![];
        // The head node keeps its INSTANTIATED FUNCTION TYPE (never mutated):
        // mono lowers computed heads through `lower_expr(head)` and needs the
        // full function shape there. The type currently being consumed lives
        // in the local `cur_ty`.
        let mut cur_ty = hf.ty.clone();
        for a in args {
            let tau = self.typer.new_var(VarKind::Ordinary);
            let rho = self.typer.new_var(VarKind::Ordinary);
            self.typer.unify(
                &cur_ty,
                &UType::fun(UType::Var(tau), UType::Var(rho)),
                span,
                &hint_ctx(ctx, "application — the callee must be a function"),
            )?;
            let at = self.infer_expr(a, env, "argument")?;
            self.typer.unify(&at.ty, &UType::Var(tau), span, &hint_ctx(ctx, "argument type"))?;
            arg_typed.push(at);
            cur_ty = UType::Var(rho);
        }
        let out_ty = cur_ty;
        Ok(self.mk(TypedExpr::App { head: Box::new(hf), args: arg_typed, callee, span }, out_ty))
    }

    fn infer_ctor_value(&mut self, name: &str, span: Span) -> Result<TypedE, TypeError> {
        let info = self.resolve_ctor(name, span)?;
        if !info.is_nullary() {
            return Err(TypeError::new(
                span,
                format!(
                    "constructor `{name}` takes {} field(s) — a bare non-nullary constructor is not a value in v1; apply it (e.g. `{name} e`{})",
                    info.arity(),
                    if info.arity() >= 2 { ", e2)" } else { "" }
                ),
            ));
        }
        let args: Vec<UType> = (0..info.adt.tyvar_names.len())
            .map(|_| UType::Var(self.typer.new_var(VarKind::Ordinary)))
            .collect();
        let ty = UType::adt(info.adt.clone(), args);
        Ok(self.mk(TypedExpr::Var { target: RefTarget::Ctor(info), span }, ty))
    }

    fn infer_ctor_app(&mut self, name: &str, args: &[Box<Expr>], span: Span, env: &Env, ctx: &str) -> Result<TypedE, TypeError> {
        let info = self.resolve_ctor(name, span)?;
        let k = info.arity();
        if k == 0 {
            return Err(TypeError::new(
                span,
                format!("nullary constructor `{name}` applied to {} argument(s) — it is already a value", args.len()),
            ));
        }
        if args.len() != 1 {
            return Err(TypeError::new(
                span,
                format!(
                    "constructor `{name}` takes {k} field(s) — application is unary with tuple fields: `{name} (e1, …)`"
                ),
            ));
        }
        let aargs: Vec<UType> = (0..info.adt.tyvar_names.len())
            .map(|_| UType::Var(self.typer.new_var(VarKind::Ordinary)))
            .collect();
        let field_tys = instantiate_fields(&aargs, &info.fields);
        let result_ty = UType::adt(info.adt.clone(), aargs.clone());
        let expected = if k == 1 { field_tys[0].clone() } else { UType::tuple(field_tys.clone()) };
        let at = self.infer_expr(&args[0], env, &hint_ctx(ctx, "constructor argument"))?;
        self.typer.unify(&at.ty, &expected, span, &hint_ctx(ctx, &format!("constructor `{name}`")))?;
        // The head node carries the constructor's application type
        // (fields → result) so M3 sees a well-typed spine.
        let head_ty = UType::fun(expected, result_ty.clone());
        let head_node = self.mk(
            TypedExpr::Var { target: RefTarget::Ctor(info.clone()), span: args[0].span() },
            head_ty,
        );
        Ok(self.mk(
            TypedExpr::App { head: Box::new(head_node), args: vec![at], callee: Some(Callee::Ctor(info)), span },
            result_ty,
        ))
    }

    /// Resolve a constructor name (namespace-as-value and unknown-ctor errors).
    pub(super) fn resolve_ctor(&self, name: &str, span: Span) -> Result<Arc<CtorInfo>, TypeError> {
        if NAMESPACES.contains(&name) {
            return Err(TypeError::new(
                span,
                format!("`{name}` is a compiler-provided namespace — qualified access only (e.g. `{name}.member`); it is not a value or constructor"),
            ));
        }
        self.env
            .get_ctor(name)
            .ok_or_else(|| TypeError::new(span, format!("unknown constructor `{name}`")))
    }

    fn infer_qualified(&mut self, module: &str, item: &str, span: Span) -> Result<TypedE, TypeError> {
        let ns = match self.env.ns_members(module) {
            Some(n) => n,
            None => {
                return Err(TypeError::new(
                    span,
                    format!(
                        "unknown namespace `{module}` — v1 provides the compiler namespaces only ({})",
                        NAMESPACES.join(", ")
                    ),
                ))
            }
        };
        let info = match ns.get(item) {
            Some(i) => i.clone(),
            None => {
                return Err(TypeError::new(span, format!("unknown member `{module}.{item}`")))
            }
        };
        let (ty, sub) = instantiate(&mut self.typer, &info.scheme);
        for &(qv, ck) in &info.scheme.constraints {
            if let Some(&fresh) = sub.get(&qv) {
                self.typer.record_constraint(fresh, ck, span);
            }
        }
        // M5: a member of a COMPILED namespace resolves to its actual
        // top-level binding (the stdlib definition carries the scheme) —
        // mono instantiates it exactly like a user function reference, so
        // instances are shared/specialized per concrete type. Only the
        // runtime-owned namespaces (`raw`, and the standalone builtin path)
        // keep the `Qualified`/`Callee::Namespace` builtin shape.
        if info.kind == RefKind::TopValue {
            let name = self.top_values[info.slot as usize].name.clone();
            return Ok(self.mk(
                TypedExpr::Var { target: RefTarget::Top { id: info.slot, name }, span },
                ty,
            ));
        }
        Ok(self.mk(
            TypedExpr::Qualified { ns: module.to_string(), member: item.to_string(), span },
            ty,
        ))
    }

    /// Resolve a value reference (locals first — `env` is the scoped
    /// environment — then the top-level table) with scheme instantiation and
    /// constraint transfer.
    fn resolve_value_ref(&mut self, name: &str, span: Span, env: &Env) -> Result<(UType, RefTarget), TypeError> {
        if NAMESPACES.contains(&name) {
            return Err(TypeError::new(
                span,
                format!("`{name}` is a compiler-provided namespace — qualified access only (e.g. `{name}.member`); it is not a value"),
            ));
        }
        let info = match env.lookup_value(name) {
            None => return Err(TypeError::new(span, format!("unknown name `{name}`"))),
            Some(i) => i.clone(),
        };
        let (ty, sub) = instantiate(&mut self.typer, &info.scheme);
        for &(qv, ck) in &info.scheme.constraints {
            if let Some(&fresh) = sub.get(&qv) {
                self.typer.record_constraint(fresh, ck, span);
            }
        }
        let target = match info.kind {
            RefKind::Local => RefTarget::Local { slot: info.slot },
            RefKind::TopValue => RefTarget::Top { id: info.slot, name: name.to_string() },
            RefKind::MutableGlobal => RefTarget::MutableGlobal { id: info.slot, name: name.to_string() },
            RefKind::Extern => RefTarget::Extern { id: info.slot, name: name.to_string() },
            RefKind::Builtin => RefTarget::Builtin { name: name.to_string() },
            RefKind::Ctor | RefKind::NamespaceMember => {
                unreachable!("ctors/members live outside the value table")
            }
        };
        Ok((ty, target))
    }

    fn infer_binary(&mut self, op: BinOp, lhs: &Expr, rhs: &Expr, span: Span, env: &Env, ctx: &str) -> Result<TypedE, TypeError> {
        use BinOp::*;
        let hint = |s: &str| hint_ctx(ctx, s);
        match op {
            Add | Sub | Mul | Div | Mod | Land | Lor | Lxor | Lsl | Lsr | Asr => {
                // One shared integer kind for operands and result (brief §3.1:
                // operators are not width-polymorphic; unresolved kinds
                // default to i8 at the binding boundary).
                let kappa = self.typer.new_var(VarKind::Int);
                let l = self.infer_expr(lhs, env, "left operand")?;
                self.typer.unify(&l.ty, &UType::Var(kappa), span, &hint(&format!("in `{}` — operands must be integers", op.symbol())))?;
                let r = self.infer_expr(rhs, env, "right operand")?;
                self.typer.unify(&r.ty, &UType::Var(kappa), span, &hint(&format!("in `{}` — operands must be integers", op.symbol())))?;
                Ok(self.mk(
                    TypedExpr::Binary { op, lhs: Box::new(l), rhs: Box::new(r), span },
                    UType::Var(kappa),
                ))
            }
            Eq | Ne => {
                let l = self.infer_expr(lhs, env, "left operand")?;
                let r = self.infer_expr(rhs, env, "right operand")?;
                self.typer.unify(&l.ty, &r.ty, span, &hint(&format!("in `{}` — both sides must share one type", op.symbol())))?;
                let u = self.typer.resolve(&l.ty);
                // Concrete violations fire now (even with free variables
                // elsewhere); free-variable parts become pending constraints
                // resolved at declaration finalisation / M3.
                self.typer.check_eq_safe_concrete(&u, span)?;
                let mut free = vec![];
                self.free_vars_of(&u, &mut free);
                for v in free {
                    self.typer.record_constraint(v, ConstraintKind::EqSafe, span);
                }
                Ok(self.mk(TypedExpr::Binary { op, lhs: Box::new(l), rhs: Box::new(r), span }, UType::Prim(Prim::Bool)))
            }
            Lt | Le | Gt | Ge => {
                let l = self.infer_expr(lhs, env, "left operand")?;
                let r = self.infer_expr(rhs, env, "right operand")?;
                self.typer.unify(&l.ty, &r.ty, span, &hint(&format!("in `{}` — both sides must share one type", op.symbol())))?;
                let u = self.typer.resolve(&l.ty);
                let mut free = vec![];
                self.free_vars_of(&u, &mut free);
                if free.is_empty() {
                    // Concrete: only integers, char and string are ordered.
                    self.typer.check_ordered_concrete(&u, span)?;
                } else {
                    for v in free {
                        self.typer.record_constraint(v, ConstraintKind::Ordered, span);
                    }
                }
                Ok(self.mk(TypedExpr::Binary { op, lhs: Box::new(l), rhs: Box::new(r), span }, UType::Prim(Prim::Bool)))
            }
            And | Or => {
                let l = self.infer_expr(lhs, env, "left operand")?;
                self.typer.unify(&l.ty, &UType::Prim(Prim::Bool), span, &hint(&format!("`{}` operates on `bool`", op.symbol())))?;
                let r = self.infer_expr(rhs, env, "right operand")?;
                self.typer.unify(&r.ty, &UType::Prim(Prim::Bool), span, &hint(&format!("`{}` operates on `bool`", op.symbol())))?;
                Ok(self.mk(TypedExpr::Binary { op, lhs: Box::new(l), rhs: Box::new(r), span }, UType::Prim(Prim::Bool)))
            }
            Pipe => {
                // `x |> f` = `f x`.
                let l = self.infer_expr(lhs, env, "`|>` left operand")?;
                let r = self.infer_expr(rhs, env, "`|>` right operand")?;
                let rho = self.typer.new_var(VarKind::Ordinary);
                self.typer.unify(
                    &r.ty,
                    &UType::fun(l.ty.clone(), UType::Var(rho)),
                    span,
                    &hint("`|>` — the right operand must be a function of the left operand's type"),
                )?;
                Ok(self.mk(TypedExpr::Binary { op, lhs: Box::new(l), rhs: Box::new(r), span }, UType::Var(rho)))
            }
        }
    }
}

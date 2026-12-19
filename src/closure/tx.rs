use crate::core::{CoreArm, CoreCallee, CoreError, CoreExpr, CoreType, LocalId, TailMark};

use crate::span::Span;

use super::Ctx;
use super::scan::references_local;
use super::{Binding, Target, is_pure_atom};

impl Ctx {
    // -- the transform -----------------------------------------------------------------

    pub(super) fn tx(&mut self, e: &CoreExpr, tail: bool) -> Result<CoreExpr, CoreError> {
        match e {
            CoreExpr::Let { local, name, value, body, ty, span } => {
                // Known-ref alias intercepts: the binding emits no code.
                let alias = match &**value {
                    CoreExpr::FuncRef { func, .. } => Some(Target::Func(*func)),
                    CoreExpr::BuiltinRef { builtin, .. } => Some(Target::Builtin(*builtin)),
                    CoreExpr::ExternRef { extern_id, .. } => Some(Target::Extern(*extern_id)),
                    CoreExpr::Var { local: l, .. } => match self.lookup(*l) {
                        Some(Binding::Ref(t)) => Some(t),
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(t) = alias {
                    let mark = self.mark();
                    self.bind_scope(*local, Binding::Ref(t));
                    let b = self.tx(body, tail)?;
                    self.rollback_scope(mark);
                    return Ok(b);
                }
                // A lambda bound directly: lift WITHOUT materialising — the
                // record is built only if the binding survives (a saturated
                // alias that refines away must not generate dead wrappers).
                // No clone of the lambda node: params/ret are small owned
                // values, the body transforms by reference (a deep chain
                // inside a lambda body must never be deep-cloned).
                if let CoreExpr::Lambda { params, ret, body: lam_body, .. } = &**value {
                    let span_l = value.span();
                    let ty_l = value.ty().clone();
                    let params_c = params.clone();
                    let ret_c = ret.clone();
                    let body_tx = self.tx(lam_body, true)?;
                    let (fid, _n) = self.lift_lambda(&params_c, &ret_c, body_tx, span_l)?;
                    let mark = self.mark();
                    self.bind_scope(*local, Binding::ClosureInst { target: Target::Func(fid) });
                    let b = self.tx(body, tail)?;
                    let survives = references_local(&b, *local, &self.prog);
                    self.rollback_scope(mark);
                    if !survives {
                        return Ok(b);
                    }
                    let v = self.materialise(Target::Func(fid), &ty_l, span_l)?;
                    return Ok(CoreExpr::Let {
                        local: *local,
                        name: name.clone(),
                        value: Box::new(v),
                        body: Box::new(b),
                        ty: ty.clone(),
                        span: *span,
                    });
                }
                let v = self.tx(value, false)?;
                // Tracked closure instance: a stage-0 record with pure captures.
                let tracked = match &v {
                    CoreExpr::ClosureConstruct { code, captures, .. } => {
                        let si = self.stage_info.get(code).copied();
                        let pure = captures.iter().all(is_pure_atom);
                        match si {
                            Some(si) if si.p == 0 && pure => Some(Binding::ClosureInst { target: si.target }),
                            _ => None,
                        }
                    }
                    _ => None,
                };
                let mark = self.mark();
                if let Some(binding) = tracked {
                    self.bind_scope(*local, binding);
                }
                let b = self.tx(body, tail)?;
                if tracked.is_some() {
                    self.rollback_scope(mark);
                    // Dead-binding elimination: the record is pure, and if
                    // nothing references it, drop the whole binding.
                    if !references_local(&b, *local, &self.prog) {
                        return Ok(b);
                    }
                } else {
                    self.rollback_scope(mark);
                }
                Ok(CoreExpr::Let {
                    local: *local,
                    name: name.clone(),
                    value: Box::new(v),
                    body: Box::new(b),
                    ty: ty.clone(),
                    span: *span,
                })
            }
            CoreExpr::Var { local, name, ty, span } => {
                if let Some(Binding::Ref(t)) = self.lookup(*local) {
                    // A value use of an aliased function reference: materialise.
                    return self.materialise(t, ty, *span);
                }
                let _ = (local, name);
                Ok(CoreExpr::Var { local: *local, name: name.clone(), ty: ty.clone(), span: *span })
            }
            CoreExpr::Lambda { params, ret, body, .. } => {
                // A lambda in a plain value position: lift + materialise the
                // stage-0 record immediately (no node clone — see lift_lambda).
                let span = e.span();
                let ty = e.ty().clone();
                let params_c = params.clone();
                let ret_c = ret.clone();
                let body_tx = self.tx(body, true)?;
                let (fid, _n) = self.lift_lambda(&params_c, &ret_c, body_tx, span)?;
                self.materialise(Target::Func(fid), &ty, span)
            }
            CoreExpr::FuncRef { func, ty, span } => self.materialise(Target::Func(*func), ty, *span),
            CoreExpr::BuiltinRef { builtin, ty, span } => self.materialise(Target::Builtin(*builtin), ty, *span),
            CoreExpr::ExternRef { extern_id, ty, span } => self.materialise(Target::Extern(*extern_id), ty, *span),
            CoreExpr::App { callee, args, ty, span, .. } => {
                self.tx_app(callee, args, ty, *span, tail)
            }
            CoreExpr::Sequence { lhs, rhs, ty, span } => Ok(CoreExpr::Sequence {
                lhs: Box::new(self.tx(lhs, false)?),
                rhs: Box::new(self.tx(rhs, tail)?),
                ty: ty.clone(),
                span: *span,
            }),
            CoreExpr::If { cond, then_branch, else_branch, ty, span } => Ok(CoreExpr::If {
                cond: Box::new(self.tx(cond, false)?),
                then_branch: Box::new(self.tx(then_branch, tail)?),
                else_branch: Box::new(self.tx(else_branch, tail)?),
                ty: ty.clone(),
                span: *span,
            }),
            CoreExpr::Match { scrut, arms, ty, span } => {
                let mut new_arms = Vec::with_capacity(arms.len());
                for arm in arms {
                    new_arms.push(CoreArm {
                        steps: arm.steps.clone(),
                        binds: arm.binds.clone(),
                        body: self.tx(&arm.body, tail)?,
                        span: arm.span,
                    });
                }
                Ok(CoreExpr::Match {
                    scrut: *scrut,
                    arms: new_arms,
                    ty: ty.clone(),
                    span: *span,
                })
            }
            CoreExpr::Assign { global, value, ty, span } => Ok(CoreExpr::Assign {
                global: *global,
                value: Box::new(self.tx(value, false)?),
                ty: ty.clone(),
                span: *span,
            }),
            CoreExpr::CtorConstruct { adt, tag, fields, ty, span } => {
                // Chain fast path (F4): right-nested constructor chains — the
                // shape a flat list literal lowers to — transform ITERATIVELY,
                // so tx recursion stays O(non-chain nesting) and a 10,000+
                // element literal never approaches the worker stack budget.
                if let Some(levels) = crate::core::ctor_chain_spine(e) {
                    return self.tx_ctor_chain(&levels);
                }
                Ok(CoreExpr::CtorConstruct {
                    adt: *adt,
                    tag: *tag,
                    fields: self.tx_fields(fields)?,
                    ty: ty.clone(),
                    span: *span,
                })
            }
            CoreExpr::TupleConstruct { fields, ty, span } => Ok(CoreExpr::TupleConstruct {
                fields: self.tx_fields(fields)?,
                ty: ty.clone(),
                span: *span,
            }),
            CoreExpr::Convert { from, to, value, ty, span } => Ok(CoreExpr::Convert {
                from: *from,
                to: *to,
                value: Box::new(self.tx(value, false)?),
                ty: ty.clone(),
                span: *span,
            }),
            CoreExpr::Not { value, ty, span } => Ok(CoreExpr::Not {
                value: Box::new(self.tx(value, false)?),
                ty: ty.clone(),
                span: *span,
            }),
            CoreExpr::Neg { ty, value, span } => Ok(CoreExpr::Neg {
                ty: ty.clone(),
                value: Box::new(self.tx(value, false)?),
                span: *span,
            }),
            CoreExpr::Bin { op, ty, lhs, rhs, span } => Ok(CoreExpr::Bin {
                op: *op,
                ty: ty.clone(),
                lhs: Box::new(self.tx(lhs, false)?),
                rhs: Box::new(self.tx(rhs, false)?),
                span: *span,
            }),
            CoreExpr::ShortCircuit { op, lhs, rhs, ty, span } => Ok(CoreExpr::ShortCircuit {
                op: *op,
                lhs: Box::new(self.tx(lhs, false)?),
                rhs: Box::new(self.tx(rhs, false)?),
                ty: ty.clone(),
                span: *span,
            }),
            CoreExpr::Eq { cmp_ty, negated, lhs, rhs, ty, span } => Ok(CoreExpr::Eq {
                cmp_ty: cmp_ty.clone(),
                negated: *negated,
                lhs: Box::new(self.tx(lhs, false)?),
                rhs: Box::new(self.tx(rhs, false)?),
                ty: ty.clone(),
                span: *span,
            }),
            CoreExpr::Ord { op, domain, lhs, rhs, ty, span } => Ok(CoreExpr::Ord {
                op: *op,
                domain: domain.clone(),
                lhs: Box::new(self.tx(lhs, false)?),
                rhs: Box::new(self.tx(rhs, false)?),
                ty: ty.clone(),
                span: *span,
            }),
            // Leaves and already-lowered nodes.
            CoreExpr::Unit { .. }
            | CoreExpr::Int { .. }
            | CoreExpr::Char { .. }
            | CoreExpr::Bool { .. }
            | CoreExpr::Str { .. }
            | CoreExpr::Project { .. }
            | CoreExpr::GlobalRead { .. }
            | CoreExpr::CtorNullary { .. } => Ok(e.clone()),
            other => Err(CoreError::new(
                other.span(),
                "internal: closure conversion saw a node it does not transform (Lambda must be lifted)",
            )),
        }
    }

    fn tx_fields(&mut self, fields: &[CoreExpr]) -> Result<Vec<CoreExpr>, CoreError> {
        let mut out = Vec::with_capacity(fields.len());
        for f in fields {
            out.push(self.tx(f, false)?);
        }
        Ok(out)
    }

    /// Iterative transform of a right-nested `CtorConstruct` chain (F4):
    /// `levels` is the spine from [`crate::core::ctor_chain_spine`] —
    /// `(node, chain-field position)` pairs from the root down to (but not
    /// including) the innermost constructor node. The innermost node transforms
    /// through the ordinary path (its fields hold no further chain link; any
    /// remaining subtrees are AST-bounded), then the fold rebuilds each level
    /// outward, substituting the folded child. Recursion depth is O(1) in the
    /// chain length.
    fn tx_ctor_chain(&mut self, levels: &[(&CoreExpr, usize)]) -> Result<CoreExpr, CoreError> {
        let (last_node, last_pos) = *levels.last().expect("non-empty spine");
        let inner = match last_node {
            CoreExpr::CtorConstruct { fields, .. } => &fields[last_pos],
            _ => unreachable!("spine links are constructors"),
        };
        let mut acc = Some(self.tx(inner, false)?);
        for &(node, pos) in levels.iter().rev() {
            if let CoreExpr::CtorConstruct { adt, tag, fields, ty, span } = node {
                // The folded child is consumed exactly once — at the chain
                // link. `take(pos)` / `skip(pos + 1)` exclude the link from
                // both ordinary slices (a plain `split_at` on either side
                // would leave the link in one of them and re-transform the
                // whole sub-chain there — exponential).
                let chain = acc.take().expect("every level consumes the fold");
                let mut fs: Vec<CoreExpr> = Vec::with_capacity(fields.len());
                for f in fields.iter().take(pos) {
                    fs.push(self.tx(f, false)?);
                }
                fs.push(chain);
                for f in fields.iter().skip(pos + 1) {
                    fs.push(self.tx(f, false)?);
                }
                acc = Some(CoreExpr::CtorConstruct {
                    adt: *adt,
                    tag: *tag,
                    fields: fs,
                    ty: ty.clone(),
                    span: *span,
                });
            }
        }
        Ok(acc.expect("non-empty spine"))
    }

    /// Application transformation: callee refinement + arity analysis + tail
    /// mark. Evaluation order is preserved: arguments transform left to right
    /// and the synthesized prefix cells are statically derived capture values.
    fn tx_app(
        &mut self,
        callee: &CoreCallee,
        args: &[CoreExpr],
        ty: &CoreType,
        span: Span,
        tail: bool,
    ) -> Result<CoreExpr, CoreError> {
        // Resolve the callee to a statically known target where refinement
        // allows (alias / tracked stage-0 closure instance — any application
        // count: the arity analysis below stages partials and refines
        // saturated ones; `tx_app` errors on over-application).
        let resolved: Option<Target> = match callee {
            CoreCallee::Func { func } => Some(Target::Func(*func)),
            CoreCallee::Builtin { builtin } => Some(Target::Builtin(*builtin)),
            CoreCallee::Extern { extern_id } => Some(Target::Extern(*extern_id)),
            CoreCallee::Value { local } => match self.lookup(*local) {
                Some(Binding::Ref(t)) => Some(t),
                Some(Binding::ClosureInst { target, .. }) => Some(target),
                None => None,
            },
        };
        let args_tx = self.tx_fields(args)?;
        let Some(target) = resolved else {
            // Opaque closure-record call. The unary closure ABI (§3.6) admits
            // exactly ONE parameter cell per record invocation: a k ≥ 2
            // application decomposes, type-directed, into a chain of unary
            // applications through fresh temp binders — evaluation order
            // preserved strictly (EVERY argument is evaluated into its own
            // sibling let temp before the first chained application, and the
            // chain reads only temps — see `decompose_value_call`), the
            // outermost (last) call keeps the original tail mark, inner calls
            // are NonTail.
            if args_tx.len() >= 2 {
                return self.decompose_value_call(callee, &args_tx, ty, span, tail);
            }
            let mark = if tail { TailMark::IndirectTail } else { TailMark::NonTail };
            return Ok(CoreExpr::App {
                callee: callee.clone(),
                args: args_tx,
                tail: mark,
                ty: ty.clone(),
                span,
            });
        };
        let (_m, n) = self.target_arity(target, span)?;
        if args_tx.len() > n {
            return Err(CoreError::new(
                span,
                format!(
                    "internal: application of {} argument(s) exceeds the arity {n} (M2 should have rejected it)",
                    args_tx.len()
                ),
            ));
        }
        if args_tx.len() == n {
            // Saturated: direct n-ary call, no closure allocation. The prefix
            // (free-var) cells lead, then the provided arguments.
            let mut cells = self.prefix_cells(target, span)?;
            cells.extend(args_tx);
            let mark = if tail { TailMark::DirectTail } else { TailMark::NonTail };
            return Ok(CoreExpr::App {
                callee: target.callee(),
                args: cells,
                tail: mark,
                ty: ty.clone(),
                span,
            });
        }
        // Partial application: a staged record taking the remaining args.
        let code = self.stage_for(target, args_tx.len(), span)?;
        let mut captures = self.prefix_cells(target, span)?;
        captures.extend(args_tx);
        Ok(CoreExpr::ClosureConstruct { code, captures, ty: ty.clone(), span })
    }

    /// Decompose an opaque multi-argument closure-record call into a chain of
    /// UNARY applications (§3.6 unary convention — a record invocation carries
    /// exactly one parameter cell + the hidden env cell): `f a1 a2 … ak`
    /// becomes `let v1 = a1 in … let vk = ak in let t1 = f v1 in … t(k-1) vk`,
    /// through fresh temp binders.
    ///
    /// **Evaluation-order guarantee (strict left-to-right, every argument):**
    /// each argument is evaluated into its OWN sibling let temp (`v_i`, bound
    /// in source order) BEFORE the first application of the chain, and the
    /// chained unary applications read ONLY those temps — no argument
    /// expression is evaluated inside the chain. This holds for every
    /// argument, allocating or not: an argument whose transformation produces
    /// a computation (e.g. a bare function reference or a tracked-lambda
    /// alias materialising into a stage record at its value use — mono's
    /// operand atomicity does not survive the closure pass's own refinement)
    /// has its construction ordered before any intermediate partial
    /// application, so the decomposition never interleaves argument
    /// evaluation with the chain. (The bindings nest `v1`-outermost, so the
    /// arguments evaluate in source order among themselves — the plain
    /// left-to-right order [`Self::tx_fields`] established in the caller.)
    ///
    /// The intermediate types are recomputed from the argument types and the
    /// application's result type (`rem[i]` = the type after applying `i`
    /// arguments); the outermost (final) call keeps the original tail mark,
    /// inner calls are [`TailMark::NonTail`].
    fn decompose_value_call(
        &mut self,
        callee: &CoreCallee,
        args: &[CoreExpr],
        ty: &CoreType,
        span: Span,
        tail: bool,
    ) -> Result<CoreExpr, CoreError> {
        let k = args.len();
        debug_assert!(k >= 2, "decomposition is only for multi-arg calls");
        // rem[i] = the type after applying i arguments (rem[k] = the result).
        let mut rem: Vec<CoreType> = vec![ty.clone(); k + 1];
        for i in (0..k).rev() {
            rem[i] = CoreType::fun(args[i].ty().clone(), rem[i + 1].clone());
        }
        // Argument temps v_1..v_k: every argument is evaluated into its own
        // sibling let BEFORE any chained application runs (the guarantee
        // above — all arguments first, whatever the argument node does).
        let arg_temps: Vec<LocalId> = (0..k).map(|_| self.fresh_locals(1)).collect();
        // Chain temps t_1..t_{k-1}: temps[j] holds the result of applying j+1 args.
        let temps: Vec<LocalId> = (0..k - 1).map(|_| self.fresh_locals(1)).collect();
        let outer_mark = if tail { TailMark::IndirectTail } else { TailMark::NonTail };
        // Innermost: the final application over the last argument temp (keeps
        // the original tail mark).
        let mut acc = CoreExpr::App {
            callee: CoreCallee::Value { local: temps[k - 2] },
            args: vec![CoreExpr::Var {
                local: arg_temps[k - 1],
                name: format!("_v{}", arg_temps[k - 1]),
                ty: args[k - 1].ty().clone(),
                span,
            }],
            tail: outer_mark,
            ty: rem[k].clone(),
            span,
        };
        // Wrap: Let t_i = App_i in rest, from i = k-1 down to 1. The chain
        // reads ONLY temps — never an argument expression.
        for i in (1..k).rev() {
            let from = if i == 1 {
                callee.clone()
            } else {
                CoreCallee::Value { local: temps[i - 2] }
            };
            let app_i = CoreExpr::App {
                callee: from,
                args: vec![CoreExpr::Var {
                    local: arg_temps[i - 1],
                    name: format!("_v{}", arg_temps[i - 1]),
                    ty: args[i - 1].ty().clone(),
                    span,
                }],
                tail: TailMark::NonTail,
                ty: rem[i].clone(),
                span,
            };
            acc = CoreExpr::Let {
                local: temps[i - 1],
                name: format!("_d{}", temps[i - 1]),
                value: Box::new(app_i),
                body: Box::new(acc),
                ty: rem[k].clone(),
                span,
            };
        }
        // Then wrap the ARGUMENT bindings outside the chain, left to right:
        // Let v_i = a_i in rest, from i = k down to 1. A let's `ty` is the
        // whole expression's type — the body of every argument binding is the
        // chain, whose type is the call's result type.
        for i in (0..k).rev() {
            acc = CoreExpr::Let {
                local: arg_temps[i],
                name: format!("_v{}", arg_temps[i]),
                value: Box::new(args[i].clone()),
                body: Box::new(acc),
                ty: ty.clone(),
                span,
            };
        }
        Ok(acc)
    }
}

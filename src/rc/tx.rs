use super::ctx::{FreshSpine, RcCtx};
use super::walk::{contains_dangerous_read, fresh_heap_arg};
use super::{eq_plan, needs_rc};

use crate::core::{
    CoreArm, CoreCallee, CoreError, CoreExpr, CoreStep, CoreType, EqPlan, GlobalId, LocalId,
    TailMark,
};

use crate::span::Span;

impl RcCtx {
    // -- reads -----------------------------------------------------------------

    /// Decrement the remaining-use count of `local` (one read occurrence is
    /// being processed).
    fn note_read(&mut self, local: LocalId) {
        if let Some(c) = self.uses.get_mut(&local) {
            *c = c.saturating_sub(1);
        }
    }

    /// A `Var` read transformed per position:
    /// - own position + heap + owning binder + last use + universal → MOVE
    ///   (marker; the obligation is consumed; no retain);
    /// - own position + heap otherwise (aliasing/store/branch, borrow binder,
    ///   or not last/universal) → RETAIN;
    /// - own position + untracked local (an RC temp flowing outward) → plain;
    /// - pure position / non-heap → plain borrow.
    fn tx_var(&mut self, local: LocalId, name: &str, ty: &CoreType, span: Span, own: bool) -> CoreExpr {
        self.note_read(local);
        let var = CoreExpr::Var { local, name: name.to_string(), ty: ty.clone(), span };
        if !own || !needs_rc(ty) {
            return var;
        }
        if !self.binders.contains_key(&local) {
            return var;
        }
        let last = self.uses.get(&local).copied().unwrap_or(0) == 0;
        if self.is_owned(local) && last && self.uni {
            self.set_owned(local, false);
            return CoreExpr::Move { value: Box::new(var), ty: ty.clone(), span };
        }
        CoreExpr::Retain { value: Box::new(var), ty: ty.clone(), span }
    }

    /// An expression in OWN position that is not a local read: statics
    /// (`Str`, payload-type `CtorNullary`) take the uniform retain (a runtime
    /// no-op while `rc == 0`); `Project` borrows a field of another block, so
    /// it retains the field when the field is heap-typed; fresh blocks
    /// (constructors, calls, records, conversions) are already owned.
    fn tx_own_expr(&mut self, e: CoreExpr, span: Span) -> CoreExpr {
        let ty = e.ty().clone();
        match &e {
            CoreExpr::Str { .. } | CoreExpr::CtorNullary { .. } | CoreExpr::Project { .. } if needs_rc(&ty) => {
                CoreExpr::Retain { value: Box::new(e), ty, span }
            }
            _ => e,
        }
    }

    // -- the transform -------------------------------------------------------------

    /// Transform `e`. `own`: the position consumes an owned reference (field
    /// store, call argument, let binding, global store, region result) or
    /// borrows (pure operators/comparisons/conditions). `exit`: the position
    /// is a region-result position (value leaves get the release wrap; marked
    /// calls run the pre-jump protocol). Branches and short-circuit RHS run
    /// with `uni = false`.
    pub(super) fn tx(&mut self, e: &CoreExpr, own: bool, exit: bool) -> Result<CoreExpr, CoreError> {
        match e {
            // -- structural ------------------------------------------------------
            CoreExpr::Let { local, name, value, body, ty, span } => {
                // M5.2 lifetime strengthening: the canonical raw-builtin
                // idiom `let p = raw.addr_of (Bytes.create n) in body` —
                // mono tempes the fresh argument, and the temp's release must
                // cover the WHOLE body (every use of the returned address
                // sees a live buffer), not stop at the call. The spine flow
                // below binds the temp around the binding; it transforms
                // every piece exactly once BY REFERENCE and rebuilds the
                // output nodes from the transformed parts — no input clone,
                // so deep bodies (F4 constructor chains) never drive
                // recursion here.
                if let Some(spine) = self.detect_fresh_spine(value.as_ref()) {
                    return self.tx_let_fresh_spine(&spine, local, name, body, ty, *span, own, exit);
                }
                let mut v = self.tx(value, true, false)?;
                let span_v = v.span();
                v = self.tx_own_expr(v, span_v);
                let heap = needs_rc(v.ty());
                if heap {
                    self.push_binder(*local, true, name, v.ty());
                    self.exits.push(*local);
                }
                let b = self.tx(body, own, exit)?;
                if heap {
                    self.exits.pop();
                    // Exit position: the body's tail fired this binder's
                    // release (it rides the exits carry). Non-exit position:
                    // the binder dies when the body completes — release it
                    // after the body's value through a temp (unless a
                    // universal last-use move already consumed it).
                    if !exit && self.is_owned(*local) {
                        let (rname, rty) = match self.binders.get(local) {
                            Some(bd) => (bd.name.clone(), bd.ty.clone()),
                            None => (name.clone(), v.ty().clone()),
                        };
                        self.binders.remove(local);
                        let rel = CoreExpr::Release {
                            value: Box::new(CoreExpr::Var { local: *local, name: rname, ty: rty, span: *span }),
                            ty: CoreType::Unit,
                            span: *span,
                        };
                        let t = self.fresh_temp();
                        // The ORIGINAL binding and value stay in place — only
                        // the body is wrapped: the temp captures the body's
                        // value, the release runs after it and before the
                        // temp is read. (Replacing the whole Let here would
                        // drop the binding and its value: every read of the
                        // binder — the release itself included — would dangle.)
                        let wrap = CoreExpr::Let {
                            local: t,
                            name: format!("_x{t}"),
                            value: Box::new(b),
                            body: Box::new(CoreExpr::Sequence {
                                lhs: Box::new(rel),
                                rhs: Box::new(CoreExpr::Var { local: t, name: format!("_x{t}"), ty: ty.clone(), span: *span }),
                                ty: ty.clone(),
                                span: *span,
                            }),
                            ty: ty.clone(),
                            span: *span,
                        };
                        return Ok(CoreExpr::Let {
                            local: *local,
                            name: name.clone(),
                            value: Box::new(v),
                            body: Box::new(wrap),
                            ty: ty.clone(),
                            span: *span,
                        });
                    }
                    self.binders.remove(local);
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
            CoreExpr::Sequence { lhs, rhs, ty, span } => {
                let l = self.tx(lhs, false, false)?;
                let r = self.tx(rhs, own, exit)?;
                Ok(CoreExpr::Sequence { lhs: Box::new(l), rhs: Box::new(r), ty: ty.clone(), span: *span })
            }
            CoreExpr::If { cond, then_branch, else_branch, ty, span } => {
                let c = self.tx(cond, false, false)?;
                // Exclusive branches: each fires its own releases — snapshot /
                // restore the owed flags around them; at an exit the branches
                // consume the obligations on every path.
                let snap = self.snapshot();
                let saved_uni = std::mem::replace(&mut self.uni, false);
                let t = self.tx(then_branch, own, exit)?;
                self.restore(&snap);
                let e2 = self.tx(else_branch, own, exit)?;
                self.uni = saved_uni;
                if exit {
                    self.consume_exits();
                }
                Ok(CoreExpr::If {
                    cond: Box::new(c),
                    then_branch: Box::new(t),
                    else_branch: Box::new(e2),
                    ty: ty.clone(),
                    span: *span,
                })
            }
            CoreExpr::Match { scrut, arms, ty, span } => {
                let mut new_arms = Vec::with_capacity(arms.len());
                for arm in arms {
                    let snap = self.snapshot();
                    let saved_uni = std::mem::replace(&mut self.uni, false);
                    // Extraction outputs are borrow binders (the scrutinee
                    // block owns its fields); they die with the arm body.
                    let mut pushed = vec![];
                    for s in &arm.steps {
                        if let CoreStep::ExtractCtorField { out, ty: fty, .. }
                        | CoreStep::ExtractTupleField { out, ty: fty, .. } = s
                        {
                            self.push_binder(*out, false, &format!(".x{out}"), fty);
                            pushed.push(*out);
                        }
                    }
                    let body = self.tx(&arm.body, own, exit)?;
                    for l in pushed {
                        self.binders.remove(&l);
                    }
                    self.restore(&snap);
                    self.uni = saved_uni;
                    new_arms.push(CoreArm { steps: arm.steps.clone(), binds: arm.binds.clone(), body, span: arm.span });
                }
                if exit {
                    self.consume_exits();
                }
                Ok(CoreExpr::Match { scrut: *scrut, arms: new_arms, ty: ty.clone(), span: *span })
            }
            // -- calls -------------------------------------------------------------
            CoreExpr::App { callee, args, tail, ty, span } => {
                self.tx_app(callee, args, *tail, ty, *span, exit)
            }
            CoreExpr::Assign { global, value, ty, span } => {
                self.tx_assign(*global, value, ty, *span, exit)
            }
            // -- pure-operator children --------------------------------------------
            CoreExpr::Bin { op, ty, lhs, rhs, span } => {
                let l = self.tx(lhs, false, false)?;
                let r = self.tx(rhs, false, false)?;
                let node = CoreExpr::Bin { op: *op, ty: ty.clone(), lhs: Box::new(l), rhs: Box::new(r), span: *span };
                if exit {
                    self.exit_wrap(node, *span)
                } else {
                    Ok(node)
                }
            }
            CoreExpr::ShortCircuit { op, lhs, rhs, ty, span } => {
                let l = self.tx(lhs, false, false)?;
                // The RHS runs only when the LHS does not determine the
                // result: not universal (no moves inside it).
                let saved_uni = std::mem::replace(&mut self.uni, false);
                let r = self.tx(rhs, false, false)?;
                self.uni = saved_uni;
                let node = CoreExpr::ShortCircuit {
                    op: *op,
                    lhs: Box::new(l),
                    rhs: Box::new(r),
                    ty: ty.clone(),
                    span: *span,
                };
                if exit {
                    self.exit_wrap(node, *span)
                } else {
                    Ok(node)
                }
            }
            CoreExpr::Eq { cmp_ty, negated, lhs, rhs, ty, span } => {
                // Validate + record the structural equality plan (the table's
                // order = this transform's visit order).
                let plan = eq_plan(cmp_ty, &self.prog, &mut Vec::new())
                    .map_err(|e| CoreError::new(*span, e.msg))?;
                if matches!(plan, EqPlan::Impossible) {
                    return Err(CoreError::new(*span, "internal: equality on a function/file type reached the RC pass"));
                }
                self.eq_plans.push(plan);
                let l = self.tx(lhs, false, false)?;
                let r = self.tx(rhs, false, false)?;
                let node = CoreExpr::Eq {
                    cmp_ty: cmp_ty.clone(),
                    negated: *negated,
                    lhs: Box::new(l),
                    rhs: Box::new(r),
                    ty: ty.clone(),
                    span: *span,
                };
                if exit {
                    self.exit_wrap(node, *span)
                } else {
                    Ok(node)
                }
            }
            CoreExpr::Ord { op, domain, lhs, rhs, ty, span } => {
                // Ordering domains are concrete (int/char/string — §3.1): M4
                // emits the direct comparison / unsigned-byte lexicographic
                // loop per domain. The node carries the domain — no plan
                // table is needed (ADT/tuple ordering is a static error
                // upstream).
                let _ = domain;
                let l = self.tx(lhs, false, false)?;
                let r = self.tx(rhs, false, false)?;
                let node = CoreExpr::Ord {
                    op: *op,
                    domain: domain.clone(),
                    lhs: Box::new(l),
                    rhs: Box::new(r),
                    ty: ty.clone(),
                    span: *span,
                };
                if exit {
                    self.exit_wrap(node, *span)
                } else {
                    Ok(node)
                }
            }
            CoreExpr::Convert { from, to, value, ty, span } => {
                let v = self.tx(value, false, false)?;
                let node = CoreExpr::Convert { from: *from, to: *to, value: Box::new(v), ty: ty.clone(), span: *span };
                if exit {
                    self.exit_wrap(node, *span)
                } else {
                    Ok(node)
                }
            }
            CoreExpr::Not { value, ty, span } => {
                let v = self.tx(value, false, false)?;
                let node = CoreExpr::Not { value: Box::new(v), ty: ty.clone(), span: *span };
                if exit {
                    self.exit_wrap(node, *span)
                } else {
                    Ok(node)
                }
            }
            CoreExpr::Neg { ty, value, span } => {
                let v = self.tx(value, false, false)?;
                let node = CoreExpr::Neg { ty: ty.clone(), value: Box::new(v), span: *span };
                if exit {
                    self.exit_wrap(node, *span)
                } else {
                    Ok(node)
                }
            }
            // -- ownership-taking field lists ---------------------------------------
            CoreExpr::CtorConstruct { adt, tag, fields, ty, span } => {
                // Chain fast path (F4): right-nested constructor chains — the
                // shape a flat list literal lowers to — transform ITERATIVELY
                // (mirrors `crate::closure`): recursion depth is O(1) in the
                // chain length. Every chain link sits at FIELD position (own,
                // non-exit); this node's own exit handling applies once to the
                // assembled chain.
                if let Some(levels) = crate::core::ctor_chain_spine(e) {
                    let (last_node, last_pos) = *levels.last().expect("non-empty spine");
                    let inner = match last_node {
                        CoreExpr::CtorConstruct { fields, .. } => &fields[last_pos],
                        _ => unreachable!("spine links are constructors"),
                    };
                    let mut acc = Some(self.tx(inner, true, false)?);
                    for &(node, pos) in levels.iter().rev() {
                        if let CoreExpr::CtorConstruct { adt, tag, fields, ty, span } = node {
                            // The folded child is consumed exactly once — at
                            // the chain link. `take(pos)` / `skip(pos + 1)`
                            // exclude the link from both ordinary slices (a
                            // plain `split_at` on either side would leave the
                            // link in one of them and re-transform the whole
                            // sub-chain there — exponential).
                            let chain = acc.take().expect("every level consumes the fold");
                            let mut fs: Vec<CoreExpr> = Vec::with_capacity(fields.len());
                            for f in fields.iter().take(pos) {
                                let ft = self.tx(f, true, false)?;
                                let fspan = ft.span();
                                fs.push(self.tx_own_expr(ft, fspan));
                            }
                            fs.push(chain);
                            for f in fields.iter().skip(pos + 1) {
                                let ft = self.tx(f, true, false)?;
                                let fspan = ft.span();
                                fs.push(self.tx_own_expr(ft, fspan));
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
                    let acc = acc.expect("non-empty spine");
                    if exit {
                        return self.exit_wrap(acc, *span);
                    }
                    return Ok(acc);
                }
                let fs = self.tx_own_fields(fields)?;
                let node = CoreExpr::CtorConstruct { adt: *adt, tag: *tag, fields: fs, ty: ty.clone(), span: *span };
                if exit {
                    self.exit_wrap(node, *span)
                } else {
                    Ok(node)
                }
            }
            CoreExpr::TupleConstruct { fields, ty, span } => {
                let fs = self.tx_own_fields(fields)?;
                let node = CoreExpr::TupleConstruct { fields: fs, ty: ty.clone(), span: *span };
                if exit {
                    self.exit_wrap(node, *span)
                } else {
                    Ok(node)
                }
            }
            CoreExpr::ClosureConstruct { code, captures, ty, span } => {
                // Captures are owned by the record (retained/moved here —
                // brief §3.3); the record's destructor plan releases them.
                let mut cs = Vec::with_capacity(captures.len());
                for c in captures {
                    let ct = self.tx(c, true, false)?;
                    let span2 = ct.span();
                    cs.push(self.tx_own_expr(ct, span2));
                }
                let node = CoreExpr::ClosureConstruct { code: *code, captures: cs, ty: ty.clone(), span: *span };
                if exit {
                    self.exit_wrap(node, *span)
                } else {
                    Ok(node)
                }
            }
            // -- leaves ---------------------------------------------------------------
            CoreExpr::Var { local, name, ty, span } => {
                let v = self.tx_var(*local, name, ty, *span, own);
                if exit {
                    self.exit_wrap(v, *span)
                } else {
                    Ok(v)
                }
            }
            CoreExpr::GlobalRead { global, ty, span } => {
                // A heap-typed read in an owning position yields an owned copy
                // (the cell keeps its permanent reference); a pure position
                // borrows (the cell's reference keeps the block alive).
                let gty = self.prog.global_at(*global).ty.clone();
                let read = CoreExpr::GlobalRead { global: *global, ty: ty.clone(), span: *span };
                let v = if own && needs_rc(&gty) {
                    CoreExpr::Retain { value: Box::new(read), ty: ty.clone(), span: *span }
                } else {
                    read
                };
                if exit {
                    self.exit_wrap(v, *span)
                } else {
                    Ok(v)
                }
            }
            CoreExpr::Project { target, kind, ty, span } => {
                self.note_read(*target);
                let p = CoreExpr::Project { target: *target, kind: kind.clone(), ty: ty.clone(), span: *span };
                let v = if own { self.tx_own_expr(p, *span) } else { p };
                if exit {
                    self.exit_wrap(v, *span)
                } else {
                    Ok(v)
                }
            }
            CoreExpr::Str { static_id, ty, span } => {
                let node = CoreExpr::Str { static_id: *static_id, ty: ty.clone(), span: *span };
                let v = if own { self.tx_own_expr(node, *span) } else { node };
                if exit {
                    self.exit_wrap(v, *span)
                } else {
                    Ok(v)
                }
            }
            CoreExpr::CtorNullary { adt, tag, ty, span } => {
                let node = CoreExpr::CtorNullary { adt: *adt, tag: *tag, ty: ty.clone(), span: *span };
                let v = if own { self.tx_own_expr(node, *span) } else { node };
                if exit {
                    self.exit_wrap(v, *span)
                } else {
                    Ok(v)
                }
            }
            CoreExpr::Unit { .. } | CoreExpr::Int { .. } | CoreExpr::Char { .. } | CoreExpr::Bool { .. } => {
                // Non-heap immediates: no RC anywhere.
                let node = e.clone();
                if exit {
                    self.exit_wrap(node, e.span())
                } else {
                    Ok(node)
                }
            }
            other => Err(CoreError::new(
                other.span(),
                "internal: the RC pass saw a node it must not see (un-lifted lambda / raw function reference / nested RC op)",
            )),
        }
    }

    fn tx_own_fields(&mut self, fields: &[CoreExpr]) -> Result<Vec<CoreExpr>, CoreError> {
        let mut out = Vec::with_capacity(fields.len());
        for f in fields {
            let ft = self.tx(f, true, false)?;
            let span = ft.span();
            out.push(self.tx_own_expr(ft, span));
        }
        Ok(out)
    }

    /// Wrap a region-result value with the owed releases: evaluate `v` into a
    /// fresh temp, release the dying binders, then yield the temp (ownership
    /// transfers outward through it).
    fn exit_wrap(&mut self, v: CoreExpr, span: Span) -> Result<CoreExpr, CoreError> {
        let exits = self.exits.clone();
        let Some(rel) = self.take_releases(&exits) else { return Ok(v) };
        let t = self.fresh_temp();
        let ty = v.ty().clone();
        Ok(CoreExpr::Let {
            local: t,
            name: format!("_x{t}"),
            value: Box::new(v),
            body: Box::new(CoreExpr::Sequence {
                lhs: Box::new(rel),
                rhs: Box::new(CoreExpr::Var { local: t, name: format!("_x{t}"), ty: ty.clone(), span }),
                ty: ty.clone(),
                span,
            }),
            ty,
            span,
        })
    }

    /// Assignment: the fixed §3.3 order for heap-typed globals — evaluate the
    /// RHS to an owned value (into a temp), release the old cell value, store
    /// the new. Scalar globals keep the plain node (value-then-store is the
    /// whole order there).
    fn tx_assign(
        &mut self,
        global: GlobalId,
        value: &CoreExpr,
        _ty: &CoreType,
        span: Span,
        exit: bool,
    ) -> Result<CoreExpr, CoreError> {
        let gty = self.prog.global_at(global).ty.clone();
        let mut v = self.tx(value, true, false)?;
        let span_v = v.span();
        v = self.tx_own_expr(v, span_v);
        let result = if needs_rc(&gty) {
            let t = self.fresh_temp();
            let store = CoreExpr::Assign {
                global,
                value: Box::new(CoreExpr::Var { local: t, name: format!("_s{t}"), ty: gty.clone(), span }),
                ty: CoreType::Unit,
                span,
            };
            let release_old = CoreExpr::Release {
                value: Box::new(CoreExpr::GlobalRead { global, ty: gty.clone(), span }),
                ty: CoreType::Unit,
                span,
            };
            let seq = CoreExpr::Sequence {
                lhs: Box::new(release_old),
                rhs: Box::new(store),
                ty: CoreType::Unit,
                span,
            };
            CoreExpr::Let {
                local: t,
                name: format!("_s{t}"),
                value: Box::new(v),
                body: Box::new(seq),
                ty: CoreType::Unit,
                span,
            }
        } else {
            CoreExpr::Assign { global, value: Box::new(v), ty: CoreType::Unit, span }
        };
        if exit {
            self.exit_wrap(result, span)
        } else {
            Ok(result)
        }
    }

    /// M5.2 (brief §3.4 ownership rule): does this callee's runtime routine
    /// BORROW its heap arguments instead of consuming them? The hand-written
    /// runtime helpers never release their arguments: the `raw` namespace
    /// members and the `__ml8_*` internal primitives. Every other direct
    /// target consumes per the standard discipline — compiled stdlib/user
    /// functions (`CoreCallee::Func`: parameters are owned by the callee and
    /// released at its exit), extern wrappers (`CoreCallee::Extern`: scalar-only
    /// types, M2 — no heap argument can exist), computed function values
    /// (`CoreCallee::Value`: always compiled code), and the standalone-path
    /// namespace imports (a `CoreCallee::Builtin` with another namespace: an
    /// external object provides the target and owns its contract — the
    /// consuming semantics stand). Flat conversions never reach a call node
    /// (they are `CoreExpr::Convert`, scalar endpoints — no RC anywhere).
    fn callee_borrows_args(&self, callee: &CoreCallee) -> bool {
        match callee {
            CoreCallee::Builtin { builtin } => {
                let b = &self.prog.builtins[*builtin as usize];
                b.primitive || b.ns.as_deref() == Some("raw")
            }
            _ => false,
        }
    }

    /// M5.2: rewrite the argument list of a non-consuming call for the borrow
    /// discipline. Every FRESH owned heap argument ([`fresh_heap_arg`]) slot
    /// becomes a read of a synthesized temp (source order); every other slot —
    /// an existing-owner read or a scalar — stays inline unchanged. Returns
    /// `(new_args, temps)`: the caller binds the `temps` around the call with
    /// real `Let` nodes routed back through [`Self::tx`], so each temp gets the
    /// standard let discipline (owning binder, region-tail release,
    /// exclusive-branch bookkeeping) and the block outlives the call.
    fn split_fresh_args(&mut self, args: &[CoreExpr], span: Span) -> (Vec<CoreExpr>, Vec<(LocalId, CoreExpr)>) {
        let mut temps: Vec<(LocalId, CoreExpr)> = vec![];
        let mut new_args: Vec<CoreExpr> = Vec::with_capacity(args.len());
        for a in args {
            if fresh_heap_arg(a) {
                let t = self.fresh_temp();
                let aty = a.ty().clone();
                temps.push((t, a.clone()));
                new_args.push(CoreExpr::Var { local: t, name: format!("_a{t}"), ty: aty, span });
            } else {
                new_args.push(a.clone());
            }
        }
        (new_args, temps)
    }

    /// M5.2 — the fresh-argument spine shape at a let binding's value, found
    /// BY REFERENCE (nothing is cloned while detecting). See [`FreshSpine`]
    /// and [`Self::tx_let_fresh_spine`].
    ///
    /// Detect the spine shape: the value is a non-empty Let spine whose
    /// innermost node is a NON-CONSUMING call ([`Self::callee_borrows_args`])
    /// that reads at least one spine temp's heap value as an argument (the
    /// fresh/temp class the borrow discipline governs — a scalar-only call or
    /// a consuming callee has no lifetime question and takes the untouched
    /// path). Detection borrows only; the fire path transforms by reference.
    fn detect_fresh_spine<'a>(&self, value: &'a CoreExpr) -> Option<FreshSpine<'a>> {
        let mut temps: Vec<(&LocalId, &str, &CoreExpr, &Span)> = vec![];
        let mut inner = value;
        while let CoreExpr::Let { local: sl, name: sn, value: sv, body: sb, span: ss, .. } = inner {
            temps.push((sl, sn, sv, ss));
            inner = &**sb;
        }
        if temps.is_empty() {
            return None;
        }
        let app = match inner {
            CoreExpr::App { callee, .. } if self.callee_borrows_args(callee) => inner,
            _ => return None,
        };
        let feeds = match app {
            CoreExpr::App { args, .. } => args.iter().any(|a| match a {
                CoreExpr::Var { local: al, ty: aty, .. } | CoreExpr::Project { target: al, ty: aty, .. } => {
                    needs_rc(aty) && temps.iter().any(|(tl, _, _, _)| **tl == *al)
                }
                _ => false,
            }),
            _ => false,
        };
        if !feeds {
            return None;
        }
        Some(FreshSpine { temps, app })
    }

    /// M5.2 lifetime strengthening — the fire path for [`Self::detect_fresh_spine`].
    ///
    /// Binds the spine temps around the WHOLE binding, mirroring the Let
    /// case's own discipline, and rebuilds the output nodes from the
    /// transformed pieces — every input piece is transformed exactly once,
    /// BY REFERENCE (`tx` takes `&CoreExpr`), so no deep clone ever happens
    /// and F4 chain-depth bodies stay iterative:
    ///
    /// 1. each spine value transforms in own position (as a Let value would);
    ///    heap-typed ones register an owning binder + exits entry;
    /// 2. the call transforms (its spine-temp arguments take the BORROW path
    ///    — plain reads: the temps keep their references);
    /// 3. the binding's own value-side bookkeeping follows the Let case
    ///    (own-position transform result → binder + exits when heap-typed);
    /// 4. the body transforms with the temps AND the binding on `exits` —
    ///    exit points inside the body release them (region-exit timing);
    /// 5. after the body: the exits entries pop (LIFO), and at a non-exit
    ///    position any still-owned binder gets the standard release wrap —
    ///    the block lives until the end of the enclosing statement;
    /// 6. the output stack `Let(s1) … Let(sk) Let(binding)` is rebuilt from
    ///    the transformed values (evaluation order unchanged: spine values,
    ///    call, body).
    ///
    /// The address a non-consuming call returns is a BORROW: the caller must
    /// keep the buffer alive while using it past the binding's scope (brief
    /// §3.4 — the runtime cannot check this; `raw` is the unchecked boundary).
    // Deliberate: the fire path rebuilds the source Let node from its
    // transformed pieces, so every parameter is one distinct piece of that
    // node (binder identity, value type, body, span) or of the recursion
    // context (`own`/`exit` drive the region-exit timing), plus the detected
    // spine; a params struct would only relocate data the Let arm already
    // holds in scope (M5.2 contract).
    #[allow(clippy::too_many_arguments)]
    fn tx_let_fresh_spine(
        &mut self,
        spine: &FreshSpine,
        local: &LocalId,
        name: &str,
        body: &CoreExpr,
        ty: &CoreType,
        span: Span,
        own: bool,
        exit: bool,
    ) -> Result<CoreExpr, CoreError> {
        // 1. The spine temps, in source order (mirrors the Let case's value
        //    handling + binder registration). Only heap-typed temps register
        //    (a scalar temp is a plain binding — no binder, no exits entry).
        let mut spine_values: Vec<CoreExpr> = Vec::with_capacity(spine.temps.len());
        let mut spine_exits: Vec<LocalId> = vec![];
        let mut dying: Vec<LocalId> = vec![];
        for &(sl, _sn, sv, _ss) in &spine.temps {
            let vi = self.tx(sv, true, false)?;
            let span_v = sv.span();
            let vi = self.tx_own_expr(vi, span_v);
            if needs_rc(vi.ty()) {
                self.push_binder(*sl, true, _sn, vi.ty());
                self.exits.push(*sl);
                spine_exits.push(*sl);
                dying.push(*sl);
            }
            spine_values.push(vi);
        }
        // 2. The call (the binding's new value): own position, never exit —
        //    exactly how the Let case transforms its value.
        let mut app = self.tx(spine.app, true, false)?;
        let span_app = spine.app.span();
        app = self.tx_own_expr(app, span_app);
        // 3. The binding's own binder bookkeeping (Let case, verbatim shape).
        let heap = needs_rc(app.ty());
        if heap {
            self.push_binder(*local, true, name, app.ty());
            self.exits.push(*local);
            dying.push(*local);
        }
        // 4. The body — the spine temps AND the binding ride `exits` through
        //    it, so every exit point inside releases them (region-exit
        //    timing) while plain evaluations see live buffers.
        let mut b = self.tx(body, own, exit)?;
        // 5. Pop LIFO — exactly the entries this flow pushed (the binding
        //    first, then the heap-typed spine temps in reverse; scalar temps
        //    never pushed), then the non-exit release wrap: the standard "dies
        //    when the body completes" timing for every still-owned binder of
        //    this node.
        if heap {
            self.exits.pop();
        }
        for &l in spine_exits.iter().rev() {
            let popped = self.exits.pop();
            debug_assert_eq!(popped, Some(l), "spine exits must pop LIFO");
        }
        if !exit {
            // Binder-map asymmetry vs the plain Let case (reviewer INFO I1,
            // recorded harmless — comment only, no behavioural change): the
            // plain Let path REMOVES the local from `binders` after building
            // its release wrap; `take_releases` here only flips owned=false
            // and leaves the (now unowned) entry in the map. Harmless
            // because local ids are unique (no shadowing), `is_owned` reads
            // false for the stale entry, and nothing downstream re-owns it —
            // the leftover entry is inert.
            if let Some(rel) = self.take_releases(&dying) {
                let t = self.fresh_temp();
                let ty_wrap = ty.clone();
                let ty_var = ty.clone();
                b = CoreExpr::Let {
                    local: t,
                    name: format!("_x{t}"),
                    value: Box::new(b),
                    body: Box::new(CoreExpr::Sequence {
                        lhs: Box::new(rel),
                        rhs: Box::new(CoreExpr::Var { local: t, name: format!("_x{t}"), ty: ty_var, span }),
                        ty: ty_wrap.clone(),
                        span,
                    }),
                    ty: ty_wrap,
                    span,
                };
            }
        }
        // 6. Rebuild the output stack from the transformed pieces.
        let mut acc = CoreExpr::Let {
            local: *local,
            name: name.to_string(),
            value: Box::new(app),
            body: Box::new(b),
            ty: ty.clone(),
            span,
        };
        for ((sl, sn, _sv, ss), vi) in spine.temps.iter().zip(spine_values).rev() {
            acc = CoreExpr::Let {
                local: **sl,
                name: (*sn).to_string(),
                value: Box::new(vi),
                body: Box::new(acc),
                // Let.ty = the let expression's type = its body's type; the
                // whole stack shares the original binding's type (the same
                // stamping mono's own `wrap_lets` applies).
                ty: ty.clone(),
                span: **ss,
            };
        }
        Ok(acc)
    }

    /// Application: argument transformation, env-cell ownership, and the
    /// tail-call pre-jump protocol for marked calls.
    fn tx_app(
        &mut self,
        callee: &CoreCallee,
        args: &[CoreExpr],
        tail: TailMark,
        ty: &CoreType,
        span: Span,
        exit: bool,
    ) -> Result<CoreExpr, CoreError> {
        let is_tail = tail != TailMark::NonTail;
        // M5.2: a non-consuming callee borrows its heap arguments. A FRESH
        // owned value in an argument position would evaporate (the callee
        // never releases it), so bind it to a synthesized temp through the
        // standard let discipline: rewrite the call, wrap it in the temps'
        // `Let`s and recurse — the Let case then owns the binder, its
        // region-tail release and the exclusive-branch bookkeeping. The
        // recursive call sees only temp reads (never fresh again), so this
        // terminates.
        if self.callee_borrows_args(callee) && args.iter().any(fresh_heap_arg) {
            let (new_args, hoists) = self.split_fresh_args(args, span);
            let mut acc = CoreExpr::App {
                callee: callee.clone(),
                args: new_args,
                tail,
                ty: ty.clone(),
                span,
            };
            for (t, v) in hoists.into_iter().rev() {
                acc = CoreExpr::Let {
                    local: t,
                    name: format!("_a{t}"),
                    value: Box::new(v),
                    body: Box::new(acc),
                    // Let.ty is the LET expression's type = its body's type:
                    // every synthesized temp lets the call through unchanged.
                    ty: ty.clone(),
                    span,
                };
            }
            return self.tx(&acc, true, exit);
        }
        let borrow = self.callee_borrows_args(callee);
        // Arguments: own position, never tail, evaluation order preserved.
        // Under `borrow` a heap-typed argument is an existing-owner read (the
        // fresh shapes were hoisted above): the own-position discipline is
        // suppressed so the read stays PLAIN — no move (which would
        // evaporate the owner's release into a callee that never releases)
        // and no retain (which would orphan +1 the same way). The owner keeps
        // its reference and releases at its normal scope exit. Scalars take
        // the unchanged path (no RC exists at scalar types).
        let mut arg_exprs = Vec::with_capacity(args.len());
        let mut temps: Vec<(LocalId, CoreExpr)> = vec![];
        for a in args {
            let heap_borrow = borrow && needs_rc(a.ty());
            let mut at = self.tx(a, !heap_borrow, false)?;
            if !heap_borrow {
                let span_a = a.span();
                at = self.tx_own_expr(at, span_a);
            }
            if is_tail && !matches!(at, CoreExpr::Move { .. }) && contains_dangerous_read(&at) {
                // A read the pre-jump releases could invalidate (a heap
                // binder's cell, or any read through a block): temp it so the
                // read/retain lands before the releases (the temp moves into
                // the call by convention). A `Move{Var}` stays inline — the
                // binder is consumed and never released.
                let t = self.fresh_temp();
                temps.push((t, at));
                let aty = a.ty().clone();
                arg_exprs.push(CoreExpr::Var { local: t, name: format!("_a{t}"), ty: aty, span });
            } else {
                arg_exprs.push(at);
            }
        }
        // Env cell: the hidden parameter takes an owned reference (the callee
        // owns it per the closure ABI).
        let mut env_temp: Option<(LocalId, CoreExpr)> = None;
        let mut callee_final = callee.clone();
        if let CoreCallee::Value { local } = callee {
            let l = *local;
            let (name, lty) = match self.binders.get(&l) {
                Some(b) => (b.name.clone(), b.ty.clone()),
                None => (format!("_f{l}"), CoreType::Fun(std::sync::Arc::new(crate::core::CoreFunNode {
                    arg: CoreType::Unit,
                    res: CoreType::Unit,
                }))),
            };
            self.note_read(l);
            let last = self.uses.get(&l).copied().unwrap_or(0) == 0;
            if needs_rc(&lty) {
                if self.is_owned(l) && last && self.uni {
                    // Move into the env cell: the obligation is consumed; M4
                    // passes the local's cell (static convention, no op).
                    self.set_owned(l, false);
                } else {
                    // Retain through a temp so the copy lands before any
                    // interleaved release (and exists as a cell for the env).
                    let t = self.fresh_temp();
                    env_temp = Some((
                        t,
                        CoreExpr::Retain {
                            value: Box::new(CoreExpr::Var { local: l, name: name.clone(), ty: lty.clone(), span }),
                            ty: lty.clone(),
                            span,
                        },
                    ));
                    callee_final = CoreCallee::Value { local: t };
                }
            }
        }
        let app_ty = ty.clone();
        let mut acc = CoreExpr::App { callee: callee_final, args: arg_exprs, tail, ty: app_ty, span };
        if is_tail {
            // Pre-jump protocol: release every owning binder dying here.
            let exits = self.exits.clone();
            if let Some(rel) = self.take_releases(&exits) {
                let app_ty = acc.ty().clone();
                acc = CoreExpr::Sequence { lhs: Box::new(rel), rhs: Box::new(acc), ty: app_ty, span };
            }
        }
        if let Some((t, v)) = env_temp {
            let app_ty = acc.ty().clone();
            acc = CoreExpr::Let {
                local: t,
                name: format!("_e{t}"),
                value: Box::new(v),
                body: Box::new(acc),
                ty: app_ty,
                span,
            };
        }
        for (t, v) in temps.into_iter().rev() {
            let app_ty = acc.ty().clone();
            acc = CoreExpr::Let {
                local: t,
                name: format!("_a{t}"),
                value: Box::new(v),
                body: Box::new(acc),
                ty: app_ty,
                span,
            };
        }
        if !is_tail && exit {
            // A non-marked call at a region-result position (defensive: the
            // closure pass marks every tail-position call) still owes the
            // region's releases.
            return self.exit_wrap(acc, span);
        }
        Ok(acc)
    }
}

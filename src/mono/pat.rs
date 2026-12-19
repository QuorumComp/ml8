use crate::core::{CoreBind, CoreError, CoreExpr, CoreProject, CoreStep, LocalId};
use crate::infer::{TypedPat, TPat};

use super::MonoCtx;
use super::env::{LowerEnv, PendingLet, SlotInfo};
use super::expr::pat_span;

impl<'p> MonoCtx<'p> {
    /// Destructure an irrefutable parameter pattern into entry lets + env
    /// bindings (module docs: M2 guarantees parameter patterns are
    /// irrefutable, so constructor patterns need field extraction only — no
    /// tag test).
    pub(super) fn destructure_param(
        &mut self,
        pat: &TypedPat,
        value: LocalId,
        env: &mut LowerEnv,
        lets: &mut Vec<PendingLet>,
    ) -> Result<(), CoreError> {
        let span = pat_span(pat);
        match &pat.node {
            TPat::Wild(_) | TPat::Unit(_) => Ok(()),
            TPat::Var { name, slot, .. } => {
                env.bind(*slot, SlotInfo::Mono { local: value, name: name.clone() });
                Ok(())
            }
            TPat::As { pat: inner, name, slot, .. } => {
                self.destructure_param(inner, value, env, lets)?;
                env.bind(*slot, SlotInfo::Mono { local: value, name: name.clone() });
                Ok(())
            }
            TPat::Annotated { pat: inner, .. } => self.destructure_param(inner, value, env, lets),
            TPat::Tuple { items, .. } => {
                for (i, it) in items.iter().enumerate() {
                    let out = self.fresh_local("");
                    let ity = self.conv_top(&it.ty, pat_span(it))?;
                    lets.push(PendingLet {
                        local: out,
                        name: format!(".{i}"),
                        value: CoreExpr::Project {
                            target: value,
                            kind: CoreProject::TupleField { index: i },
                            ty: ity,
                            span,
                        },
                        span,
                    });
                    self.destructure_param(it, out, env, lets)?;
                }
                Ok(())
            }
            TPat::Ctor { ctor, args, .. } => {
                let ct = self.conv_top(&pat.ty, span)?;
                let (inst, tag) = self.core_ctor_inst_tag(&ct, ctor, span)?;
                for (i, a) in args.iter().enumerate() {
                    let out = self.fresh_local("");
                    let aty = self.conv_top(&a.ty, pat_span(a))?;
                    lets.push(PendingLet {
                        local: out,
                        name: format!(".{i}"),
                        value: CoreExpr::Project {
                            target: value,
                            kind: CoreProject::CtorField { adt: inst, tag, index: i },
                            ty: aty,
                            span,
                        },
                        span,
                    });
                    self.destructure_param(a, out, env, lets)?;
                }
                Ok(())
            }
            TPat::LitInt { .. }
            | TPat::Char { .. }
            | TPat::Str { .. }
            | TPat::Bool { .. }
            | TPat::List { .. }
            | TPat::Cons { .. } => Err(CoreError::new(
                span,
                "internal: refutable pattern in parameter position — M2 should have rejected it",
            )),
        }
    }

    /// Lower one match-arm pattern into explicit steps + bindings against the
    /// scrutinee temp (the [`crate::core`] match contract: tag/field tests and
    /// extractions M4 lowers without type information).
    pub(super) fn lower_pat_steps(
        &mut self,
        pat: &TypedPat,
        value: LocalId,
        env: &mut LowerEnv,
        steps: &mut Vec<CoreStep>,
        binds: &mut Vec<CoreBind>,
    ) -> Result<(), CoreError> {
        let span = pat_span(pat);
        match &pat.node {
            TPat::Wild(_) | TPat::Unit(_) => Ok(()),
            TPat::Var { name, slot, .. } => {
                env.bind(*slot, SlotInfo::Mono { local: value, name: name.clone() });
                let ty = self.conv_top(&pat.ty, span)?;
                binds.push(CoreBind { name: name.clone(), local: value, ty, span });
                Ok(())
            }
            TPat::LitInt { value: lit, .. } => {
                let ct = self.conv_top(&pat.ty, span)?;
                let ity = ct.as_int().ok_or_else(|| {
                    CoreError::new(span, "internal: integer literal pattern on a non-integer")
                })?;
                steps.push(CoreStep::TestIntEq { value, ty: ity, lit: *lit, span });
                Ok(())
            }
            TPat::Char { value: v, .. } => {
                steps.push(CoreStep::TestCharEq { value, lit: *v, span });
                Ok(())
            }
            TPat::Bool { value: v, .. } => {
                steps.push(CoreStep::TestBoolEq { value, lit: *v, span });
                Ok(())
            }
            TPat::Str { value: bytes, .. } => {
                if bytes.len() > u16::MAX as usize {
                    return Err(CoreError::new(span, "string pattern too long"));
                }
                let sid = self.ensure_str_static(bytes)?;
                steps.push(CoreStep::TestStrEq { value, static_id: sid, len: bytes.len() as u16, span });
                Ok(())
            }
            TPat::Ctor { ctor, args, .. } => {
                let ct = self.conv_top(&pat.ty, span)?;
                let (inst, tag) = self.core_ctor_inst_tag(&ct, ctor, span)?;
                steps.push(CoreStep::TestTag { value, adt: inst, tag, span });
                for (i, a) in args.iter().enumerate() {
                    let out = self.fresh_local("");
                    let aty = self.conv_top(&a.ty, pat_span(a))?;
                    steps.push(CoreStep::ExtractCtorField {
                        out,
                        value,
                        adt: inst,
                        tag,
                        index: i,
                        ty: aty,
                        span,
                    });
                    self.lower_pat_steps(a, out, env, steps, binds)?;
                }
                Ok(())
            }
            TPat::Tuple { items, .. } => {
                for (i, it) in items.iter().enumerate() {
                    let out = self.fresh_local("");
                    let ity = self.conv_top(&it.ty, pat_span(it))?;
                    steps.push(CoreStep::ExtractTupleField { out, value, index: i, ty: ity, span });
                    self.lower_pat_steps(it, out, env, steps, binds)?;
                }
                Ok(())
            }
            TPat::List { items, .. } => {
                let ct = self.conv_top(&pat.ty, span)?;
                let inst = self.list_inst_of(&ct, span)?;
                let (nil_tag, cons_tag) = self.list_tags(inst, span)?;
                let mut cur = value;
                for it in items.iter() {
                    steps.push(CoreStep::TestTag { value: cur, adt: inst, tag: cons_tag, span });
                    let head = self.fresh_local("");
                    let hty = self.conv_top(&it.ty, pat_span(it))?;
                    steps.push(CoreStep::ExtractCtorField {
                        out: head,
                        value: cur,
                        adt: inst,
                        tag: cons_tag,
                        index: 0,
                        ty: hty,
                        span,
                    });
                    self.lower_pat_steps(it, head, env, steps, binds)?;
                    let tail = self.fresh_local("");
                    steps.push(CoreStep::ExtractCtorField {
                        out: tail,
                        value: cur,
                        adt: inst,
                        tag: cons_tag,
                        index: 1,
                        ty: ct.clone(),
                        span,
                    });
                    cur = tail;
                }
                steps.push(CoreStep::TestTag { value: cur, adt: inst, tag: nil_tag, span });
                Ok(())
            }
            TPat::Cons { head, tail, .. } => {
                let ct = self.conv_top(&pat.ty, span)?;
                let inst = self.list_inst_of(&ct, span)?;
                let (_, cons_tag) = self.list_tags(inst, span)?;
                steps.push(CoreStep::TestTag { value, adt: inst, tag: cons_tag, span });
                let h = self.fresh_local("");
                let hty = self.conv_top(&head.ty, pat_span(head))?;
                steps.push(CoreStep::ExtractCtorField {
                    out: h,
                    value,
                    adt: inst,
                    tag: cons_tag,
                    index: 0,
                    ty: hty,
                    span,
                });
                self.lower_pat_steps(head, h, env, steps, binds)?;
                let t = self.fresh_local("");
                steps.push(CoreStep::ExtractCtorField {
                    out: t,
                    value,
                    adt: inst,
                    tag: cons_tag,
                    index: 1,
                    ty: ct.clone(),
                    span,
                });
                self.lower_pat_steps(tail, t, env, steps, binds)?;
                Ok(())
            }
            TPat::As { pat: inner, name, slot, .. } => {
                self.lower_pat_steps(inner, value, env, steps, binds)?;
                env.bind(*slot, SlotInfo::Mono { local: value, name: name.clone() });
                let ty = self.conv_top(&pat.ty, span)?;
                binds.push(CoreBind { name: name.clone(), local: value, ty, span });
                Ok(())
            }
            TPat::Annotated { pat: inner, .. } => self.lower_pat_steps(inner, value, env, steps, binds),
        }
    }
}

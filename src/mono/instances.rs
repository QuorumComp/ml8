use std::collections::HashMap;
use std::sync::Arc;

use crate::core::{
    AdtInstId, BuiltinId, CoreAdt, CoreBuiltin, CoreError, CoreFn, CoreFnAbi, CoreFnKind,
    CoreStatic, CoreStaticData, CoreType, CtorLayout, FnId, MAX_PAYLOAD_SIZE, StaticId, TypeId,
    describe_type, esc, field_layouts, static_field_shape,
};
use crate::infer::{RefTarget, TypedBinding, TypedE, TypedExpr};
use crate::span::Span;
use crate::types::{AdtDef, CtorInfo, Scheme, SchField, UType};

use super::MonoCtx;
use super::Sigma;
use super::WorkItem;
use super::conv::peel_fun;
use super::env::{InstRef, LowerEnv, PendingLet, SlotInfo, TopInfo};
use super::expr::{expr_span, peel_annotated, synth_head_ty};
use super::function_form;
use super::mangle::{ctor_mangle, parse_conversion, prim_core};

impl<'p> MonoCtx<'p> {
    /// Lookup-or-create the instance of a top-level binding at the concrete
    /// type implied by `use_ty` (the use-site type under the current
    /// substitution). Instances are shared across call sites of the same
    /// `(definition, concrete type args)` key.
    pub(super) fn ensure_top_instance(
        &mut self,
        top_id: u32,
        use_ty: &UType,
        span: Span,
    ) -> Result<InstRef, CoreError> {
        let info = self
            .top_info[top_id as usize]
            .clone()
            .ok_or_else(|| CoreError::new(span, "internal: top-level binding without info"))?;
        let (args, sigma) = if info.scheme.quantified.is_empty() {
            (vec![], Sigma::new())
        } else {
            let mut binds: HashMap<u32, UType> = HashMap::new();
            self.match_scheme(&info.scheme.ty, use_ty, &mut binds, span, &info.name)?;
            let mut args = vec![];
            let mut sigma = Sigma::new();
            for &q in &info.scheme.quantified {
                let raw = binds
                    .get(&q)
                    .ok_or_else(|| CoreError::new(span, format!("internal: scheme variable of `{}` unmatched", info.name)))?;
                let c = {
                    let mut memo = HashMap::new();
                    self.conv_walk(raw, &mut memo, span)?
                };
                sigma.insert(q, c.clone());
                args.push(c);
            }
            self.check_instantiation(&info.scheme, &args, &info.name, span)?;
            (args, sigma)
        };
        let arg_ids: Vec<TypeId> = args.iter().map(|a| self.interner.id_of(a)).collect();
        let key = (top_id, arg_ids);
        if info.form_is_function {
            if let Some(&fid) = self.fn_by_key.get(&key) {
                return Ok(InstRef::TopFn(fid));
            }
            let inst_ty = {
                let mut memo = HashMap::new();
                self.conv_walk(use_ty, &mut memo, span)?
            };
            if !matches!(inst_ty, CoreType::Fun(_)) {
                return Err(CoreError::new(
                    span,
                    format!("internal: `{}` is function-form but its instance type is not a function", info.name),
                ));
            }
            let param_count = self.top_param_count(&info, span)?;
            let ret = peel_fun(&inst_ty, param_count, span, &info.name)?;
            let label = if args.is_empty() {
                format!("ml8_fn_{}", esc(&info.name))
            } else {
                format!("ml8_fn_{}{}", esc(&info.name), self.label_args(&args))
            };
            let fid = self.functions.len() as FnId;
            self.functions.push(CoreFn {
                id: fid,
                label,
                name: info.name.clone(),
                kind: CoreFnKind::Top { top_id },
                params: vec![],
                ret,
                body: None,
                type_args: args.clone(),
                decl_idx: info.decl_idx,
                span: info.span,
                // Placeholder: M3b (closure/arity analysis) recomputes the
                // full ABI — arity, shape, captures, saves_hl, frame padding.
                abi: CoreFnAbi::direct_placeholder(0),
            });
            self.fn_by_key.insert(key, fid);
            self.fn_sigma.insert(fid, sigma);
            self.worklist.push_back(WorkItem::FnBody(fid));
            Ok(InstRef::TopFn(fid))
        } else {
            if let Some(&gid) = self.global_by_key.get(&key) {
                return Ok(InstRef::TopValue(gid));
            }
            let inst_ty = {
                let mut memo = HashMap::new();
                self.conv_walk(use_ty, &mut memo, span)?
            };
            let gid = self.new_global(&info, inst_ty, &args, sigma);
            self.global_by_key.insert(key, gid);
            self.worklist.push_back(WorkItem::GlobalInit(gid));
            Ok(InstRef::TopValue(gid))
        }
    }

    fn top_param_count(&self, info: &TopInfo<'p>, span: Span) -> Result<usize, CoreError> {
        if let Some(b) = info.binding {
            if !b.params.is_empty() {
                return Ok(b.params.len());
            }
            if let TypedExpr::Fun { params, .. } = &b.rhs.node {
                return Ok(params.len());
            }
        }
        Err(CoreError::new(
            span,
            format!("internal: `{}` is function-form without parameters or a lambda RHS", info.name),
        ))
    }
}

// ---------------------------------------------------------------------------
// ADT instances, statics, builtins
// ---------------------------------------------------------------------------

impl<'p> MonoCtx<'p> {
    /// Register (or find) the instantiated ADT `(def, args)` with its full
    /// layout descriptor: tags in declaration order, packed fields with
    /// pointer flags/offsets, the all-nullary immediate flag, and the static
    /// `rc = 0` block labels of nullary constructors of payload types.
    pub(super) fn ensure_adt_instance(&mut self, ty: &CoreType, span: Span) -> Result<AdtInstId, CoreError> {
        let (def, args): (Arc<AdtDef>, Arc<[CoreType]>) = match ty {
            CoreType::Adt(d, a) => (d.clone(), a.clone()),
            _ => {
                return Err(CoreError::new(
                    span,
                    "internal: ensure_adt_instance on a non-ADT type",
                ))
            }
        };
        let arg_ids: Vec<TypeId> = args.iter().map(|a| self.interner.id_of(a)).collect();
        let key = (Arc::as_ptr(&def) as *const u8 as usize, arg_ids);
        if let Some(&id) = self.adt_by_key.get(&key) {
            return Ok(id);
        }
        let mangle = self.interner.mangle_of(ty);
        let label = format!("ml8_adt_{mangle}");
        let ctors_snapshot = def.ctor_list();
        if ctors_snapshot.len() > 256 {
            return Err(CoreError::new(
                span,
                format!("type `{}` has more than 256 constructors", def.name),
            ));
        }
        // All-nullary → immediate tag bytes (no heap block, no RC — brief §3.3).
        let immediate = ctors_snapshot.iter().all(|c| c.is_nullary());
        let inst = self.adts.len() as AdtInstId;
        self.adts.push(CoreAdt {
            inst,
            def_name: def.name.clone(),
            builtin: def.builtin,
            args: (*args).to_vec(),
            label,
            immediate,
            ctors: vec![],
        });
        // Registered BEFORE the field computation: recursive ADTs re-enter
        // through this record (the immediate flag is arity-derived, so it is
        // already final).
        self.adt_by_key.insert(key, inst);
        let mut layouts: Vec<CtorLayout> = Vec::with_capacity(ctors_snapshot.len());
        for (tagi, ctor) in ctors_snapshot.iter().enumerate() {
            let tag = tagi as u8;
            let mut field_tys = Vec::with_capacity(ctor.fields.len());
            for f in &ctor.fields {
                field_tys.push(self.sch_to_core(&args, f, span)?);
            }
            // Offsets are payload-relative with the tag byte at payload+0.
            let fl = field_layouts(&field_tys, &|t: &CoreType| self.field_shape_of(t), 1);
            let payload: u32 = 1u32 + fl.iter().map(|f| f.size as u32).sum::<u32>();
            if payload > MAX_PAYLOAD_SIZE {
                return Err(CoreError::new(
                    span,
                    format!(
                        "type `{}` exceeds the {MAX_PAYLOAD_SIZE}-byte block format ceiling",
                        describe_type(ty)
                    ),
                ));
            }
            let nullary = ctor.fields.is_empty();
            let static_label = if nullary && !immediate {
                let sl = format!("ml8_static_{}_{}", ctor_mangle(&ctor.name), mangle);
                self.ensure_nullary_static(inst, tag, &sl)?;
                Some(sl)
            } else {
                None
            };
            layouts.push(CtorLayout {
                tag,
                name: ctor.name.clone(),
                mangle: ctor_mangle(&ctor.name),
                nullary,
                fields: fl,
                payload_size: payload as u16,
                static_label,
            });
        }
        self.adts[inst as usize].ctors = layouts;
        Ok(inst)
    }

    fn adt_inst_of(&self, ty: &CoreType) -> Option<AdtInstId> {
        let (def, args) = match ty {
            CoreType::Adt(d, a) => (d, a),
            _ => return None,
        };
        let ids: Vec<TypeId> = args.iter().map(|a| self.interner.id_of(a)).collect();
        self.adt_by_key
            .get(&(Arc::as_ptr(def) as *const u8 as usize, ids))
            .copied()
    }

    /// `(is_pointer, size)` of one field — including ADT instances (an
    /// all-nullary/immediate ADT is one inline byte).
    fn field_shape_of(&self, ty: &CoreType) -> (bool, u16) {
        match ty {
            CoreType::Adt(_, _) => {
                let inst = self
                    .adt_inst_of(ty)
                    .expect("ADT instance registered before field layout");
                if self.adts[inst as usize].immediate {
                    (false, 1)
                } else {
                    (true, 2)
                }
            }
            other => static_field_shape(other).expect("non-ADT shapes are static"),
        }
    }

    /// Instantiate a schematic constructor-field tree under the concrete
    /// arguments (mirrors [`crate::types::instantiate_fields`], producing
    /// interned Core types and registering nested ADT instances).
    fn sch_to_core(&mut self, args: &[CoreType], f: &SchField, span: Span) -> Result<CoreType, CoreError> {
        match f {
            SchField::Slot(i) => args.get(*i as usize).cloned().ok_or_else(|| {
                CoreError::new(span, "internal: schematic slot out of range")
            }),
            SchField::Prim(p) => Ok(self.interner.intern(prim_core(*p))),
            SchField::Adt(d, subs) => {
                let mut cas = Vec::with_capacity(subs.len());
                for s in subs {
                    cas.push(self.sch_to_core(args, s, span)?);
                }
                let ct = self.interner.intern(CoreType::adt(d.clone(), cas));
                self.ensure_adt_instance(&ct, span)?;
                Ok(ct)
            }
            SchField::Tuple(items) => {
                let mut cis = Vec::with_capacity(items.len());
                for s in items {
                    cis.push(self.sch_to_core(args, s, span)?);
                }
                Ok(self.interner.intern(CoreType::tuple(cis)))
            }
            SchField::Fun(a, b) => {
                let ca = self.sch_to_core(args, a, span)?;
                let cb = self.sch_to_core(args, b, span)?;
                Ok(self.interner.intern(CoreType::fun(ca, cb)))
            }
        }
    }

    /// The (instance, tag) of a constructor against its concrete result type.
    pub(super) fn core_ctor_inst_tag(
        &self,
        ct: &CoreType,
        info: &Arc<CtorInfo>,
        span: Span,
    ) -> Result<(AdtInstId, u8), CoreError> {
        let def = match ct {
            CoreType::Adt(d, _) => d.clone(),
            _ => {
                return Err(CoreError::new(
                    span,
                    format!("internal: constructor `{}` applied to a non-ADT type", info.name),
                ))
            }
        };
        if !Arc::ptr_eq(&def, &info.adt) {
            return Err(CoreError::new(
                span,
                format!("internal: constructor `{}` type mismatch", info.name),
            ));
        }
        let inst = self
            .adt_inst_of(ct)
            .ok_or_else(|| CoreError::new(span, "internal: ADT instance not registered"))?;
        let tag = self.ctor_tag(&def, info, span)?;
        Ok((inst, tag))
    }

    fn ctor_tag(&self, def: &Arc<AdtDef>, info: &Arc<CtorInfo>, span: Span) -> Result<u8, CoreError> {
        let ctors = def.ctor_list();
        let pos = ctors
            .iter()
            .position(|c| Arc::ptr_eq(c, info))
            .ok_or_else(|| CoreError::new(span, "internal: constructor not in its ADT"))?;
        if pos > 255 {
            return Err(CoreError::new(span, "internal: too many constructors for a u8 tag"));
        }
        Ok(pos as u8)
    }

    pub(super) fn list_inst_of(&self, ty: &CoreType, span: Span) -> Result<AdtInstId, CoreError> {
        match ty {
            CoreType::Adt(_, _) => self
                .adt_inst_of(ty)
                .ok_or_else(|| CoreError::new(span, "internal: ADT instance not registered")),
            _ => Err(CoreError::new(
                span,
                "internal: list operation on a non-list type",
            )),
        }
    }

    /// The `[]`/`::` tags of a list instance (declaration order).
    pub(super) fn list_tags(&self, inst: AdtInstId, span: Span) -> Result<(u8, u8), CoreError> {
        let adt = &self.adts[inst as usize];
        let nil = adt
            .ctors
            .iter()
            .find(|c| c.name == "[]")
            .map(|c| c.tag)
            .ok_or_else(|| CoreError::new(span, "internal: list ADT without `[]`"))?;
        let cons = adt
            .ctors
            .iter()
            .find(|c| c.name == "::")
            .map(|c| c.tag)
            .ok_or_else(|| CoreError::new(span, "internal: list ADT without `::`"))?;
        Ok((nil, cons))
    }

    // -- statics ---------------------------------------------------------------

    pub(super) fn ensure_str_static(&mut self, bytes: &[u8]) -> Result<StaticId, CoreError> {
        if let Some(&id) = self.static_by_str.get(bytes) {
            return Ok(id);
        }
        let id = self.statics.len() as StaticId;
        let label = format!("ml8_str_{id}");
        self.statics
            .push(CoreStatic { id, label, data: CoreStaticData::Str(bytes.to_vec()) });
        self.static_by_str.insert(bytes.to_vec(), id);
        Ok(id)
    }

    fn ensure_nullary_static(&mut self, inst: AdtInstId, tag: u8, label: &str) -> Result<StaticId, CoreError> {
        let key = (inst, tag);
        if let Some(&id) = self.static_by_nullary.get(&key) {
            return Ok(id);
        }
        let id = self.statics.len() as StaticId;
        self.statics.push(CoreStatic {
            id,
            label: label.to_string(),
            data: CoreStaticData::NullaryBlock { adt: inst, tag },
        });
        self.static_by_nullary.insert(key, id);
        Ok(id)
    }

    // -- builtins -----------------------------------------------------------------

    pub(super) fn ensure_ns_builtin(&mut self, ns: &str, member: &str, ty: CoreType, span: Span) -> Result<BuiltinId, CoreError> {
        let label = format!("ml8_ns_{ns}_{member}");
        if let Some(&id) = self.builtin_by_label.get(&label) {
            return Ok(id);
        }
        let id = self.builtins.len() as BuiltinId;
        self.builtins.push(CoreBuiltin {
            id,
            label: label.clone(),
            ns: Some(ns.to_string()),
            member: Some(member.to_string()),
            conv: None,
            primitive: false,
            ty,
            span,
        });
        self.builtin_by_label.insert(label, id);
        Ok(id)
    }

    /// M5: a reserved `__ml8_*` internal primitive — the label IS the
    /// runtime routine's name (the emitter hands it a hand-written body).
    pub(super) fn ensure_primitive_builtin(&mut self, name: &str, ty: CoreType, span: Span) -> Result<BuiltinId, CoreError> {
        if let Some(&id) = self.builtin_by_label.get(name) {
            return Ok(id);
        }
        let id = self.builtins.len() as BuiltinId;
        self.builtins.push(CoreBuiltin {
            id,
            label: name.to_string(),
            ns: None,
            member: None,
            conv: None,
            primitive: true,
            ty,
            span,
        });
        self.builtin_by_label.insert(name.to_string(), id);
        Ok(id)
    }

    pub(super) fn ensure_conv_builtin(&mut self, name: &str, ty: CoreType, span: Span) -> Result<BuiltinId, CoreError> {
        // M5: reserved primitives share the builtin-reference path but get
        // their own runtime targets (no conversion endpoints).
        if crate::stdlib::is_primitive(name) {
            return self.ensure_primitive_builtin(name, ty, span);
        }
        let endpoints = parse_conversion(name)
            .ok_or_else(|| CoreError::new(span, format!("unknown builtin conversion `{name}`")))?;
        let label = format!("ml8_builtin_{name}");
        if let Some(&id) = self.builtin_by_label.get(&label) {
            return Ok(id);
        }
        let id = self.builtins.len() as BuiltinId;
        self.builtins.push(CoreBuiltin {
            id,
            label: label.clone(),
            ns: None,
            member: None,
            conv: Some(endpoints),
            primitive: false,
            ty,
            span,
        });
        self.builtin_by_label.insert(label, id);
        Ok(id)
    }
}

impl<'p> MonoCtx<'p> {
    /// Lookup-or-create one local instance of a polymorphic local binding at
    /// the concrete type implied by `use_ty`. Function-form instances become
    /// named records (`ml8_loc_…`, bodies lowered inline — lexical scoping
    /// means the env here is complete for them); value-form instances become
    /// hoisted temps at the binding position.
    pub(super) fn ensure_local_instance(
        &mut self,
        b: &TypedBinding,
        use_ty: &UType,
        span: Span,
        env: &mut LowerEnv,
        pending: &mut Vec<PendingLet>,
        instances: &mut HashMap<Vec<TypeId>, InstRef>,
    ) -> Result<(), CoreError> {
        let mut binds: HashMap<u32, UType> = HashMap::new();
        self.match_scheme(&b.scheme.ty, use_ty, &mut binds, span, &b.name)?;
        let mut args = vec![];
        let mut extra: Sigma = Sigma::new();
        for &q in &b.scheme.quantified {
            let raw = binds
                .get(&q)
                .ok_or_else(|| CoreError::new(span, format!("internal: scheme variable of `{}` unmatched", b.name)))?;
            let c = {
                let mut memo = HashMap::new();
                self.conv_walk(raw, &mut memo, span)?
            };
            extra.insert(q, c.clone());
            args.push(c);
        }
        self.check_instantiation(&b.scheme, &args, &b.name, span)?;
        let ids: Vec<TypeId> = args.iter().map(|a| self.interner.id_of(a)).collect();
        if instances.contains_key(&ids) {
            return Ok(());
        }
        let inst_ty = {
            let mut memo = HashMap::new();
            self.conv_walk(use_ty, &mut memo, span)?
        };
        let sigma_merged: Sigma = self
            .sigma
            .iter()
            .chain(extra.iter())
            .map(|(k, v)| (*k, v.clone()))
            .collect();
        // F2 (re-entrant registration): the initializer/body below lowers
        // under `sigma_merged`, and uses of ENCLOSING polymorphic slots inside
        // it resolve against that extended sigma — while their binding-position
        // pre-scan registered instances under the earlier sigma, so the
        // concretised types (and keys) can differ. Scan this initializer for
        // enclosing poly-slot uses now and register the instances the extended
        // sigma concretises, so lowering-time resolution finds them; the
        // `resolve_poly_instance` error stays as the backstop. Only on the
        // fresh-creation path (an existing instance was created under the very
        // same sigma: equal keys ⇒ equal concrete args ⇒ equal sigma effect).
        {
            let saved_sigma = std::mem::replace(&mut self.sigma, sigma_merged.clone());
            let r = self.prescan_outer_poly(&b.rhs, env, pending, b.slot);
            self.sigma = saved_sigma;
            r?;
        }
        if function_form(b) {
            let label = format!(
                "ml8_loc_{}_{}{}",
                self.next_loc_label,
                esc(&b.name),
                self.label_args(&args)
            );
            self.next_loc_label += 1;
            let param_count = if !b.params.is_empty() {
                b.params.len()
            } else if let TypedExpr::Fun { params, .. } = &b.rhs.node {
                params.len()
            } else {
                return Err(CoreError::new(
                    span,
                    format!("internal: `{}` is function-form without parameters or a lambda RHS", b.name),
                ));
            };
            let ret = peel_fun(&inst_ty, param_count, span, &b.name)?;
            let fid = self.functions.len() as FnId;
            self.functions.push(CoreFn {
                id: fid,
                label,
                name: b.name.clone(),
                kind: CoreFnKind::Local { slot: b.slot },
                params: vec![],
                ret,
                body: None,
                type_args: args.clone(),
                decl_idx: self.cur_decl_idx,
                span: b.span,
                // Placeholder: M3b (closure/arity analysis) recomputes the
                // full ABI — arity, shape, captures, saves_hl, frame padding.
                abi: CoreFnAbi::direct_placeholder(0),
            });
            let saved_sigma = std::mem::replace(&mut self.sigma, sigma_merged);
            let mark = env.mark();
            let lowered = if !b.params.is_empty() {
                self.lower_function_core(b.params.as_slice(), &b.rhs, &inst_ty, env, span)
            } else if let TypedExpr::Fun { params, body, .. } = &b.rhs.node {
                self.lower_function_core(params.as_slice(), body.as_ref(), &inst_ty, env, span)
            } else {
                Err(CoreError::new(
                    span,
                    format!("internal: `{}` has no function body shape", b.name),
                ))
            };
            env.rollback(mark);
            self.sigma = saved_sigma;
            let (ps, body_core, _ret) = lowered?;
            let rec = &mut self.functions[fid as usize];
            rec.params = ps;
            rec.body = Some(Box::new(body_core));
            instances.insert(ids, InstRef::LocFn(fid));
            Ok(())
        } else {
            let local = self.fresh_local(&b.name);
            let name = format!("{}#{}", b.name, instances.len());
            let init = {
                let saved_sigma = std::mem::replace(&mut self.sigma, sigma_merged);
                let r = self.lower_expr(&b.rhs, env);
                self.sigma = saved_sigma;
                r?
            };
            pending.push(PendingLet { local, name: name.clone(), value: init, span: b.span });
            instances.insert(ids, InstRef::LocValue(local));
            Ok(())
        }
    }

    /// F2 re-entrant registration: scan `e` (the initializer/body about to
    /// lower under the current `self.sigma` — the extended sigma) for uses of
    /// enclosing polymorphic slots, and register into each slot's map the
    /// instances those uses concretise under the extended sigma. Key
    /// computation is the one [`MonoCtx::instance_ids`] — the same computation
    /// [`MonoCtx::resolve_poly_instance`] performs during lowering — so
    /// resolution finds them (structural invariant: identical concrete
    /// instantiation ⇒ identical key ⇒ shared instance; different ⇒ distinct).
    /// The binding being ensured (`skip_slot`) is excluded: a self-scan is
    /// meaningless, and registrations strictly descend the binding order, so
    /// the recursion terminates.
    fn prescan_outer_poly(
        &mut self,
        e: &TypedE,
        env: &mut LowerEnv,
        pending: &mut Vec<PendingLet>,
        skip_slot: u32,
    ) -> Result<(), CoreError> {
        let slots = env.poly_slots(skip_slot);
        for (slot, scheme, name, binding) in slots {
            let mut uses = vec![];
            self.scan_expr(e, slot, &mut uses);
            if uses.is_empty() {
                continue;
            }
            // Pass 1 — what the extended sigma concretises that the map lacks.
            let mut missing: Vec<(UType, Span)> = vec![];
            for (use_ty, use_span) in &uses {
                let ids = self.instance_ids(&scheme, use_ty, *use_span, &name)?;
                let have = match env.slots.get(&slot) {
                    Some(SlotInfo::Poly { instances, .. }) => instances.contains_key(&ids),
                    _ => false,
                };
                if !have {
                    missing.push((use_ty.clone(), *use_span));
                }
            }
            if missing.is_empty() {
                continue;
            }
            // Pass 2 — create the missing instances. The map is taken out of
            // `env` so the recursive creation can borrow `env` itself; a
            // value-form instance's hoisted temp joins the current binding
            // block's pending chain (discovery order — documented; pure
            // initialisers are unaffected observationally).
            let mut map = env.take_poly_instances(slot).expect("poly slot enumerated above");
            for (use_ty, use_span) in missing {
                let ids = self.instance_ids(&scheme, &use_ty, use_span, &name)?;
                if map.contains_key(&ids) {
                    continue;
                }
                self.ensure_local_instance(&binding, &use_ty, use_span, env, pending, &mut map)?;
            }
            env.put_poly_instances(slot, map);
        }
        Ok(())
    }

    /// The instance key of a use site: the scheme's quantified variables
    /// matched against the use type, converted under the current sigma. The
    /// single computation shared by every registration path (binding-position
    /// scan, F2 prescan) and by resolution — deterministically ordered.
    fn instance_ids(
        &mut self,
        scheme: &Scheme,
        use_ty: &UType,
        span: Span,
        name: &str,
    ) -> Result<Vec<TypeId>, CoreError> {
        let mut binds: HashMap<u32, UType> = HashMap::new();
        self.match_scheme(&scheme.ty, use_ty, &mut binds, span, name)?;
        let mut ids = Vec::with_capacity(scheme.quantified.len());
        for &q in &scheme.quantified {
            let raw = binds
                .get(&q)
                .ok_or_else(|| CoreError::new(span, format!("internal: scheme variable of `{name}` unmatched")))?;
            let c = {
                let mut memo = HashMap::new();
                self.conv_walk(raw, &mut memo, span)?
            };
            ids.push(self.interner.id_of(&c));
        }
        Ok(ids)
    }

    /// Resolve a reference to a polymorphic local slot at its use-site type
    /// (the instance was created by the binding-position scan — or, for uses
    /// inside an instance initializer/body lowered under an extended sigma, by
    /// the re-entrant prescan registration).
    pub(super) fn resolve_poly_instance(
        &mut self,
        scheme: &Scheme,
        instances: &HashMap<Vec<TypeId>, InstRef>,
        use_ty: &UType,
        span: Span,
        name: &str,
    ) -> Result<InstRef, CoreError> {
        let ids = self.instance_ids(scheme, use_ty, span, name)?;
        instances.get(&ids).copied().ok_or_else(|| {
            CoreError::new(
                span,
                format!("internal: no monomorphized instance recorded for `{name}` at this use site"),
            )
        })
    }

    /// Collect the use sites of a local slot in the rest of its scope
    /// (subsequent bindings + the final body), in walk order.
    pub(super) fn scan_uses(&self, slot: u32, bindings: &[TypedBinding], from: usize, body: &TypedE) -> Vec<(UType, Span)> {
        let mut out = vec![];
        for b in bindings.iter().skip(from) {
            self.scan_expr(&b.rhs, slot, &mut out);
        }
        self.scan_expr(body, slot, &mut out);
        out
    }

    fn scan_expr(&self, e: &TypedE, slot: u32, out: &mut Vec<(UType, Span)>) {
        // Use-site collection: a matching Var leaf records (type, span);
        // every other node contributes its children. Patterns are not
        // expressions — arm bodies carry the references.
        if let TypedExpr::Var { target: RefTarget::Local { slot: s }, .. } = &e.node {
            if *s == slot {
                out.push((e.ty.clone(), expr_span(e)));
                return;
            }
        }
        match &e.node {
            TypedExpr::Unit(_)
            | TypedExpr::Int { .. }
            | TypedExpr::Str { .. }
            | TypedExpr::Char { .. }
            | TypedExpr::Bool { .. }
            | TypedExpr::Qualified { .. }
            | TypedExpr::Var { .. } => {}
            TypedExpr::Tuple { items, .. } | TypedExpr::List { items, .. } => {
                for it in items {
                    self.scan_expr(it, slot, out);
                }
            }
            TypedExpr::App { head, args, .. } => {
                // An App head referencing the scanned slot instantiates it at
                // the synthesized full head type (the head cell's own ty was
                // mutated to the result during inference — see synth_head_ty).
                let head_is_use = matches!(
                    &peel_annotated(head).node,
                    TypedExpr::Var { target: RefTarget::Local { slot: s }, .. } if *s == slot
                );
                if head_is_use {
                    out.push((synth_head_ty(args, &e.ty), expr_span(e)));
                } else {
                    self.scan_expr(head, slot, out);
                }
                for a in args {
                    self.scan_expr(a, slot, out);
                }
            }
            TypedExpr::Cons { head, tail, .. } => {
                self.scan_expr(head, slot, out);
                self.scan_expr(tail, slot, out);
            }
            TypedExpr::Unary { operand, .. } => self.scan_expr(operand, slot, out),
            TypedExpr::Binary { lhs, rhs, .. } => {
                self.scan_expr(lhs, slot, out);
                self.scan_expr(rhs, slot, out);
            }
            TypedExpr::Assign { value, .. } => self.scan_expr(value, slot, out),
            TypedExpr::Sequence { lhs, rhs, .. } => {
                self.scan_expr(lhs, slot, out);
                self.scan_expr(rhs, slot, out);
            }
            TypedExpr::If(ti) => {
                self.scan_expr(&ti.cond, slot, out);
                self.scan_expr(&ti.then_branch, slot, out);
                for (c, b) in ti.elifs.iter() {
                    self.scan_expr(c, slot, out);
                    self.scan_expr(b, slot, out);
                }
                self.scan_expr(&ti.else_branch, slot, out);
            }
            TypedExpr::Match { scrutinee, arms, .. } => {
                self.scan_expr(scrutinee, slot, out);
                for arm in arms {
                    self.scan_expr(&arm.body, slot, out);
                }
            }
            TypedExpr::Fun { body, .. } => self.scan_expr(body, slot, out),
            TypedExpr::LetIn { binding, body, .. } => {
                self.scan_expr(&binding.rhs, slot, out);
                self.scan_expr(body, slot, out);
            }
            TypedExpr::Block { bindings, body, .. } => {
                for b in bindings {
                    self.scan_expr(&b.rhs, slot, out);
                }
                self.scan_expr(body, slot, out);
            }
            TypedExpr::Annotated { expr, .. } => self.scan_expr(expr, slot, out),
        }
    }
}

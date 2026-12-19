use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use crate::ast::{Decl, Expr, LetBinding, Type as AType, TypeDecl};
use crate::exhaust;
use crate::span::{Lines, Span};
use crate::stdlib::{self, StdlibFile};
use crate::types::{
    instantiate, AdtDef, CtorInfo, Env, Prim, RefKind, Scheme, UType, ValueInfo, VarKind, NAMESPACES,
};
use crate::unify::{ConstraintState, TypeError};

use super::generalize::fold_fun;
use super::typed::*;
use super::{Infer, StdlibCtx};

impl Infer {
    // -- declarations ----------------------------------------------------------

    /// M5: load one stdlib file — parse the embedded source, check its
    /// declarations with the stdlib context on (internal-name globals,
    /// file-local bare names, namespace-member registration), append the
    /// typed declarations to `out`. Declaration indices continue from
    /// `idx_base` (the combined vector positions). Diagnostics are retagged
    /// with the file's own line:col (the spans point into embedded text the
    /// CLI has no source for).
    pub(super) fn load_stdlib_file(
        &mut self,
        file: &StdlibFile,
        idx_base: usize,
        out: &mut Vec<TypedDecl>,
    ) -> Result<(), TypeError> {
        let source = file.source;
        let lines = Lines::new(source);
        let prog = crate::parse_program(source).map_err(|e| {
            TypeError::new(
                Span::default(),
                format!("[stdlib {}.ml8] internal frontend error: {e:?}", file.ns),
            )
        })?;
        // Stdlib files are value-declaration modules: no types, no externs,
        // no mutable globals (the §5 surface is functions only).
        for d in &prog {
            match d {
                Decl::Let(b) if b.mutable => {
                    return Err(self.retag_stdlib_error(&TypeError::new(
                        b.name_span,
                        "`let mutable` is not allowed in a stdlib file",
                    )));
                }
                Decl::Type { .. } => {
                    return Err(self.retag_stdlib_error(&TypeError::new(
                        d.span(),
                        "type declarations are not allowed in a stdlib file",
                    )));
                }
                Decl::Extern { .. } => {
                    return Err(self.retag_stdlib_error(&TypeError::new(
                        d.span(),
                        "extern declarations are not allowed in a stdlib file",
                    )));
                }
                _ => {}
            }
        }
        // A fresh file-local layer per file (bare names never cross files).
        self.env.set_module_names(HashMap::new());
        self.stdlib_ctx = Some(StdlibCtx { ns: file.ns, source, lines });
        let mut count = 0usize;
        for d in &prog {
            let idx = idx_base + count;
            let td = self
                .check_decl(idx, d)
                .map_err(|e| self.retag_stdlib_error(&e))?;
            self.finalize_decl(Some(idx)).map_err(|e| self.retag_stdlib_error(&e))?;
            out.push(td);
            count += 1;
        }
        self.stdlib_ctx = None;
        Ok(())
    }

    /// Rewrite a stdlib-phase diagnostic: the true position (located inside
    /// the embedded file) moves into the message; the span resets so no
    /// caller mis-locates it against user source.
    fn retag_stdlib_error(&self, e: &TypeError) -> TypeError {
        let ctx = match &self.stdlib_ctx {
            Some(c) => c,
            None => return e.clone(),
        };
        let (line, col) = ctx.lines.locate_in(ctx.source, e.span.start);
        TypeError::new(
            Span::default(),
            format!("[stdlib {}.ml8 {}:{}]: {}", ctx.ns, line, col, e.msg),
        )
    }

    pub(super) fn check_decl(&mut self, idx: usize, decl: &Decl) -> Result<TypedDecl, TypeError> {
        match decl {
            Decl::Let(b) => {
                if b.mutable {
                    self.check_top_mutable_decl(idx, b).map(|(id, tb)| TypedDecl::Let { b: tb, id })
                } else {
                    let (id, tb) = self.check_top_value_decl(idx, b, RefKind::TopValue)?;
                    Ok(TypedDecl::Let { b: tb, id })
                }
            }
            Decl::LetRec { members, span } => self.check_top_let_rec(idx, members, *span),
            Decl::Type { decls, span } => self.check_top_type(decls, *span),
            Decl::Extern { name, ty, span } => self.check_extern(idx, name, ty, *span),
        }
    }

    /// Duplicate / reserved-name check for a top-level value declaration.
    fn check_top_name_available(&self, name: &str, span: Span) -> Result<(), TypeError> {
        if self.env.is_reserved(name) {
            return Err(TypeError::new(
                span,
                format!("`{name}` is a compiler-provided prelude name — it is reserved and cannot be redefined at top level"),
            ));
        }
        if self.env.has_global(name) {
            return Err(TypeError::new(span, format!("duplicate top-level name `{name}`")));
        }
        Ok(())
    }

    fn check_top_value_decl(&mut self, idx: usize, b: &LetBinding, kind: RefKind) -> Result<(u32, TypedBinding), TypeError> {
        // M5: while a stdlib file loads, the binding's GLOBAL name is the
        // internal `{ns}_{name}` (injective across files; user code cannot
        // redefine it); the bare name goes into the file-local layer, and
        // exported (non-`_`) names also become namespace members.
        let internal = match &self.stdlib_ctx {
            Some(ctx) => Some(stdlib::internal_name(ctx.ns, &b.name)),
            None => None,
        };
        let glob_name = internal.clone().unwrap_or_else(|| b.name.clone());
        self.check_top_name_available(&glob_name, b.name_span)?;
        // Parameters and RHS see a scope clone (parameter binders must not
        // leak into the top-level table). The scope is DROPPED before the
        // global registration so `Arc::make_mut` sees refcount 1 and the
        // insert stays O(1) (F2 — no per-declaration globals copy).
        let tb = {
            let mut scope = self.env.clone();
            self.infer_binding(b, &mut scope, kind)?
        };
        let id = self.top_values.len() as u32;
        let top_name = internal.clone().unwrap_or_else(|| b.name.clone());
        self.top_values.push(TopValue {
            name: top_name,
            kind,
            id,
            decl_idx: idx,
            scheme: tb.scheme.clone(),
            span: b.span,
        });
        let vi = ValueInfo { scheme: tb.scheme.clone(), kind, span: b.span, slot: id };
        self.env.insert_global(glob_name, vi.clone());
        if let Some(ctx_ns) = self.stdlib_ctx.as_ref().map(|c| c.ns) {
            // The bare name: file-local resolution layer …
            self.env.insert_module_name(b.name.clone(), vi.clone());
            // … and the namespace member table (helpers stay internal).
            if !stdlib::is_internal_helper(&b.name) {
                self.env.insert_ns_member(ctx_ns, b.name.clone(), vi);
            }
        }
        Ok((id, tb))
    }

    fn check_top_mutable_decl(&mut self, idx: usize, b: &LetBinding) -> Result<(u32, TypedBinding), TypeError> {
        if !b.params.is_empty() {
            return Err(TypeError::new(b.name_span, "mutable globals cannot take parameters"));
        }
        let ann = match &b.annotation {
            Some(t) => t.clone(),
            None => {
                return Err(TypeError::new(
                    b.name_span,
                    "`let mutable` requires a `: t` type annotation (brief §3.3)",
                ))
            }
        };
        self.check_top_name_available(&b.name, b.name_span)?;
        let ann_ty = self.conv_type(&ann)?;
        let rhs = self.infer_expr(&b.rhs, &self.env.clone(), "let mutable initialiser")?;
        self.typer.unify(&rhs.ty, &ann_ty, b.span, "`let mutable` initialiser")?;
        // Monomorphic: default integer kinds; any other unresolved variable
        // is an error (M2 task list: "mutable globals monomorphic").
        self.typer.default_ints_in(&ann_ty);
        let rty = self.typer.resolve(&ann_ty);
        if let Some(v) = self.first_free_var(&rty) {
            return Err(TypeError::new(
                b.name_span,
                format!("`let mutable` global `{}` must be monomorphic — unresolved type variable (#{v}) in its declared type", b.name),
            ));
        }
        let scheme = Scheme::mono(rty.clone());
        let id = self.top_values.len() as u32;
        self.top_values.push(TopValue {
            name: b.name.clone(),
            kind: RefKind::MutableGlobal,
            id,
            decl_idx: idx,
            scheme: scheme.clone(),
            span: b.span,
        });
        self.env.insert_global(
            b.name.clone(),
            ValueInfo { scheme: scheme.clone(), kind: RefKind::MutableGlobal, span: b.span, slot: id },
        );
        let slot = self.next_slot;
        self.next_slot += 1;
        Ok((
            id,
            TypedBinding {
                name: b.name.clone(),
                slot,
                mutable: true,
                params: vec![],
                annotation: Some(ann_ty),
                scheme,
                rhs: Box::new(rhs),
                span: b.span,
            },
        ))
    }

    fn check_top_let_rec(&mut self, idx: usize, members: &[LetBinding], span: Span) -> Result<TypedDecl, TypeError> {
        // Function-only groups (brief §3.2): each RHS a lambda or a parameter
        // abbreviation; mutually in scope within the group; monomorphic.
        for m in members {
            if m.mutable {
                return Err(TypeError::new(m.name_span, "`let rec` members cannot be mutable"));
            }
            if m.params.is_empty() && !matches!(m.rhs, Expr::Fun { .. }) {
                return Err(TypeError::new(
                    m.name_span,
                    format!("`let rec` member `{}` is not a function — group members must be lambdas or parameter abbreviations", m.name),
                ));
            }
            // M5: the availability check runs against the internal global
            // name while a stdlib file loads (the bare name stays
            // file-local).
            let avail = match &self.stdlib_ctx {
                Some(ctx) => stdlib::internal_name(ctx.ns, &m.name),
                None => m.name.clone(),
            };
            self.check_top_name_available(&avail, m.name_span)?;
        }
        let mut seen = HashSet::new();
        for m in members {
            if !seen.insert(m.name.clone()) {
                return Err(TypeError::new(m.name_span, format!("duplicate name `{}` in `let rec` group", m.name)));
            }
        }

        let group_start = self.typer.mark();
        let mut scope = self.env.clone();
        struct Work {
            binding: LetBinding,
            penv: Env,
            typed_params: Vec<TypedPat>,
            mono_ty: UType,
            unify_target: UType,
            ann_typed: Option<UType>,
            /// Pre-allocated top id (stable for references made during body
            /// inference; the scheme/ty_str are filled in after generalisation).
            id: u32,
        }
        let mut works: Vec<Work> = vec![];
        // Registrations made by this group (phase B merges them into every
        // member's scope so the group is mutually visible; a member's own
        // parameter binders shadow group names, as anywhere else).
        let mut group_reg: Vec<(String, ValueInfo)> = vec![];
        // Pass 1: monomorphic member types (parameters typed in per-member
        // scopes; names registered group-wide in `scope`).
        for m in members {
            let id = self.top_values.len() as u32;
            let mut penv = scope.clone();
            let mut binders = HashSet::new();
            let mut typed_params = vec![];
            let mut pvars = vec![];
            for p in &m.params {
                let fresh = self.typer.new_var(VarKind::Ordinary);
                let tp = self.type_pattern(p, &UType::Var(fresh), &mut penv, &mut binders)?;
                let np = exhaust::normalize(p, self.env.ctor_table())?;
                if !exhaust::is_irrefutable(&mut self.typer, &tp.ty, &np) {
                    return Err(TypeError::new(
                        p.span(),
                        "refutable pattern in parameter position — `let rec` parameters must match every value of their type",
                    ));
                }
                pvars.push(tp.ty.clone());
                typed_params.push(tp);
            }
            let (ann_typed, mono_ty, unify_target) = if let Some(ann) = &m.annotation {
                let a = self.conv_type(ann)?;
                (Some(a.clone()), a.clone(), a)
            } else {
                let res = self.typer.new_var(VarKind::Ordinary);
                let mt = fold_fun(&pvars, UType::Var(res));
                (None, mt.clone(), UType::Var(res))
            };
            let vi = ValueInfo {
                scheme: Scheme::mono(mono_ty.clone()),
                kind: RefKind::TopValue,
                span: m.span,
                slot: id,
            };
            scope.insert_local(m.name.clone(), vi.clone());
            group_reg.push((m.name.clone(), vi));
            // Placeholder table entry (filled with the generalised scheme
            // after the bodies are checked; the id stays stable). The NAME
            // is the internal `{ns}_{name}` while a stdlib file loads — M3
            // mangles instance labels from it.
            let top_name = match &self.stdlib_ctx {
                Some(ctx) => stdlib::internal_name(ctx.ns, &m.name),
                None => m.name.clone(),
            };
            self.top_values.push(TopValue {
                name: top_name,
                kind: RefKind::TopValue,
                id,
                decl_idx: idx,
                scheme: Scheme::mono(mono_ty.clone()),
                span: m.span,
            });
            works.push(Work {
                binding: m.clone(),
                penv,
                typed_params,
                mono_ty,
                unify_target,
                ann_typed,
                id,
            });
        }
        // Pass 1b: merge the whole group into every member's body scope.
        for w in works.iter_mut() {
            for (name, vi) in &group_reg {
                if w.penv.lookup_value(name).is_none() {
                    w.penv.insert_local(name.clone(), vi.clone());
                }
            }
        }
        // Pass 2: bodies (monomorphic references; occurs errors inside the
        // group are classified as polymorphic recursion — F3: the
        // member-vs-RHS unification is classified too, so `let rec f x = f`
        // gets the group diagnostic as well).
        let mut typed_rs: Vec<TypedE> = vec![];
        for w in &works {
            let rhs = self
                .infer_expr(&w.binding.rhs, &w.penv, "in `let rec` body")
                .map_err(|e| self.classify_rec_error(e, group_start))?;
            self.typer
                .unify(&rhs.ty, &w.unify_target, w.binding.span, &format!("`let rec` member `{}`", w.binding.name))
                .map_err(|e| self.classify_rec_error(e, group_start))?;
            typed_rs.push(rhs);
        }
        // Generalize each member; collect the final registrations.
        let mut tbs = vec![];
        let mut ids = vec![];
        let mut registrations: Vec<(String, ValueInfo)> = vec![];
        for (i, w) in works.iter().enumerate() {
            let scheme = self.generalize(&w.mono_ty, group_start);
            self.top_values[w.id as usize].scheme = scheme.clone();
            registrations.push((
                w.binding.name.clone(),
                ValueInfo { scheme: scheme.clone(), kind: RefKind::TopValue, span: w.binding.span, slot: w.id },
            ));
            tbs.push(TypedBinding {
                name: w.binding.name.clone(),
                slot: w.id,
                mutable: false,
                params: w.typed_params.clone(),
                annotation: w.ann_typed.clone(),
                scheme,
                rhs: Box::new(typed_rs[i].clone()),
                span: w.binding.span,
            });
            ids.push(w.id);
        }
        // Drop the working clones FIRST so the root registrations hit
        // `Arc::make_mut` at refcount 1 (F2 — O(1) per declaration).
        drop(scope);
        drop(works);
        // M5: while a stdlib file loads, each member registers under its
        // internal `{ns}_{name}` global, its bare name into the file-local
        // layer, and (exported names only) as a namespace member.
        let std_ns = self.stdlib_ctx.as_ref().map(|c| c.ns);
        for (name, vi) in registrations {
            match std_ns {
                None => self.env.insert_global(name, vi),
                Some(ns) => {
                    let internal = stdlib::internal_name(ns, &name);
                    self.env.insert_global(internal, vi.clone());
                    self.env.insert_module_name(name.clone(), vi.clone());
                    if !stdlib::is_internal_helper(&name) {
                        self.env.insert_ns_member(ns, name, vi);
                    }
                }
            }
        }
        Ok(TypedDecl::LetRec { members: tbs, ids, span })
    }

    fn check_top_type(&mut self, decls: &[TypeDecl], span: Span) -> Result<TypedDecl, TypeError> {
        // Phase 1: names + reservations (so `type … and …` groups are mutual).
        for d in decls {
            if Prim::from_name(&d.name).is_some() {
                return Err(TypeError::new(d.name_span, format!("`{}` is a reserved primitive type name", d.name)));
            }
            if self.env.has_type_ctor(&d.name) {
                return Err(TypeError::new(
                    d.name_span,
                    format!("duplicate or reserved type name `{}` — type names are globally unique", d.name),
                ));
            }
        }
        let mut seen = HashSet::new();
        for d in decls {
            if !seen.insert(d.name.clone()) {
                return Err(TypeError::new(d.name_span, format!("duplicate type `{}` in `type … and …` group", d.name)));
            }
        }
        let mut defs: Vec<Arc<AdtDef>> = vec![];
        let mut typed = vec![];
        for d in decls {
            let mut tyvar_names = vec![];
            let mut tvseen = HashSet::new();
            for (v, vspan) in &d.tyvars {
                if !tvseen.insert(v.clone()) {
                    return Err(TypeError::new(*vspan, format!("duplicate type variable `'{v}`")));
                }
                tyvar_names.push(v.clone());
            }
            let def = Arc::new(AdtDef {
                name: d.name.clone(),
                tyvar_names,
                ctors: std::sync::Mutex::new(vec![]),
                builtin: false,
            });
            self.env.insert_type_ctor(
                d.name.clone(),
                Arc::new(crate::types::TypeCtor {
                    def: def.clone(),
                    name: d.name.clone(),
                    arity: d.tyvars.len(),
                    span: d.span,
                }),
            );
            defs.push(def.clone());
            typed.push(TypedTypeDecl { name: d.name.clone(), tyvars: d.tyvars.iter().map(|(v, _)| v.clone()).collect(), def: def.clone(), span: d.span });
        }
        // Phase 2: constructors + field types (group-mates already registered).
        for (d, def) in decls.iter().zip(defs.iter()) {
            let tvmap: HashMap<String, u32> = d
                .tyvars
                .iter()
                .enumerate()
                .map(|(i, (v, _))| (v.clone(), i as u32))
                .collect();
            for c in &d.ctors {
                if NAMESPACES.contains(&c.name.as_str()) {
                    return Err(TypeError::new(c.name_span, format!("constructor name `{}` is a reserved namespace name", c.name)));
                }
                if self.env.has_ctor(&c.name) {
                    return Err(TypeError::new(
                        c.name_span,
                        format!("duplicate constructor `{}` — constructor names are globally unique (including the prelude's)", c.name),
                    ));
                }
                let mut fields = vec![];
                for ft in &c.fields {
                    fields.push(self.conv_field(ft, &tvmap, &d.name)?);
                }
                let info = Arc::new(CtorInfo {
                    name: c.name.clone(),
                    adt: def.clone(),
                    fields,
                    span: c.span,
                });
                self.env.insert_ctor(c.name.clone(), info.clone());
                def.ctors.lock().unwrap().push(info);
            }
        }
        Ok(TypedDecl::Type { decls: typed, span })
    }

    fn check_extern(&mut self, idx: usize, name: &str, ty: &AType, span: Span) -> Result<TypedDecl, TypeError> {
        self.check_top_name_available(name, span)?;
        let uty = self.conv_extern_type(ty)?;
        let id = self.top_values.len() as u32;
        self.top_values.push(TopValue {
            name: name.to_string(),
            kind: RefKind::Extern,
            id,
            decl_idx: idx,
            scheme: Scheme::mono(uty.clone()),
            span,
        });
        self.env.insert_global(
            name.to_string(),
            ValueInfo { scheme: Scheme::mono(uty.clone()), kind: RefKind::Extern, span, slot: id },
        );
        Ok(TypedDecl::Extern { name: name.to_string(), id, ty: uty, span })
    }

    /// `main : unit -> unit` required at top level (brief §3.2/§4): missing,
    /// mutable, extern or wrongly-typed is an error.
    pub(super) fn check_main(&mut self) -> Result<(), TypeError> {
        let span = Span::default();
        let info = match self.env.lookup_value("main") {
            None => {
                return Err(TypeError::new(
                    span,
                    "missing entry point: `main : unit -> unit` must be declared at top level",
                ))
            }
            Some(i) => i.clone(),
        };
        match info.kind {
            RefKind::MutableGlobal => {
                return Err(TypeError::new(info.span, "`main` must be an immutable user binding — `let mutable main` is not allowed"))
            }
            RefKind::Extern => {
                return Err(TypeError::new(info.span, "`main` must be an immutable user binding — `extern main` is not allowed"))
            }
            _ => {}
        }
        let (ty, sub) = instantiate(&mut self.typer, &info.scheme);
        // Transfer the scheme's constraints onto the fresh variables so a
        // concrete violation is caught here too.
        for &(qv, ck) in &info.scheme.constraints {
            if let Some(&fresh) = sub.get(&qv) {
                self.typer.record_constraint(fresh, ck, info.span);
            }
        }
        let expected = UType::fun(UType::Prim(Prim::Unit), UType::Prim(Prim::Unit));
        self.typer
            .unify(&ty, &expected, info.span, "in `main`'s type — `main : unit -> unit` is required")?;
        Ok(())
    }

    /// Per-declaration finalisation: default + range-check integer-literal
    /// obligations, then resolve pending constraints (concrete violations are
    /// M2 errors; leftovers become [`ResidualConstraint`] entries for M3).
    pub(super) fn finalize_decl(&mut self, decl_idx: Option<usize>) -> Result<(), TypeError> {
        let obligations = std::mem::take(&mut self.typer.int_obligations);
        for obl in &obligations {
            self.typer.check_int_obligation(obl)?;
        }
        let pending = std::mem::take(&mut self.typer.constraints);
        for c in pending {
            match self.typer.check_constraint(c.var, c.kind, c.span)? {
                ConstraintState::Satisfied => {}
                ConstraintState::Deferred => self.residuals.push(ResidualConstraint {
                    decl_idx,
                    kind: c.kind,
                    span: c.span,
                    var: c.var,
                }),
            }
        }
        Ok(())
    }

    /// Reclassify an occurs-check error inside a `let rec` group as the
    /// polymorphic-recursion diagnostic (brief §3.2).
    fn classify_rec_error(&self, e: TypeError, group_start: u32) -> TypeError {
        if let Some(v) = e.occurs_var {
            if self.typer.born(v) >= group_start {
                return TypeError::new(
                    e.span,
                    "polymorphic recursion is not supported in v1 (brief §3.2): `let rec` group members are monomorphic within the group — the recursive reference would have to instantiate at a strictly more general type (or the type would be infinitely deep)",
                );
            }
        }
        e
    }
}

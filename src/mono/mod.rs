//! Monomorphization + lowering: [`crate::infer::TypedProgram`] →
//! [`crate::core::CoreProgram`] (M3a — IMPLEMENTATION-PLAN M3 tasks 1–2,
//! DESIGN-BRIEF §3.5/§3.7).
//!
//! # Algorithm
//!
//! 1. **Declaration walk (source order)**: register top-level binding info
//!    (scheme, function-form classification), pre-register `extern`s, and
//!    emit the unconditional roots: every `let mutable` global and every
//!    monomorphic non-function value binding becomes a global cell whose
//!    initialiser is queued (brief §3.5 — top-level initialisers/globals are
//!    evaluated in source order; function definitions emit code only).
//! 2. **Entry**: `main`'s instance is created by matching its scheme against
//!    `unit -> unit` (M2 already enforced the shape) — a function instance
//!    when `main` is syntactically a function, otherwise a global cell
//!    (an alias binding such as `let main = run`).
//! 3. **Worklist (FIFO)**: function bodies and global initialisers are
//!    lowered from a queue, so call chains between top-level functions never
//!    stack-overflow (depth per item = its own AST nesting, ≤ 256 — the
//!    ratified budget). Records are created before bodies are lowered, so
//!    recursion and mutual recursion reference stable ids/labels.
//! 4. **Instantiation on reach**: a reference to a polymorphic (or function-
//!    form) top-level binding matches the use-site type against the binding's
//!    scheme, yielding concrete type arguments; the instance key is
//!    `(definition, concrete type args)` — **instances are shared across call
//!    sites** of the same key and **unused instances are never emitted**.
//!    Local polymorphic `let`s get the same treatment per slot: the rest of
//!    the scope is scanned for uses, one local instance per distinct concrete
//!    type (function-form → a named record `ml8_loc_…`; value-form → a hoisted
//!    temp at the binding position); zero-use polymorphic locals emit nothing.
//! 5. **Lowering**: expressions desugar per the [`crate::core`] contract —
//!    annotations dropped, `|>` applied, list literals → cons/nil cells,
//!    matches → explicit tag/field tests + bindings, parameter patterns
//!    destructured into entry lets, operators/conversions made concrete,
//!    multi-operand positions evaluated through explicit let-temp chains.
//!
//! # Constraint enforcement (brief §3.1; the M2→M3 handoff)
//!
//! Equality-safe / ordered constraints are enforced at every instantiation:
//! - [`crate::types::Scheme::constraints`] on the scheme being instantiated
//!   are checked against the concrete argument types;
//! - [`crate::infer::ResidualConstraint`] entries (the M2 leftovers) are
//!   checked whenever their variable is concretised by an instantiation —
//!   the residual's own span is the diagnostic span;
//! - [`crate::core::is_eq_safe`] / [`crate::core::is_ordered`] are re-checked
//!   defensively where `=`/`<>`/`< <= > >=` are lowered (a violation there is
//!   an internal invariant break, reported with the node's span).
//!
//! A variable that M2 left free *and* unconstrained (an escaping witness —
//! e.g. `List.nth [] 0` matched without pinning the element type) is
//! concretised by a deterministic default: `i8` when an Ordered constraint is
//! recorded on it, `unit` otherwise — both satisfy every recorded constraint,
//! which is verified at default time. The default is memoised per variable,
//! so one program lowers identically every run.
//!
//! # Monomorphization decisions (recorded)
//!
//! - **Function-form vs value binding**: a top-level/local binding is
//!   *function-form* when it has parameters or its RHS is syntactically a
//!   `fun` (let-rec members always are — M2 enforces). Function-form
//!   bindings emit code when reached (never a startup initialiser); every
//!   other binding is a *value*: monomorphic ones are unconditional roots
//!   (their initialiser runs in source order even when unused), polymorphic
//!   ones emit one global-cell instance per concrete type actually used.
//! - **Consequence (plan M3 design notes, brief §3.5)**: an effectful
//!   polymorphic top-level initialiser is **not a guaranteed feature** —
//!   whether its effects run depends on which instances get emitted. The
//!   same caveat applies to zero-use polymorphic local `let`s (omitted).
//! - **Mangling** (deterministic, identifier-safe `[A-Za-z0-9_]` — the
//!   ASMotor symbol charset; `_` in source identifiers escapes to `__`, and
//!   user ADT types carry a `u_` prefix, so labels are injective across
//!   instances and user names). Full table in [`crate::core`]. Beyond
//!   [`crate::core::MANGLE_CAP`] characters a type fragment becomes a bounded
//!   prefix + 64-bit structural fingerprint digest (deep chain DAGs would
//!   otherwise mangle exponentially); instance *keys* use exact interned type
//!   ids, never fragments, so sharing is unaffected.
//! - **Namespace members are builtin targets** (§3.7, M3 design notes):
//!   `List.map` / `raw.peek8` / … lower to `CoreCallee::Builtin` with the
//!   monomorphic label `ml8_ns_{Ns}_{member}`; the concrete instantiation
//!   travels in the call site's argument/result types. **M5 handoff**: the
//!   ml8-source stdlib must provide definitions under exactly these labels
//!   (until then the runtime/hand-written stubs own them). Flat conversions
//!   applied to an argument lower to concrete [`crate::core::CoreExpr::Convert`]
//!   nodes (M4 lowers them as primitives); a conversion used as a bare value
//!   becomes `ml8_builtin_{name}`.
//! - **Arity is preserved**: applications keep their typed argument list
//!   (saturated n-ary calls stay n-ary; partial applications stay partial);
//!   M3b's arity analysis decides direct n-ary calls vs wrapper closures.
//!   Tail positions, frame padding and closure conversion are M3b's; M3a
//!   pins only evaluation order and shapes. Every [`CoreExpr::App`] this pass
//!   emits carries the placeholder [`crate::core::TailMark::NonTail`] and every
//!   [`CoreFn`] the placeholder ABI — [`crate::closure::closure_convert`]
//!   recomputes both over the whole program.
//! - **Determinism**: every table is a `Vec` in creation/walk order; hash
//!   maps are lookup-only; the worklist is FIFO; ids are sequential. The same
//!   input lowers to a byte-identical [`CoreProgram`] (Debug-comparable).
//!
//! # Stack discipline (F4 — corrected)
//!
//! Lowering recurses once per SOURCE AST nesting level (≤ 256, the M1 guard)
//! and once per type-DAG level; it runs on a scoped 32 MiB worker (the same
//! pattern and constant as [`crate::infer::typecheck_program`]). The source
//! bound does NOT bound the Core output: a flat list literal lowers to a
//! right-nested cons chain whose depth equals the item count — `lower_list`
//! builds it iteratively (this pass never recurses into the chain), but the
//! downstream M3b passes must handle chain depth iteratively, and they
//! enforce [`crate::core::CORE_DEPTH_LIMIT`] up front as a positioned
//! backstop. Deep-chain programs therefore reach mono fine and are rejected
//! (cleanly) past the limit.

use std::collections::{HashMap, VecDeque};

use crate::core::{
    AdtInstId, BuiltinId, CoreAdt, CoreBuiltin, CoreEntry, CoreError, CoreExpr, CoreExtern,
    CoreFn, CoreFnKind, CoreGlobal, CoreParam, CoreProgram, CoreStatic, CoreType, ExternId, FnId,
    GlobalId, LocalId, RcTables, StaticId, TypeId, describe_type, esc, is_eq_safe, is_ordered,
};
use crate::infer::{TypedBinding, TypedDecl, TypedE, TypedExpr, TypedPat, TypedProgram};
use crate::span::Span;
use crate::types::{ConstraintKind, Prim, RefKind, Scheme, UType};

use conv::peel_fun;
use env::{InstRef, LowerEnv, PendingLet, TopInfo, wrap_lets};
use expr::{param_display_name, pat_span};
use mangle::Interner;

mod conv;
mod env;
mod expr;
mod instances;
mod mangle;
mod pat;

/// A queued body/initialiser lowering (FIFO — call chains stay flat).
enum WorkItem {
    FnBody(FnId),
    GlobalInit(GlobalId),
}

type Sigma = HashMap<u32, CoreType>;

pub(crate) struct MonoCtx<'p> {
    prog: &'p TypedProgram,
    interner: Interner,
    // -- output tables (creation order; ids are indices) -------------------
    pub functions: Vec<CoreFn>,
    pub globals: Vec<CoreGlobal>,
    pub statics: Vec<CoreStatic>,
    pub builtins: Vec<CoreBuiltin>,
    pub externs: Vec<CoreExtern>,
    pub adts: Vec<CoreAdt>,
    // -- registries (lookup only; never iterated for output) ---------------
    top_info: Vec<Option<TopInfo<'p>>>,
    fn_by_key: HashMap<(u32, Vec<TypeId>), FnId>,
    global_by_key: HashMap<(u32, Vec<TypeId>), GlobalId>,
    adt_by_key: HashMap<(usize, Vec<TypeId>), AdtInstId>,
    static_by_str: HashMap<Vec<u8>, StaticId>,
    static_by_nullary: HashMap<(AdtInstId, u8), StaticId>,
    builtin_by_label: HashMap<String, BuiltinId>,
    extern_by_top: HashMap<u32, ExternId>,
    /// Monomorphic top-level globals created during the declaration walk.
    mono_globals: HashMap<u32, GlobalId>,
    // -- constraints --------------------------------------------------------
    residuals: &'p [crate::infer::ResidualConstraint],
    // -- per-instance state --------------------------------------------------
    sigma: Sigma,
    escaped: HashMap<u32, CoreType>,
    fn_sigma: HashMap<FnId, Sigma>,
    global_sigma: HashMap<GlobalId, Sigma>,
    // -- queues / counters ----------------------------------------------------
    worklist: VecDeque<WorkItem>,
    next_local: LocalId,
    next_seq: u32,
    next_loc_label: u32,
    /// Declaration index of the body currently being lowered (local
    /// instances record it for ordering/debug).
    cur_decl_idx: usize,
    entry: Option<CoreEntry>,
}

impl<'p> MonoCtx<'p> {
    fn new(prog: &'p TypedProgram) -> MonoCtx<'p> {
        let top_info = vec![None; prog.top_values.len()];
        MonoCtx {
            prog,
            interner: Interner::new(),
            functions: vec![],
            globals: vec![],
            statics: vec![],
            builtins: vec![],
            externs: vec![],
            adts: vec![],
            top_info,
            fn_by_key: HashMap::new(),
            global_by_key: HashMap::new(),
            adt_by_key: HashMap::new(),
            static_by_str: HashMap::new(),
            static_by_nullary: HashMap::new(),
            builtin_by_label: HashMap::new(),
            extern_by_top: HashMap::new(),
            mono_globals: HashMap::new(),
            residuals: &prog.residual_constraints,
            sigma: Sigma::new(),
            escaped: HashMap::new(),
            fn_sigma: HashMap::new(),
            global_sigma: HashMap::new(),
            worklist: VecDeque::new(),
            next_local: 0,
            next_seq: 0,
            next_loc_label: 0,
            cur_decl_idx: 0,
            entry: None,
        }
    }

    // -- small helpers ---------------------------------------------------------

    fn fresh_local(&mut self, name: &str) -> LocalId {
        let id = self.next_local;
        self.next_local += 1;
        let _ = name;
        id
    }

    fn residuals_for(&self, var: u32) -> Vec<(ConstraintKind, Span)> {
        self.residuals
            .iter()
            .filter(|r| r.var == var)
            .map(|r| (r.kind, r.span))
            .collect()
    }

    /// Check one constraint kind against a concrete type (messages mirror
    /// M2's wording so the diagnostics are recognisably the same class).
    fn check_kind(
        &self,
        kind: ConstraintKind,
        ty: &CoreType,
        span: Span,
        what: &str,
    ) -> Result<(), CoreError> {
        match kind {
            ConstraintKind::EqSafe => {
                if is_eq_safe(ty) {
                    Ok(())
                } else {
                    Err(CoreError::new(
                        span,
                        format!(
                            "monomorphizing `{what}`: this comparison requires an equality-safe type, but `{}` contains a function value or the opaque `file` handle",
                            describe_type(ty)
                        ),
                    ))
                }
            }
            ConstraintKind::Ordered => {
                if is_ordered(ty) {
                    Ok(())
                } else {
                    Err(CoreError::new(
                        span,
                        format!(
                            "monomorphizing `{what}`: this comparison requires an ordered type (integer, `char` or `string`), but `{}` is not",
                            describe_type(ty)
                        ),
                    ))
                }
            }
        }
    }

    /// Enforce every constraint recorded on the scheme's quantified variables
    /// (scheme constraints + M2 residual leftovers) against the concrete
    /// instantiation arguments.
    fn check_instantiation(
        &self,
        scheme: &Scheme,
        args: &[CoreType],
        name: &str,
        fallback_span: Span,
    ) -> Result<(), CoreError> {
        for (q, kind) in &scheme.constraints {
            if let Some(pos) = scheme.quantified.iter().position(|&v| v == *q) {
                let span = self
                    .residuals
                    .iter()
                    .find(|r| r.var == *q)
                    .map(|r| r.span)
                    .unwrap_or(fallback_span);
                self.check_kind(*kind, &args[pos], span, name)?;
            }
        }
        for r in self.residuals {
            if let Some(pos) = scheme.quantified.iter().position(|&v| v == r.var) {
                self.check_kind(r.kind, &args[pos], r.span, name)?;
            }
        }
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// Public entry point
// ---------------------------------------------------------------------------

/// Monomorphize + lower a typechecked program into the monomorphic Core IR.
///
/// The first error wins (the pipeline's report-first-error policy); the
/// result carries M2's non-fatal warnings through. Runs on a scoped 32 MiB
/// worker — its own recursion is bounded by the source AST budget (≤ 256);
/// flat list literals lower to deep Core chains BUILT ITERATIVELY (module
/// docs, "Stack discipline") — the same pattern as
/// [`crate::infer::typecheck_program`].
pub fn lower_to_core(prog: &TypedProgram) -> Result<CoreProgram, CoreError> {
    crate::on_worker("monomorphization", move || lower_inner(prog))
}

fn lower_inner(prog: &TypedProgram) -> Result<CoreProgram, CoreError> {
    let mut ctx = MonoCtx::new(prog);
    ctx.walk_decls()?;
    ctx.create_entry()?;
    ctx.drain_worklist()?;
    ctx.finish()
}

// ---------------------------------------------------------------------------
// Declaration walk + roots
// ---------------------------------------------------------------------------

/// Function-form classification (module docs, "Monomorphization decisions"):
/// parameters or a syntactic `fun` RHS. Let-rec members always qualify (M2
/// enforces lambda/parameter-abbreviation RHS).
fn function_form(b: &TypedBinding) -> bool {
    !b.params.is_empty() || matches!(b.rhs.node, TypedExpr::Fun { .. })
}

impl<'p> MonoCtx<'p> {
    fn walk_decls(&mut self) -> Result<(), CoreError> {
        for (idx, decl) in self.prog.decls.iter().enumerate() {
            match decl {
                TypedDecl::Let { b, id } => {
                    let tv = &self.prog.top_values[*id as usize];
                    let form = function_form(b);
                    self.top_info[*id as usize] = Some(TopInfo {
                        id: *id,
                        name: tv.name.clone(),
                        kind: tv.kind,
                        decl_idx: idx,
                        form_is_function: form,
                        scheme: tv.scheme.clone(),
                        binding: Some(b),
                        span: tv.span,
                    });
                    // Roots: mutable globals and monomorphic non-function
                    // values are unconditional (brief §3.5 — initialisers run
                    // in source order); function-form and polymorphic bindings
                    // are emitted on reach.
                    let is_root = match tv.kind {
                        RefKind::MutableGlobal => true,
                        RefKind::TopValue => !form && tv.scheme.quantified.is_empty(),
                        _ => false,
                    };
                    if is_root {
                        let ty = {
                            let mut memo = HashMap::new();
                            self.conv_walk(&tv.scheme.ty, &mut memo, tv.span)?
                        };
                        let info = self.top_info[*id as usize].clone().expect("registered above");
                        let gid = self.new_global(&info, ty, &[], Sigma::new());
                        self.mono_globals.insert(*id, gid);
                        self.global_by_key.insert((*id, vec![]), gid);
                        self.worklist.push_back(WorkItem::GlobalInit(gid));
                    }
                }
                TypedDecl::LetRec { members, ids, .. } => {
                    for (b, id) in members.iter().zip(ids.iter()) {
                        let tv = &self.prog.top_values[*id as usize];
                        self.top_info[*id as usize] = Some(TopInfo {
                            id: *id,
                            name: tv.name.clone(),
                            kind: tv.kind,
                            decl_idx: idx,
                            form_is_function: function_form(b),
                            scheme: tv.scheme.clone(),
                            binding: Some(b),
                            span: tv.span,
                        });
                        // Members emit code when reached (recursion included).
                    }
                }
                TypedDecl::Type { .. } => {
                    // ADT instances are registered on demand (unused types
                    // emit nothing).
                }
                TypedDecl::Extern { name, id, ty, span } => {
                    let ct = self.conv_top(ty, *span)?;
                    let eid = self.externs.len() as ExternId;
                    self.externs.push(CoreExtern {
                        id: eid,
                        label: format!("ml8_extern_{name}"),
                        name: name.clone(),
                        ty: ct,
                        span: *span,
                    });
                    self.extern_by_top.insert(*id, eid);
                    self.top_info[*id as usize] = Some(TopInfo {
                        id: *id,
                        name: name.clone(),
                        kind: RefKind::Extern,
                        decl_idx: idx,
                        form_is_function: false,
                        scheme: Scheme::mono(ty.clone()),
                        binding: None,
                        span: *span,
                    });
                }
            }
        }
        Ok(())
    }

    /// Create the `main` entry instance by matching its scheme against
    /// `unit -> unit` (M2 already enforced the shape).
    fn create_entry(&mut self) -> Result<(), CoreError> {
        let main_id = self
            .prog
            .top_values
            .iter()
            .position(|t| t.name == "main")
            .map(|i| i as u32)
            .ok_or_else(|| CoreError::internal("internal: missing entry point `main`"))?;
        let info = self
            .top_info[main_id as usize]
            .clone()
            .ok_or_else(|| CoreError::internal("internal: `main` has no declaration info"))?;
        let entry_ty = UType::fun(UType::Prim(Prim::Unit), UType::Prim(Prim::Unit));
        let inst = self.ensure_top_instance(main_id, &entry_ty, info.span)?;
        self.entry = Some(match inst {
            InstRef::TopFn(fid) => CoreEntry::Func(fid),
            InstRef::TopValue(gid) => CoreEntry::Global(gid),
            _ => {
                return Err(CoreError::new(
                    info.span,
                    "internal: `main` resolved to a local instance",
                ))
            }
        });
        Ok(())
    }

    fn drain_worklist(&mut self) -> Result<(), CoreError> {
        while let Some(item) = self.worklist.pop_front() {
            match item {
                WorkItem::FnBody(fid) => self.lower_top_fn_body(fid)?,
                WorkItem::GlobalInit(gid) => self.lower_global_init(gid)?,
            }
        }
        Ok(())
    }

    fn finish(&mut self) -> Result<CoreProgram, CoreError> {
        for f in &self.functions {
            if f.body.is_none() {
                return Err(CoreError::new(
                    f.span,
                    format!("internal: function `{}` was never lowered", f.name),
                ));
            }
        }
        for g in &self.globals {
            if g.init.is_none() {
                return Err(CoreError::new(
                    g.span,
                    format!("internal: global `{}` was never initialised", g.name),
                ));
            }
        }
        // Startup order: source order of the owning declaration, creation
        // order within a declaration (module docs).
        let mut init_keys: Vec<(usize, u32, GlobalId)> = self
            .globals
            .iter()
            .filter(|g| g.init.is_some())
            .map(|g| (g.decl_idx, g.seq, g.id))
            .collect();
        init_keys.sort_by_key(|&(d, s, _)| (d, s));
        Ok(CoreProgram {
            types: self.interner.entries.clone(),
            adts: std::mem::take(&mut self.adts),
            globals: std::mem::take(&mut self.globals),
            statics: std::mem::take(&mut self.statics),
            functions: std::mem::take(&mut self.functions),
            builtins: std::mem::take(&mut self.builtins),
            externs: std::mem::take(&mut self.externs),
            inits: init_keys.into_iter().map(|(_, _, id)| id).collect(),
            entry: self.entry,
            warnings: self.prog.warnings.clone(),
            // Empty until M3b: closure.rs adds the lifted instances and ABI
            // metadata; rc.rs fills the tables (destructor/equality plans).
            rc: RcTables::default(),
        })
    }

    // -- instance creation ----------------------------------------------------

    fn new_global(&mut self, info: &TopInfo<'p>, ty: CoreType, args: &[CoreType], sigma: Sigma) -> GlobalId {
        let label = if args.is_empty() {
            format!("ml8_glob_{}", esc(&info.name))
        } else {
            format!("ml8_glob_{}{}", esc(&info.name), self.label_args(args))
        };
        let seq = self.next_seq;
        self.next_seq += 1;
        let gid = self.globals.len() as GlobalId;
        self.globals.push(CoreGlobal {
            id: gid,
            label,
            name: info.name.clone(),
            mutable: info.kind == RefKind::MutableGlobal,
            ty,
            init: None,
            top_id: Some(info.id),
            decl_idx: info.decl_idx,
            seq,
            span: info.span,
        });
        self.global_sigma.insert(gid, sigma);
        gid
    }

    fn label_args(&self, args: &[CoreType]) -> String {
        if args.is_empty() {
            return String::new();
        }
        let joined = args
            .iter()
            .map(|a| self.interner.mangle_of(a))
            .collect::<Vec<_>>()
            .join("_");
        format!("_{}", joined)
    }

    // -- worklist items ---------------------------------------------------------

    fn lower_global_init(&mut self, gid: GlobalId) -> Result<(), CoreError> {
        let (top_id, span, decl_idx) = {
            let g = &self.globals[gid as usize];
            (
                g.top_id.ok_or_else(|| CoreError::new(g.span, "internal: global without owner"))?,
                g.span,
                g.decl_idx,
            )
        };
        let info = self
            .top_info[top_id as usize]
            .clone()
            .ok_or_else(|| CoreError::new(span, "internal: global owner without info"))?;
        let binding = info
            .binding
            .ok_or_else(|| CoreError::new(span, "internal: global binding missing"))?;
        let sigma = self.global_sigma.get(&gid).cloned().unwrap_or_default();
        let saved_sigma = std::mem::replace(&mut self.sigma, sigma);
        let saved_decl = std::mem::replace(&mut self.cur_decl_idx, decl_idx);
        let mut env = LowerEnv::new();
        let expr = self.lower_expr(&binding.rhs, &mut env)?;
        self.sigma = saved_sigma;
        self.cur_decl_idx = saved_decl;
        self.globals[gid as usize].init = Some(Box::new(expr));
        Ok(())
    }

    fn lower_top_fn_body(&mut self, fid: FnId) -> Result<(), CoreError> {
        let (top_id, decl_idx, span) = {
            let f = &self.functions[fid as usize];
            match &f.kind {
                CoreFnKind::Top { top_id } => (*top_id, f.decl_idx, f.span),
                CoreFnKind::Local { .. } => {
                    return Err(CoreError::new(
                        f.span,
                        "internal: local instances are lowered inline, never queued",
                    ))
                }
                CoreFnKind::Lifted { .. } | CoreFnKind::Wrapper { .. } => {
                    return Err(CoreError::new(
                        f.span,
                        "internal: M3b-synthetic instances are never queued for mono lowering",
                    ))
                }
            }
        };
        let info = self
            .top_info[top_id as usize]
            .clone()
            .ok_or_else(|| CoreError::new(span, "internal: function owner without info"))?;
        let binding = info
            .binding
            .ok_or_else(|| CoreError::new(span, "internal: function binding missing"))?;
        let sigma = self.fn_sigma.get(&fid).cloned().unwrap_or_default();
        let saved_sigma = std::mem::replace(&mut self.sigma, sigma);
        let saved_decl = std::mem::replace(&mut self.cur_decl_idx, decl_idx);
        let fun_ty = {
            let mut memo = HashMap::new();
            self.conv_walk(&info.scheme.ty, &mut memo, span)?
        };
        let mut env = LowerEnv::new();
        let lowered = if !binding.params.is_empty() {
            self.lower_function_core(binding.params.as_slice(), &binding.rhs, &fun_ty, &mut env, span)
        } else if let TypedExpr::Fun { params, body, .. } = &binding.rhs.node {
            self.lower_function_core(params.as_slice(), body.as_ref(), &fun_ty, &mut env, span)
        } else {
            Err(CoreError::new(
                span,
                format!("internal: `{}` has no function body shape", info.name),
            ))
        };
        self.sigma = saved_sigma;
        self.cur_decl_idx = saved_decl;
        let (params, body, _ret) = lowered?;
        let rec = &mut self.functions[fid as usize];
        rec.params = params;
        rec.body = Some(Box::new(body));
        Ok(())
    }

    /// Shared function-body machinery: destructure the parameter patterns
    /// into entry lets, lower the body. Returns the simple parameter list and
    /// the body (with destructuring lets wrapped around it).
    fn lower_function_core(
        &mut self,
        param_pats: &[TypedPat],
        body_expr: &TypedE,
        fun_ty: &CoreType,
        env: &mut LowerEnv,
        span: Span,
    ) -> Result<(Vec<CoreParam>, CoreExpr, CoreType), CoreError> {
        let mut lets: Vec<PendingLet> = vec![];
        let mut params: Vec<CoreParam> = vec![];
        for (i, p) in param_pats.iter().enumerate() {
            let pspan = pat_span(p);
            let name = param_display_name(p, i);
            let local = self.fresh_local(&name);
            let pty = self.conv_top(&p.ty, pspan)?;
            params.push(CoreParam { name, local, ty: pty, span: pspan });
            self.destructure_param(p, local, env, &mut lets)?;
        }
        let ret = peel_fun(fun_ty, param_pats.len(), span, "function")?;
        let inner = self.lower_expr(body_expr, env)?;
        let body = wrap_lets(lets, inner, ret.clone());
        Ok((params, body, ret))
    }
}

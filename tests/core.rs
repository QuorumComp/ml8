//! M3 acceptance tests (IMPLEMENTATION-PLAN M3 tasks 1–5): monomorphization/
//! lowering over the typed AST into the monomorphic Core IR (`src/core.rs`,
//! `src/mono.rs` — the M3a suite below), plus the M3b closure-conversion /
//! arity / tail-mark suite and the RC ownership suite (`src/closure.rs`,
//! `src/rc.rs` — the M3b section at the end, run through
//! [`ml8::compile_to_core`]).
//!
//! M3a coverage: instance sharing across call sites; unused-instance
//! suppression; polymorphic function/value specialization; concrete widths
//! and conversions; constraint enforcement (concrete + residual + allowed
//! instantiations); lowering shapes (list/tuple/ADT/match/if/let/sequence/
//! `|>`); evaluation-order temp preservation; globals/mutables/assignment;
//! string static data; nullary immediate vs static blocks; lambdas preserved
//! for M3b; raw / namespace / extern builtin targets + mangling; top-level
//! init ordering; determinism; spans; local polymorphic lets; parameter
//! destructuring; entry points; layout descriptors.
//!
//! M3b coverage: saturated direct calls allocate no closure; alias
//! refinement; partial applications / escaping functions / nested lambdas /
//! higher-order args → closure records + staged unary wrappers; builtin /
//! extern staging; local-instance free vars; tail marks (self / mutual /
//! indirect, through if/let/sequence/match); frame-padding maxima and ABI
//! metadata; RC move-on-last-use (no retain), aliasing retains, branch
//! ownership, global read/assign ordering, static rc=0 uniformity, closure
//! capture retain/release + destructor plans, borrow extraction outputs,
//! env-cell ownership; destructor tag-dispatch / single-spine list loop /
//! worklist protocol tables; equality plans (scalar/seq/tuple/adt/list-
//! spine/recursive); needs-RC verdicts; determinism; evaluation order.
//!
//! The M1/M2 suites (`tests/frontend.rs`, `tests/typecheck.rs`) remain the
//! regression gate for the front end and the typechecker.

use std::sync::{Arc, Mutex};

use ml8::core::{
    CoreBinOp, CoreCallee, CoreEntry, CoreError, CoreExpr, CoreProgram, CoreStep, CoreType,
    IntTy, is_eq_safe, is_ordered,
};
use ml8::infer::typecheck_program;
use ml8::types::AdtDef;
use ml8::unify::TypeError;

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

fn parse(src: &str) -> Vec<ml8::ast::Decl> {
    ml8::parse_program(src).unwrap_or_else(|e| panic!("parse failed: {e:?}"))
}

/// The full pipeline: parse → typecheck → monomorphize/lower.
#[derive(Debug)]
enum PipeErr {
    Type(TypeError),
    Core(CoreError),
}

impl PipeErr {
    fn msg(&self) -> String {
        match self {
            PipeErr::Type(t) => format!("typecheck: {}", t.msg),
            PipeErr::Core(c) => format!("mono: {}", c.msg),
        }
    }
}

fn lower(src: &str) -> Result<CoreProgram, PipeErr> {
    let decls = parse(src);
    let prog = typecheck_program(&decls).map_err(PipeErr::Type)?;
    ml8::mono::lower_to_core(&prog).map_err(PipeErr::Core)
}

fn ok(src: &str) -> CoreProgram {
    match lower(src) {
        Ok(p) => p,
        Err(e) => panic!("expected lowering success, got: {}", e.msg()),
    }
}

fn err_msg(src: &str) -> String {
    match lower(src) {
        Ok(_) => panic!("expected an error, program lowered"),
        Err(e) => e.msg(),
    }
}

fn with_main(body: &str) -> String {
    format!("{body}\nlet main = fun () -> ()\n")
}

fn fn_by_name<'a>(core: &'a CoreProgram, name: &str) -> Vec<&'a ml8::core::CoreFn> {
    core.functions.iter().filter(|f| f.name == name).collect()
}

fn global_by_name<'a>(core: &'a CoreProgram, name: &str) -> Vec<&'a ml8::core::CoreGlobal> {
    core.globals.iter().filter(|g| g.name == name).collect()
}

/// Deref helper: `Option<Box<CoreExpr>>` → `&CoreExpr`.
fn b(opt: &Option<Box<CoreExpr>>) -> &CoreExpr {
    opt.as_ref().unwrap()
}

/// Walk every expression in the program (function bodies + global initialisers).
fn each_expr(core: &CoreProgram, f: &mut dyn FnMut(&CoreExpr)) {
    for fun in &core.functions {
        if let Some(body) = &fun.body {
            walk_one(body, f);
        }
    }
    for g in &core.globals {
        if let Some(init) = &g.init {
            walk_one(init, f);
        }
    }
}

fn walk_one(e: &CoreExpr, f: &mut dyn FnMut(&CoreExpr)) {
    f(e);
    match e {
        CoreExpr::Assign { value, .. } => walk_one(value, f),
        CoreExpr::Let { value, body, .. } => {
            walk_one(value, f);
            walk_one(body, f);
        }
        CoreExpr::Sequence { lhs, rhs, .. } => {
            walk_one(lhs, f);
            walk_one(rhs, f);
        }
        CoreExpr::If { cond, then_branch, else_branch, .. } => {
            walk_one(cond, f);
            walk_one(then_branch, f);
            walk_one(else_branch, f);
        }
        CoreExpr::Match { arms, .. } => {
            for arm in arms {
                walk_one(&arm.body, f);
            }
        }
        CoreExpr::CtorConstruct { fields, .. }
        | CoreExpr::TupleConstruct { fields, .. }
        | CoreExpr::App { args: fields, .. } => {
            for x in fields {
                walk_one(x, f);
            }
        }
        CoreExpr::Lambda { body, .. } => walk_one(body, f),
        CoreExpr::Convert { value, .. } | CoreExpr::Not { value, .. } | CoreExpr::Neg { value, .. } => {
            walk_one(value, f)
        }
        CoreExpr::Bin { lhs, rhs, .. }
        | CoreExpr::ShortCircuit { lhs, rhs, .. }
        | CoreExpr::Eq { lhs, rhs, .. }
        | CoreExpr::Ord { lhs, rhs, .. } => {
            walk_one(lhs, f);
            walk_one(rhs, f);
        }
        _ => {}
    }
}

fn collect_matching(core: &CoreProgram, pred: &dyn Fn(&CoreExpr) -> bool) -> Vec<CoreExpr> {
    let mut out = vec![];
    each_expr(core, &mut |e| {
        if pred(e) {
            out.push(e.clone());
        }
    });
    out
}

/// Collect matching expressions inside a single expression tree.
fn collect_in_expr(e: &CoreExpr, pred: &dyn Fn(&CoreExpr) -> bool) -> Vec<CoreExpr> {
    let mut out = vec![];
    walk_one(e, &mut |x| {
        if pred(x) {
            out.push(x.clone());
        }
    });
    out
}

fn int_ty(t: CoreType) -> Option<IntTy> {
    t.as_int()
}

fn local_of(e: &CoreExpr) -> ml8::core::LocalId {
    match e {
        CoreExpr::Var { local, .. } => *local,
        other => panic!("expected a local reference, got {other:?}"),
    }
}

/// The name of the first function referenced anywhere inside an expression.
fn collect_fn_names(e: &CoreExpr, core: &CoreProgram) -> Option<String> {
    let mut found = None;
    walk_one(e, &mut |x| {
        if found.is_none() {
            if let CoreExpr::App { callee: CoreCallee::Func { func }, .. } = x {
                found = Some(core.fn_at(*func).name.clone());
            }
        }
    });
    found
}

// ---------------------------------------------------------------------------
// Instance sharing + suppression
// ---------------------------------------------------------------------------

#[test]
fn instance_sharing_across_call_sites() {
    // `id` is polymorphic; three use sites at i8 and one at bool must share
    // exactly two instances (one per concrete type), not four.
    let core = ok(&with_main(
        "let id x = x
let u1 = id 5
let u2 = id true
let u3 = id (id 6)",
    ));
    let ids = fn_by_name(&core, "id");
    assert_eq!(ids.len(), 2, "id should have exactly two instances: {:?}", ids.iter().map(|f| &f.label).collect::<Vec<_>>());
    assert!(ids.iter().any(|f| f.label == "ml8_fn_id_i8"), "{:?}", ids);
    assert!(ids.iter().any(|f| f.label == "ml8_fn_id_bool"), "{:?}", ids);
    // Concrete result types.
    let i8_inst = ids.iter().find(|f| f.label == "ml8_fn_id_i8").unwrap();
    assert_eq!(int_ty(i8_inst.ret.clone()).unwrap(), IntTy::I8);
    assert_eq!(i8_inst.type_args.len(), 1);
    let bool_inst = ids.iter().find(|f| f.label == "ml8_fn_id_bool").unwrap();
    assert!(matches!(bool_inst.ret, CoreType::Bool));
    // A poly function passed through another poly function shares the same
    // instance (created once at its concrete use).
    let core = ok(&with_main(
        "let id x = x
let twice f x = f (f x)
let u = twice id 5",
    ));
    assert_eq!(fn_by_name(&core, "id").len(), 1);
    assert_eq!(fn_by_name(&core, "twice").len(), 1);
    let twice = fn_by_name(&core, "twice").remove(0);
    // `f (f x)` unifies the parameter and result kinds into ONE quantified
    // variable — the instance carries a single concrete type argument.
    assert_eq!(twice.type_args.len(), 1);
}

#[test]
fn unused_instances_suppressed() {
    // Function-form bindings emit code only when reached; polymorphic value /
    // function instances that are never used are never emitted. A
    // monomorphic VALUE binding is an unconditional root (its initialiser
    // runs — brief §3.5) even when unused.
    let core = ok(&with_main(
        "let id x = x
let unused_fn y = y + y
let unused_poly z = z
let unused_val = 42",
    ));
    assert!(fn_by_name(&core, "unused_fn").is_empty(), "unused monomorphic function must not emit code");
    assert!(fn_by_name(&core, "unused_poly").is_empty(), "unused polymorphic function must not emit an instance");
    assert!(fn_by_name(&core, "id").is_empty(), "unused polymorphic function instance suppressed");
    // Only `main` itself is emitted as a function.
    let names: Vec<&str> = core.functions.iter().map(|f| f.name.as_str()).collect();
    assert_eq!(names, vec!["main"], "functions: {names:?}");
    // The monomorphic value IS emitted (root) and initialised.
    let vals = global_by_name(&core, "unused_val");
    assert_eq!(vals.len(), 1);
    assert!(matches!(b(&vals[0].init), CoreExpr::Int { value: 42, .. }));
}

#[test]
fn polymorphic_function_specialized_per_use() {
    let core = ok(&with_main(
        "let id x = x
let a = id 5
let b = id 'c'
let c = id [1; 2]",
    ));
    let ids = fn_by_name(&core, "id");
    assert_eq!(ids.len(), 3, "one instance per concrete type: {:?}", ids.iter().map(|f| &f.label).collect::<Vec<_>>());
    assert!(ids.iter().any(|f| f.label == "ml8_fn_id_i8"));
    assert!(ids.iter().any(|f| f.label == "ml8_fn_id_char"));
    assert!(ids.iter().any(|f| f.label == "ml8_fn_id_list_i8"));
    // Every instance's body is the identity over its concrete parameter.
    for f in &ids {
        let body = b(&f.body);
        assert!(matches!(body, CoreExpr::Var { .. }), "id@{} body: {body:?}", f.label);
        assert_eq!(f.params.len(), 1);
    }
}

#[test]
fn polymorphic_value_specialized_per_use() {
    // `pv = None` is a polymorphic VALUE binding: one global-cell instance
    // per concrete type it is used at (initialisers run in source order).
    let core = ok(
        "let pv = None
let pin (o : option i8) = o
let pinb (o : option bool) = o
let x1 = pin pv
let x2 = pinb pv
let main = fun () -> ()",
    );
    let pvs = global_by_name(&core, "pv");
    assert_eq!(pvs.len(), 2, "one instance per concrete type");
    let labels: Vec<&str> = pvs.iter().map(|g| g.label.as_str()).collect();
    assert!(labels.contains(&"ml8_glob_pv_i8"), "{labels:?}");
    assert!(labels.contains(&"ml8_glob_pv_bool"), "{labels:?}");
    // Each instance initialises to the nullary `None` of its ADT instance.
    for g in &pvs {
        match b(&g.init) {
            CoreExpr::CtorNullary { adt, tag, .. } => {
                assert_eq!(*tag, 0, "None is tag 0");
                let a = core.adt_at(*adt);
                assert_eq!(a.def_name, "option");
            }
            other => panic!("pv instance init: {other:?}"),
        }
    }
}

// ---------------------------------------------------------------------------
// Concrete widths, conversions, annotations
// ---------------------------------------------------------------------------

#[test]
fn concrete_widths_and_conversions() {
    let core = ok(
        "let w16 (x : i16) = x + 1
let w8 x = x + 1
let sh x = x lsr 1
let dv (x : u32) = x / 2
let _c1 = w16 1
let _c2 = w8 1
let _c3 = sh 1
let _c4 = dv 1
let cv = u16_to_i32 5
let cc = char_to_u8 'a'
let neg5 = -42
let main = fun () -> ()",
    );
    let w16 = fn_by_name(&core, "w16").remove(0);
    match b(&w16.body) {
        CoreExpr::Bin { op, ty, .. } => {
            assert_eq!(*op, CoreBinOp::Add);
            assert_eq!(int_ty(ty.clone()).unwrap(), IntTy::I16);
        }
        other => panic!("w16 body: {other:?}"),
    }
    let w8 = fn_by_name(&core, "w8").remove(0);
    match b(&w8.body) {
        CoreExpr::Bin { ty, .. } => assert_eq!(int_ty(ty.clone()).unwrap(), IntTy::I8),
        other => panic!("w8 body: {other:?}"),
    }
    // Shifts carry the concrete width too.
    let sh = fn_by_name(&core, "sh").remove(0);
    match b(&sh.body) {
        CoreExpr::Bin { op, ty, .. } => {
            assert_eq!(*op, CoreBinOp::Lsr);
            assert_eq!(int_ty(ty.clone()).unwrap(), IntTy::I8);
        }
        other => panic!("sh body: {other:?}"),
    }
    // Divisions are plain Bin nodes — M4 inserts the zero-divisor trap.
    let dv = fn_by_name(&core, "dv").remove(0);
    match b(&dv.body) {
        CoreExpr::Bin { op, ty, .. } => {
            assert_eq!(*op, CoreBinOp::Div);
            assert!(op.is_dividing());
            assert_eq!(int_ty(ty.clone()).unwrap(), IntTy::U32);
        }
        other => panic!("dv body: {other:?}"),
    }
    // Conversions lower to explicit Convert nodes with concrete endpoints.
    let cv = global_by_name(&core, "cv").remove(0);
    match b(&cv.init) {
        CoreExpr::Convert { from, to, value, .. } => {
            assert_eq!(from.name(), "u16");
            assert_eq!(to.name(), "i32");
            assert!(matches!(value.as_ref(), CoreExpr::Int { value: 5, .. }));
        }
        other => panic!("cv init: {other:?}"),
    }
    let cc = global_by_name(&core, "cc").remove(0);
    match b(&cc.init) {
        CoreExpr::Convert { from, to, .. } => {
            assert_eq!(from.name(), "char");
            assert_eq!(to.name(), "u8");
        }
        other => panic!("cc init: {other:?}"),
    }
    // A negated integer literal folds to a negative literal at the width.
    let neg5 = global_by_name(&core, "neg5").remove(0);
    match b(&neg5.init) {
        CoreExpr::Int { value, ty, .. } => {
            assert_eq!(*value, -42);
            assert_eq!(int_ty(ty.clone()).unwrap(), IntTy::I8);
        }
        other => panic!("neg5 init: {other:?}"),
    }
}

#[test]
fn annotations_dropped() {
    let core = ok(&with_main("let y = (5 : i16)"));
    let y = global_by_name(&core, "y").remove(0);
    match b(&y.init) {
        CoreExpr::Int { value, ty, .. } => {
            assert_eq!(*value, 5);
            assert_eq!(int_ty(ty.clone()).unwrap(), IntTy::I16);
        }
        other => panic!("annotation must be dropped, got: {other:?}"),
    }
}

// ---------------------------------------------------------------------------
// Constraint enforcement (brief §3.1; the M2→M3 handoff)
// ---------------------------------------------------------------------------

#[test]
fn constraint_concrete_violations_rejected() {
    // Function-containing equality — M2 rejects concretely; the pipeline must
    // reject with the equality-safe class.
    let m = err_msg(&with_main("let bad = (fun a -> a) = (fun b -> b)"));
    assert!(m.contains("equality-safe"), "{m}");
    // The opaque `file` handle is not equality-safe either.
    let m = err_msg(&with_main(
        "let f p = match File.open p with
    | Ok fh -> fh = fh
    | Error _ -> false
let main = fun () -> ()",
    ));
    assert!(m.contains("equality-safe") || m.contains("file"), "{m}");
    // Ordering: bytes / bool / unit are not ordered.
    let m = err_msg(&with_main("let bad = (Bytes.create 1) < (Bytes.create 2)"));
    assert!(m.contains("ordered"), "{m}");
    let m = err_msg(&with_main("let bad = true < false"));
    assert!(m.contains("ordered"), "{m}");
    let m = err_msg(&with_main("let bad = () < ()"));
    assert!(m.contains("ordered") || m.contains("does not match"), "{m}");
}

#[test]
fn constraint_allowed_instantiations_compile() {
    // Polymorphic comparisons instantiate legally at every ordered /
    // equality-safe concrete type.
    let core = ok(&with_main(
        "let feq x = x = x
let a1 = feq 1
let a2 = feq \"s\"
let a3 = feq [1; 2]
let a4 = feq (Some true)
let ford x y = x < y
let b1 = ford 1 2
let b2 = ford 'a' 'b'
let b3 = ford \"a\" \"b\"",
    ));
    let feq = fn_by_name(&core, "feq");
    assert_eq!(feq.len(), 4, "one instance per concrete type: {:?}", feq.iter().map(|f| &f.label).collect::<Vec<_>>());
    let ford = fn_by_name(&core, "ford");
    assert_eq!(ford.len(), 3);
    // Violations at instantiation are rejected (M2 catches the transferred
    // constraint concretely; mono re-checks at instantiation as well).
    let m = err_msg(&with_main(
        "let feq x = x = x
let bad = feq (fun q -> q)",
    ));
    assert!(m.contains("equality-safe"), "{m}");
    let m = err_msg(&with_main(
        "let ford x y = x < y
let bad = ford (Bytes.create 1) (Bytes.create 2)",
    ));
    assert!(m.contains("ordered"), "{m}");
}

#[test]
fn residual_witness_compiles_with_defaulted_comparison() {
    // The M2 residual witness (`residual_leftover_constraint_reaches_m3`):
    // an EqSafe constraint on a variable that escapes generalisation. M3
    // must concretise the escaping variable by a verified default (unit here)
    // and compile — the residual list is non-empty at the typecheck stage.
    let src = "let g = (fun () ->
    let o = List.nth [] 0 in
    let c = (match o with
        | Some v -> v = v
        | None -> false) in
    0)
let _reach = g ()
let main = fun () -> ()";
    let typed = typecheck_program(&parse(src)).expect("witness should typecheck");
    assert!(!typed.residual_constraints.is_empty(), "witness must produce a residual");
    let core = lower(src).expect("residual witness must lower");
    // The defaulted comparison runs at `unit` (the constraint-satisfying
    // default for an EqSafe-only escaping variable).
    let eqs = collect_matching(&core, &|e| matches!(e, CoreExpr::Eq { .. }));
    assert_eq!(eqs.len(), 1, "the witness comparison must survive lowering");
    match &eqs[0] {
        CoreExpr::Eq { cmp_ty, .. } => assert!(matches!(cmp_ty, CoreType::Unit), "default is unit: {cmp_ty:?}"),
        _ => unreachable!(),
    }
    // The Ordered variant of the same escape: an ordering constraint on an
    // escaping variable defaults to `i8` (which satisfies Ordered) and the
    // comparison lowers at that width.
    let src_ord = "let g = (fun () ->
    let o = List.nth [] 0 in
    let c = (match o with
        | Some v -> v < v
        | None -> false) in
    0)
let _reach = g ()
let main = fun () -> ()";
    let typed = typecheck_program(&parse(src_ord)).expect("ordered witness should typecheck");
    assert!(
        typed.residual_constraints.iter().any(|r| r.kind == ml8::types::ConstraintKind::Ordered),
        "ordered witness must produce an Ordered residual"
    );
    let core = lower(src_ord).expect("ordered residual witness must lower");
    let ords = collect_matching(&core, &|e| matches!(e, CoreExpr::Ord { .. }));
    assert_eq!(ords.len(), 1, "the witness ordering must survive lowering");
    match &ords[0] {
        CoreExpr::Ord { domain, .. } => {
            assert!(matches!(domain, ml8::core::CoreOrdered::Int(IntTy::I8)), "Ordered default is i8: {domain:?}")
        }
        _ => unreachable!(),
    }
}

#[test]
fn constraint_checker_units() {
    // Equality-safety: no function value, no `file` anywhere inside.
    assert!(is_eq_safe(&CoreType::Int(IntTy::I8)));
    assert!(is_eq_safe(&CoreType::String));
    assert!(is_eq_safe(&CoreType::tuple(vec![CoreType::Bool, CoreType::Char])));
    assert!(!is_eq_safe(&CoreType::fun(CoreType::Bool, CoreType::Unit)));
    assert!(!is_eq_safe(&CoreType::File));
    assert!(!is_eq_safe(&CoreType::tuple(vec![
        CoreType::Int(IntTy::I8),
        CoreType::fun(CoreType::Bool, CoreType::Unit),
    ])));
    // Ordered: integers, char, string only.
    assert!(is_ordered(&CoreType::Int(IntTy::U16)));
    assert!(is_ordered(&CoreType::Char));
    assert!(is_ordered(&CoreType::String));
    assert!(!is_ordered(&CoreType::Bytes));
    assert!(!is_ordered(&CoreType::Bool));
    assert!(!is_ordered(&CoreType::Unit));
    assert!(!is_ordered(&CoreType::File));
    assert!(!is_ordered(&CoreType::fun(CoreType::Bool, CoreType::Unit)));
    assert!(!is_ordered(&CoreType::tuple(vec![CoreType::Int(IntTy::I8)])));
    // Share-awareness: a 200-deep doubling DAG (2^200 tree nodes, 200 DAG
    // nodes) must be decided in linear time via visited sets — the same
    // discipline M2 pinned for the type DAG.
    let mut t = CoreType::Int(IntTy::I8);
    for _ in 0..200 {
        t = CoreType::tuple(vec![t.clone(), t.clone()]);
    }
    let start = std::time::Instant::now();
    assert!(is_eq_safe(&t));
    assert!(!is_ordered(&t));
    assert!(start.elapsed().as_secs() < 2, "share-aware walk must stay linear");
    // An ADT node with a function argument is not equality-safe (hand-built
    // shape — the walker must recurse into ADT arguments).
    let def = Arc::new(AdtDef {
        name: "holds_fn".to_string(),
        tyvar_names: vec![],
        ctors: Mutex::new(vec![]),
        builtin: false,
    });
    let bad = CoreType::adt(def, vec![CoreType::fun(CoreType::Bool, CoreType::Unit)]);
    assert!(!is_eq_safe(&bad));
    assert!(!is_ordered(&bad));
}

// ---------------------------------------------------------------------------
// Lowering shapes
// ---------------------------------------------------------------------------

#[test]
fn list_literal_lowers_to_cons_cells() {
    let core = ok(&with_main(
        "let xs = [1; 2; 3]
let c = 4 :: []",
    ));
    let xs = global_by_name(&core, "xs").remove(0);
    let list_inst = {
        match b(&xs.init) {
            CoreExpr::CtorConstruct { adt, .. } => *adt,
            other => panic!("list init: {other:?}"),
        }
    };
    let lay = core.adt_at(list_inst);
    assert_eq!(lay.def_name, "list");
    // Tags follow declaration order: `[]` = 0, `::` = 1.
    let nil_tag = lay.ctors.iter().find(|c| c.name == "[]").unwrap().tag;
    let cons_tag = lay.ctors.iter().find(|c| c.name == "::").unwrap().tag;
    assert_eq!((nil_tag, cons_tag), (0, 1));
    // cons(1, cons(2, cons(3, nil))) — elements inline (atomic literals).
    fn shape(e: &CoreExpr) -> String {
        match e {
            CoreExpr::CtorNullary { tag, .. } => format!("nil{tag}"),
            CoreExpr::CtorConstruct { fields, tag, .. } => {
                format!("cons{tag}({},{})", shape(&fields[0]), shape(&fields[1]))
            }
            CoreExpr::Int { value, .. } => value.to_string(),
            other => format!("{other:?}"),
        }
    }
    assert_eq!(shape(b(&xs.init)), "cons1(1,cons1(2,cons1(3,nil0)))");
    let c = global_by_name(&core, "c").remove(0);
    assert_eq!(shape(b(&c.init)), "cons1(4,nil0)");
}

#[test]
fn tuple_and_adt_shapes() {
    let core = ok(&with_main(
        "type shape = Circle of i8 | Rect of i8 * bool
let t = (1, \"s\", true)
let circ = Circle 5
let rect = Rect (1, true)
let w = (1, true)
let rect2 = Rect w",
    ));
    // Tuple: packed fields, no tag.
    let t = global_by_name(&core, "t").remove(0);
    match b(&t.init) {
        CoreExpr::TupleConstruct { fields, .. } => {
            assert_eq!(fields.len(), 3);
            assert!(matches!(&fields[0], CoreExpr::Int { value: 1, .. }));
            assert!(matches!(&fields[1], CoreExpr::Str { .. }));
            assert!(matches!(&fields[2], CoreExpr::Bool { value: true, .. }));
        }
        other => panic!("tuple init: {other:?}"),
    }
    let shape_inst = {
        match b(&global_by_name(&core, "circ").remove(0).init) {
            CoreExpr::CtorConstruct { adt, .. } => *adt,
            other => panic!("ctor init: {other:?}"),
        }
    };
    let lay = core.adt_at(shape_inst);
    assert_eq!(lay.def_name, "shape");
    assert!(!lay.immediate, "shape has a fielded constructor");
    // Circle 5 → tag 0, one inline field.
    match b(&global_by_name(&core, "circ").remove(0).init) {
        CoreExpr::CtorConstruct { tag, fields, .. } => {
            assert_eq!(*tag, 0);
            assert_eq!(fields.len(), 1);
        }
        other => panic!("Circle init: {other:?}"),
    }
    // Rect (1, true) — the syntactic tuple flattens into the two fields.
    match b(&global_by_name(&core, "rect").remove(0).init) {
        CoreExpr::CtorConstruct { tag, fields, .. } => {
            assert_eq!(*tag, 1);
            assert_eq!(fields.len(), 2, "syntactic tuple fields go straight into the block");
            assert!(matches!(&fields[0], CoreExpr::Int { value: 1, .. }));
            assert!(matches!(&fields[1], CoreExpr::Bool { value: true, .. }));
        }
        other => panic!("Rect init: {other:?}"),
    }
    // Rect w — a tuple-typed VALUE bundle: the fields are extracted from it
    // (the global read is temped, then both fields project out).
    let rect2 = global_by_name(&core, "rect2").remove(0);
    match b(&rect2.init) {
        CoreExpr::Let { value, body, .. } => {
            assert!(matches!(value.as_ref(), CoreExpr::GlobalRead { .. }), "bundle read: {value:?}");
            match body.as_ref() {
                CoreExpr::CtorConstruct { tag, fields, .. } => {
                    assert_eq!(*tag, 1);
                    assert_eq!(fields.len(), 2);
                    for f in fields {
                        assert!(
                            matches!(f, CoreExpr::Project { kind: ml8::core::CoreProject::TupleField { .. }, .. }),
                            "bundle field: {f:?}"
                        );
                    }
                }
                other => panic!("Rect w body: {other:?}"),
            }
        }
        other => panic!("Rect w init: {other:?}"),
    }
}

#[test]
fn match_lowers_to_tests_and_bindings() {
    let core = ok(
        "let describe o = match o with
    | Some x -> x + 1
    | None -> 0
let classify n = match n with
    | 0 -> \"zero\"
    | _ -> \"many\"
let hd xs = match xs with
    | [] -> 0
    | h :: t -> h
let sp s = match s with
    | \"a\" -> 1
    | \"b\" -> 2
    | _ -> 3
let un u = match u with
    | () -> 7
let _d = describe (Some 1)
let _c = classify 0
let _h = hd [1]
let _sp = sp \"a\"
let _un = un ()
let main = fun () -> ()",
    );
    // ADT match: tag test + field extraction + binder.
    let describe = fn_by_name(&core, "describe").remove(0);
    let m = match b(&describe.body) {
        CoreExpr::Match { arms, .. } => arms,
        other => panic!("describe body: {other:?}"),
    };
    assert_eq!(m.len(), 2);
    assert!(matches!(m[0].steps[0], CoreStep::TestTag { tag: 1, .. }), "Some is tag 1: {:?}", m[0].steps);
    assert!(matches!(m[0].steps[1], CoreStep::ExtractCtorField { index: 0, .. }));
    assert_eq!(m[0].binds.len(), 1);
    assert_eq!(m[0].binds[0].name, "x");
    assert!(matches!(m[1].steps[0], CoreStep::TestTag { tag: 0, .. }), "None is tag 0");
    assert!(m[1].binds.is_empty());
    // Int match: literal test; the wildcard arm carries no steps.
    let classify = fn_by_name(&core, "classify").remove(0);
    let m = match b(&classify.body) {
        CoreExpr::Match { arms, .. } => arms,
        other => panic!("classify body: {other:?}"),
    };
    assert!(matches!(&m[0].steps[0], CoreStep::TestIntEq { lit: 0, ty, .. } if *ty == IntTy::I8));
    assert!(m[1].steps.is_empty(), "wildcard arm has no tests");
    // Cons pattern: tag test + head/tail extractions.
    let hd = fn_by_name(&core, "hd").remove(0);
    let m = match b(&hd.body) {
        CoreExpr::Match { arms, .. } => arms,
        other => panic!("hd body: {other:?}"),
    };
    assert!(matches!(m[0].steps[0], CoreStep::TestTag { tag: 0, .. }), "[] arm tests nil");
    assert!(matches!(m[1].steps[0], CoreStep::TestTag { tag: 1, .. }), ":: arm tests cons");
    assert!(matches!(m[1].steps[1], CoreStep::ExtractCtorField { index: 0, .. }));
    assert_eq!(m[1].binds.iter().map(|x| x.name.as_str()).collect::<Vec<_>>(), vec!["h", "t"]);
    // String pattern: content equality against shared static data.
    let sp = fn_by_name(&core, "sp").remove(0);
    let m = match b(&sp.body) {
        CoreExpr::Match { arms, .. } => arms,
        other => panic!("sp body: {other:?}"),
    };
    assert!(matches!(&m[0].steps[0], CoreStep::TestStrEq { len: 1, .. }));
    assert!(matches!(&m[1].steps[0], CoreStep::TestStrEq { len: 1, .. }));
    assert!(m[2].steps.is_empty());
    // Unit match: `()` needs no test (the only inhabitant).
    let un = fn_by_name(&core, "un").remove(0);
    let m = match b(&un.body) {
        CoreExpr::Match { arms, .. } => arms,
        other => panic!("un body: {other:?}"),
    };
    assert!(m[0].steps.is_empty());
}

#[test]
fn if_let_sequence_shapes() {
    let core = ok(&with_main(
        "let f c = if c then 1 elif c then 2 else 3
let _f = f true
let g = let a = 1 in a + 1
let h =
    let a = 2
    a * 2
let seq1 = (() ; 5)",
    ));
    // elif folds into a nested If.
    let f = fn_by_name(&core, "f").remove(0);
    match b(&f.body) {
        CoreExpr::If { cond, then_branch, else_branch, .. } => {
            assert!(matches!(&**cond, CoreExpr::Var { .. }));
            assert!(matches!(&**then_branch, CoreExpr::Int { value: 1, .. }));
            match else_branch.as_ref() {
                CoreExpr::If { then_branch: t2, else_branch: e2, .. } => {
                    assert!(matches!(&**t2, CoreExpr::Int { value: 2, .. }));
                    assert!(matches!(&**e2, CoreExpr::Int { value: 3, .. }));
                }
                other => panic!("elif fold: {other:?}"),
            }
        }
        other => panic!("if body: {other:?}"),
    }
    // let-in and layout block both become an explicit Let temp.
    for name in ["g", "h"] {
        let gv = global_by_name(&core, name).remove(0);
        match b(&gv.init) {
            CoreExpr::Let { value, body, name: bn, .. } => {
                assert_eq!(bn, "a");
                assert!(matches!(value.as_ref(), CoreExpr::Int { .. }));
                assert!(matches!(body.as_ref(), CoreExpr::Bin { .. }));
            }
            other => panic!("{name} init: {other:?}"),
        }
    }
    // Sequence stays explicit.
    let seq1 = global_by_name(&core, "seq1").remove(0);
    match b(&seq1.init) {
        CoreExpr::Sequence { lhs, rhs, .. } => {
            assert!(matches!(&**lhs, CoreExpr::Unit { .. }));
            assert!(matches!(&**rhs, CoreExpr::Int { value: 5, .. }));
        }
        other => panic!("seq1 init: {other:?}"),
    }
}

#[test]
fn pipe_applied() {
    let core = ok(&with_main(
        "let inc x = x + 1
let a = 5 |> inc
let b = 5 |> i8_to_i16",
    ));
    // `x |> f` lowers to the application `f x`.
    let a = global_by_name(&core, "a").remove(0);
    match b(&a.init) {
        CoreExpr::App { callee, args, .. } => {
            match callee {
                CoreCallee::Func { func } => assert_eq!(core.fn_at(*func).name, "inc"),
                other => panic!("pipe callee: {other:?}"),
            }
            assert_eq!(args.len(), 1);
            assert!(matches!(&args[0], CoreExpr::Int { value: 5, .. }));
        }
        other => panic!("a init: {other:?}"),
    }
    // Piping into a conversion lowers to the concrete Convert.
    let bb = global_by_name(&core, "b").remove(0);
    match b(&bb.init) {
        CoreExpr::Convert { from, to, .. } => {
            assert_eq!(from.name(), "i8");
            assert_eq!(to.name(), "i16");
        }
        other => panic!("b init: {other:?}"),
    }
}

// ---------------------------------------------------------------------------
// Evaluation-order temps (the explicit left-to-right contract)
// ---------------------------------------------------------------------------

#[test]
fn eval_order_temps_preserved() {
    // Two effectful operands: each becomes a let-temp, and the FIRST
    // (source-left) operand's temp is the outermost Let — M4 evaluates the
    // chain in order and cannot reorder the effects.
    let core = ok(
        "let mutable n : i8 = 0
let bump () = (n <- n + 1; n)
let bump2 () = (n <- n + 2; n)
let r = bump () + bump2 ()
let main = fun () -> ()",
    );
    let r = global_by_name(&core, "r").remove(0);
    match b(&r.init) {
        CoreExpr::Let { local: l1, value: v1, body: b1, .. } => {
            match b1.as_ref() {
                CoreExpr::Let { local: l2, value: v2, body: b2, .. } => {
                    match b2.as_ref() {
                        CoreExpr::Bin { lhs, rhs, .. } => {
                            // The operands reference the two distinct temps …
                            assert!(matches!(lhs.as_ref(), CoreExpr::Var { .. }));
                            assert!(matches!(rhs.as_ref(), CoreExpr::Var { .. }));
                            assert_ne!(l1, l2);
                            assert_eq!(local_of(lhs), *l1, "outermost Let binds the first operand");
                            assert_eq!(local_of(rhs), *l2);
                            // … and the first temp holds the FIRST bump.
                            assert_eq!(collect_fn_names(v1, &core).unwrap(), "bump");
                            assert_eq!(collect_fn_names(v2, &core).unwrap(), "bump2");
                        }
                        other => panic!("bin: {other:?}"),
                    }
                }
                other => panic!("inner let: {other:?}"),
            }
        }
        other => panic!("r init: {other:?}"),
    }

    // A mutable-global READ is temped too (never slides past a store):
    // `f g (stash ())` evaluates the read of g BEFORE the store inside stash.
    let core = ok(
        "let mutable g : i8 = 1
let f (a : i8) (b : i8) = a + b
let stash () = (g <- 9; g)
let r = f g (stash ())
let main = fun () -> ()",
    );
    let r = global_by_name(&core, "r").remove(0);
    match b(&r.init) {
        CoreExpr::Let { value: v1, body: b1, .. } => {
            assert!(matches!(v1.as_ref(), CoreExpr::GlobalRead { .. }), "the mutable read is the first temp: {v1:?}");
            match b1.as_ref() {
                CoreExpr::Let { value: v2, body: b2, .. } => {
                    assert!(collect_fn_names(v2, &core).is_some(), "the second temp holds the call: {v2:?}");
                    assert!(matches!(b2.as_ref(), CoreExpr::App { .. }));
                }
                other => panic!("second let: {other:?}"),
            }
        }
        other => panic!("read/store order init: {other:?}"),
    }

    // Short-circuit: the RHS stays INSIDE the node — it is not pre-evaluated
    // into a temp (a skipped RHS must perform no effects and take no traps).
    let core = ok(
        "let mutable hit : bool = false
let bad () = (hit <- true; false)
let r = false && bad ()
let main = fun () -> ()",
    );
    let r = global_by_name(&core, "r").remove(0);
    match b(&r.init) {
        CoreExpr::ShortCircuit { op, lhs, rhs, .. } => {
            assert_eq!(*op, ml8::core::CoreLogicOp::And);
            assert!(matches!(lhs.as_ref(), CoreExpr::Bool { value: false, .. }));
            assert!(matches!(rhs.as_ref(), CoreExpr::App { .. }), "the RHS must live inside the short-circuit node: {rhs:?}");
        }
        other => panic!("short-circuit must not be temped: {other:?}"),
    }

    // List elements evaluate left to right into temps before the cells build.
    let core = ok(
        "let mutable n : i8 = 0
let bump () = (n <- n + 1; n)
let bump2 () = (n <- n + 2; n)
let xs = [bump (); bump2 ()]
let main = fun () -> ()",
    );
    let xs = global_by_name(&core, "xs").remove(0);
    match b(&xs.init) {
        CoreExpr::Let { value: v1, body: b1, .. } => {
            assert_eq!(collect_fn_names(v1, &core).unwrap(), "bump");
            match b1.as_ref() {
                CoreExpr::Let { value: v2, body: b2, .. } => {
                    assert_eq!(collect_fn_names(v2, &core).unwrap(), "bump2");
                    assert!(matches!(b2.as_ref(), CoreExpr::CtorConstruct { .. }));
                }
                other => panic!("list second let: {other:?}"),
            }
        }
        other => panic!("list init: {other:?}"),
    }
}

// ---------------------------------------------------------------------------
// Globals, mutables, assignment, statics
// ---------------------------------------------------------------------------

#[test]
fn globals_mutable_assignment() {
    let core = ok(
        "let mutable cnt : i8 = 0
let incr () = cnt <- cnt + 1
let copy = cnt
let main = fun () -> (incr (); ())",
    );
    let cnts = global_by_name(&core, "cnt");
    assert_eq!(cnts.len(), 1);
    let cnt = cnts[0];
    assert!(cnt.mutable);
    assert!(matches!(b(&cnt.init), CoreExpr::Int { value: 0, .. }));
    // Assignment node with the RHS expression (M3b completes the §3.3
    // release/store ordering around it).
    let incr = fn_by_name(&core, "incr").remove(0);
    match b(&incr.body) {
        CoreExpr::Assign { global, value, .. } => {
            assert_eq!(*global, cnt.id);
            // The mutable read of `cnt` inside the RHS is temped first (it
            // must not slide past any store), then the addition consumes it.
            match value.as_ref() {
                CoreExpr::Let { value: rv, body, .. } => {
                    match rv.as_ref() {
                        CoreExpr::GlobalRead { global: rg, .. } => assert_eq!(*rg, cnt.id),
                        other => panic!("RHS read temp: {other:?}"),
                    }
                    match body.as_ref() {
                        CoreExpr::Bin { op, .. } => assert_eq!(*op, CoreBinOp::Add),
                        other => panic!("RHS body: {other:?}"),
                    }
                }
                other => panic!("assign RHS: {other:?}"),
            }
        }
        other => panic!("incr body: {other:?}"),
    }
    // Reading the global elsewhere is a cell read.
    let copy = global_by_name(&core, "copy").remove(0);
    match b(&copy.init) {
        CoreExpr::GlobalRead { global, .. } => assert_eq!(*global, cnt.id),
        other => panic!("copy init: {other:?}"),
    }
    // main's body sequences the call.
    let main = fn_by_name(&core, "main").remove(0);
    assert!(matches!(b(&main.body), CoreExpr::Sequence { .. }));
}

#[test]
fn string_statics_dedup_and_share_with_patterns() {
    let core = ok(
        "let s1 = \"hello\"
let s2 = \"hello\"
let s3 = \"world\"
let pick s = match s with
    | \"hello\" -> 1
    | _ -> 2
let _u = pick \"hello\"
let main = fun () -> ()",
    );
    let strs: Vec<_> = core
        .statics
        .iter()
        .filter(|s| matches!(s.data, ml8::core::CoreStaticData::Str(_)))
        .collect();
    assert_eq!(strs.len(), 2, "identical literals share one static: {:?}", strs);
    let hello = strs
        .iter()
        .find(|s| matches!(&s.data, ml8::core::CoreStaticData::Str(b) if b == b"hello"))
        .unwrap();
    assert_eq!(hello.label, "ml8_str_0");
    let s1 = global_by_name(&core, "s1").remove(0);
    let s2 = global_by_name(&core, "s2").remove(0);
    match (b(&s1.init), b(&s2.init)) {
        (CoreExpr::Str { static_id: a, .. }, CoreExpr::Str { static_id: c, .. }) => {
            assert_eq!(a, c, "equal literals reference the same static");
            assert_eq!(*a, hello.id);
        }
        other => panic!("string inits: {other:?}"),
    }
    // The string pattern compares against the SAME static data.
    let pick = fn_by_name(&core, "pick").remove(0);
    let m = match b(&pick.body) {
        CoreExpr::Match { arms, .. } => arms,
        other => panic!("pick body: {other:?}"),
    };
    match &m[0].steps[0] {
        CoreStep::TestStrEq { static_id, len, .. } => {
            assert_eq!(*static_id, hello.id);
            assert_eq!(*len, 5);
        }
        other => panic!("string pattern step: {other:?}"),
    }
}

#[test]
fn nullary_immediate_vs_static_blocks() {
    let core = ok(
        "type color = Red | Green | Blue
let c1 = Red
let c2 = Green
let pin (o : option i8) = o
let n1 = pin None
let pinl (xs : list i8) = xs
let e1 = pinl []
let main = fun () -> ()",
    );
    // An ALL-NULLARY ADT is immediate: tag bytes, no heap block, no RC, and
    // no static blocks are emitted for it.
    let color = core.adts.iter().find(|a| a.def_name == "color").unwrap().clone();
    assert!(color.immediate, "all-nullary ADT → immediate tag bytes");
    assert!(color.ctors.iter().all(|c| c.static_label.is_none()));
    assert!(!core
        .statics
        .iter()
        .any(|s| matches!(&s.data, ml8::core::CoreStaticData::NullaryBlock { adt, .. } if *adt == color.inst)));
    let c1 = global_by_name(&core, "c1").remove(0);
    match b(&c1.init) {
        CoreExpr::CtorNullary { adt, tag, .. } => {
            assert_eq!(*adt, color.inst);
            assert_eq!(*tag, 0, "Red is tag 0 (declaration order)");
        }
        other => panic!("Red init: {other:?}"),
    }
    // A nullary constructor of a PAYLOAD type gets its static rc = 0 block.
    let opt = core
        .adts
        .iter()
        .find(|a| a.def_name == "option" && matches!(a.args[0], CoreType::Int(IntTy::I8)))
        .unwrap()
        .clone();
    assert!(!opt.immediate);
    let none_ctor = opt.ctors.iter().find(|c| c.name == "None").unwrap();
    assert_eq!(none_ctor.static_label.as_deref(), Some("ml8_static_None_option_i8"));
    assert!(core.statics.iter().any(|s| s.label == "ml8_static_None_option_i8"
        && matches!(&s.data, ml8::core::CoreStaticData::NullaryBlock { adt, tag } if *adt == opt.inst && *tag == 0)));
    let n1 = global_by_name(&core, "n1").remove(0);
    match b(&n1.init) {
        CoreExpr::App { args, .. } if args.len() == 1 => match &args[0] {
            CoreExpr::CtorNullary { adt, tag, .. } => {
                assert_eq!(*adt, opt.inst);
                assert_eq!(*tag, 0);
            }
            other => panic!("None arg: {other:?}"),
        },
        other => panic!("n1 init: {other:?}"),
    }
    // `[]` of list i8: static nil block, tag 0.
    let lst = core
        .adts
        .iter()
        .find(|a| a.def_name == "list" && matches!(a.args[0], CoreType::Int(IntTy::I8)))
        .unwrap()
        .clone();
    let nil_ctor = lst.ctors.iter().find(|c| c.name == "[]").unwrap();
    assert_eq!(nil_ctor.static_label.as_deref(), Some("ml8_static_nil_list_i8"));
    let e1 = global_by_name(&core, "e1").remove(0);
    match b(&e1.init) {
        CoreExpr::App { args, .. } if args.len() == 1 => match &args[0] {
            CoreExpr::CtorNullary { adt, tag, .. } => {
                assert_eq!(*adt, lst.inst);
                assert_eq!(*tag, 0);
            }
            other => panic!("[] arg: {other:?}"),
        },
        other => panic!("e1 init: {other:?}"),
    }
}

#[test]
fn layout_descriptors_list_i8_is_byte_packed() {
    // Brief §3.5: a `list i8` cell = tag byte + unboxed head byte + tail
    // pointer word — no boxing of the i8 field, no padding.
    let core = ok(&with_main("let xs = [1; 2]"));
    let lay = core
        .adts
        .iter()
        .find(|a| a.def_name == "list" && matches!(a.args[0], CoreType::Int(IntTy::I8)))
        .expect("list i8 instance");
    let cons = lay.ctors.iter().find(|c| c.name == "::").unwrap();
    assert_eq!(cons.fields.len(), 2);
    let head = &cons.fields[0];
    assert!(!head.is_pointer, "the i8 element is unboxed");
    assert_eq!(head.size, 1);
    assert_eq!(head.offset, 1, "payload = tag byte first");
    let tail = &cons.fields[1];
    assert!(tail.is_pointer, "the tail is a pointer cell");
    assert_eq!(tail.size, 2);
    assert_eq!(tail.offset, 2);
    assert_eq!(cons.payload_size, 4, "tag + 1 + 2 — byte-packed");
    // The ADT info label follows the mangling table.
    assert_eq!(lay.label, "ml8_adt_list_i8");
}

// ---------------------------------------------------------------------------
// Lambdas preserved for M3b
// ---------------------------------------------------------------------------

#[test]
fn lambdas_preserved_for_m3b() {
    let core = ok(&with_main(
        "let add3 = fun a b c -> a + b + c
let f2 x y = x + y
let part = f2 1
let apply f x = f x
let z = apply (fun q -> q + 1) 5
let nest = fun k -> fun j -> k + j
let _u = add3 1 2 3
let _n = nest 1 2",
    ));
    // Arity is preserved: a multi-param lambda keeps every parameter.
    let add3 = fn_by_name(&core, "add3").remove(0);
    assert_eq!(add3.params.len(), 3, "fun a b c -> … keeps arity 3");
    assert_eq!(add3.params.iter().map(|p| p.name.as_str()).collect::<Vec<_>>(), vec!["a", "b", "c"]);
    let f2 = fn_by_name(&core, "f2").remove(0);
    assert_eq!(f2.params.len(), 2);
    // Partial application stays partial (M3b wraps a closure for it).
    let part = global_by_name(&core, "part").remove(0);
    match b(&part.init) {
        CoreExpr::App { args, .. } => {
            assert_eq!(args.len(), 1, "f2 1 stays a one-argument application");
        }
        other => panic!("part init: {other:?}"),
    }
    // An escaping lambda inside an argument survives as a Lambda node, and
    // the callee through a function-typed parameter is a value (indirect)
    // call — M3b's arity analysis refines it.
    let lambdas = collect_matching(&core, &|e| matches!(e, CoreExpr::Lambda { .. }));
    assert!(!lambdas.is_empty(), "the argument lambda must survive");
    match &lambdas[0] {
        CoreExpr::Lambda { params, .. } => assert_eq!(params.len(), 1),
        _ => unreachable!(),
    }
    let apply_fns = fn_by_name(&core, "apply");
    assert_eq!(apply_fns.len(), 1, "apply is monomorphic at its only use");
    let body = b(&apply_fns[0].body);
    match body {
        CoreExpr::App { callee: CoreCallee::Value { .. }, .. } => {}
        other => panic!("apply body should call through the parameter value: {other:?}"),
    }
    // Nested lambda: the outer parameter list is preserved per level.
    let nest = fn_by_name(&core, "nest").remove(0);
    assert_eq!(nest.params.len(), 1);
    assert!(matches!(b(&nest.body), CoreExpr::Lambda { .. }));
}

// ---------------------------------------------------------------------------
// Builtin targets + mangling (M5 handoff)
// ---------------------------------------------------------------------------

#[test]
fn builtin_targets_and_mangling() {
    let core = ok(
        "extern native_add : i8 -> i8 -> i8
let p1 = raw.peek8 4096
let m1 = List.map i8_to_u8
let e1 = native_add 1 2
let ef = native_add
let cv = i8_to_u8 3
let main = fun () -> ()",
    );
    // raw.peek8 → builtin target with the documented label.
    let peek = core.builtins.iter().find(|x| x.label == "ml8_ns_raw_peek8");
    assert!(peek.is_some(), "builtins: {:?}", core.builtins.iter().map(|x| &x.label).collect::<Vec<_>>());
    let p1 = global_by_name(&core, "p1").remove(0);
    match b(&p1.init) {
        CoreExpr::App { callee, args, .. } => match callee {
            CoreCallee::Builtin { builtin } => {
                assert_eq!(core.builtin_at(*builtin).label, "ml8_ns_raw_peek8");
                assert_eq!(args.len(), 1);
            }
            other => panic!("peek8 callee: {other:?}"),
        },
        other => panic!("p1 init: {other:?}"),
    }
    // List.map applied to a conversion value: both are builtin targets.
    let m1 = global_by_name(&core, "m1").remove(0);
    match b(&m1.init) {
        CoreExpr::App { callee, args, .. } => {
            match callee {
                CoreCallee::Builtin { builtin } => {
                    let bb = core.builtin_at(*builtin);
                    assert_eq!(bb.label, "ml8_ns_List_map");
                    assert_eq!(bb.ns.as_deref(), Some("List"));
                    assert_eq!(bb.member.as_deref(), Some("map"));
                }
                other => panic!("List.map callee: {other:?}"),
            }
            assert!(matches!(&args[0], CoreExpr::BuiltinRef { builtin, .. }
                if core.builtin_at(*builtin).label == "ml8_builtin_i8_to_u8"));
        }
        other => panic!("m1 init: {other:?}"),
    }
    // Extern: declaration table + direct call target.
    let ext = core.externs.iter().find(|x| x.label == "ml8_extern_native_add");
    assert!(ext.is_some(), "externs: {:?}", core.externs);
    let e1 = global_by_name(&core, "e1").remove(0);
    match b(&e1.init) {
        CoreExpr::App { callee, args, .. } => {
            match callee {
                CoreCallee::Extern { extern_id } => {
                    assert_eq!(core.externs[*extern_id as usize].label, "ml8_extern_native_add");
                }
                other => panic!("extern callee: {other:?}"),
            }
            assert_eq!(args.len(), 2, "the n-ary extern call keeps both arguments");
        }
        other => panic!("e1 init: {other:?}"),
    }
    // An extern used as a bare value is an ExternRef in its cell.
    let ef = global_by_name(&core, "ef").remove(0);
    match b(&ef.init) {
        CoreExpr::ExternRef { extern_id, .. } => {
            assert_eq!(core.externs[*extern_id as usize].label, "ml8_extern_native_add");
        }
        other => panic!("ef init: {other:?}"),
    }
    // A conversion applied lowers to Convert (an M4 primitive), not a call.
    let cv = global_by_name(&core, "cv").remove(0);
    assert!(matches!(b(&cv.init), CoreExpr::Convert { .. }));
}

// ---------------------------------------------------------------------------
// Startup ordering + entry points
// ---------------------------------------------------------------------------

#[test]
fn top_level_init_order() {
    let core = ok(
        "let mutable first : i8 = 0
let pv = None
let mutable second : i8 = 1
let pin (o : option i8) = o
let use1 = pin pv
let main = fun () -> ()",
    );
    let names: Vec<&str> = core.inits.iter().map(|&id| core.global_at(id).name.as_str()).collect();
    // Source order of the owning declarations; the polymorphic value's
    // instance initialiser runs at its declaration's position.
    assert_eq!(names, vec!["first", "pv", "second", "use1"], "inits: {names:?}");
}

#[test]
fn entry_points() {
    // Lambda main → a direct function entry.
    let core = ok(&with_main(""));
    match core.entry {
        Some(CoreEntry::Func(fid)) => assert_eq!(core.fn_at(fid).name, "main"),
        other => panic!("entry: {other:?}"),
    }
    // Alias main (`let main = run`) → the entry loads the cell and calls
    // indirectly through it.
    let core = ok("let run () = ()\nlet main = run\n");
    match core.entry {
        Some(CoreEntry::Global(gid)) => {
            let g = core.global_at(gid);
            assert_eq!(g.name, "main");
            assert!(matches!(b(&g.init), CoreExpr::FuncRef { .. }));
        }
        other => panic!("alias entry: {other:?}"),
    }
    // main with a parameter list is accepted too (unit -> unit shape).
    let core = ok("let main () = ()\n");
    match core.entry {
        Some(CoreEntry::Func(fid)) => assert_eq!(core.fn_at(fid).name, "main"),
        other => panic!("param main entry: {other:?}"),
    }
}

// ---------------------------------------------------------------------------
// Local polymorphic lets
// ---------------------------------------------------------------------------

#[test]
fn local_polymorphic_lets() {
    // A polymorphic local function specializes per concrete use; the two
    // instances share nothing with top-level bindings.
    let core = ok("let main = fun () ->
    let idl x = x
    let _p1 = idl 5
    let _p2 = idl true
    ()");
    let locals: Vec<_> = core
        .functions
        .iter()
        .filter(|f| matches!(f.kind, ml8::core::CoreFnKind::Local { .. }))
        .collect();
    assert_eq!(locals.len(), 2, "one instance per concrete type: {:?}", locals.iter().map(|f| &f.label).collect::<Vec<_>>());
    let labels: Vec<&str> = locals.iter().map(|f| f.label.as_str()).collect();
    assert!(labels.contains(&"ml8_loc_0_idl_i8"), "{labels:?}");
    assert!(labels.contains(&"ml8_loc_1_idl_bool"), "{labels:?}");

    // A polymorphic local VALUE form hoists one temp per instance at the
    // binding position; uses alias it.
    let core = ok(
        "let pin (o : option i8) = o
let main = fun () ->
    let nv = None
    let _q = pin nv
    ()",
    );
    let nv_lets = collect_matching(&core, &|e| matches!(e, CoreExpr::Let { name, .. } if name.starts_with("nv#")));
    assert_eq!(nv_lets.len(), 1, "one hoisted temp for the single instance");
    match &nv_lets[0] {
        CoreExpr::Let { value, .. } => {
            assert!(matches!(value.as_ref(), CoreExpr::CtorNullary { tag: 0, .. }), "None init: {value:?}");
        }
        _ => unreachable!(),
    }

    // Zero-use polymorphic locals emit nothing (the documented caveat).
    let core = ok("let main = fun () ->
    let unused_poly x = x
    ()");
    assert!(core.functions.iter().all(|f| !matches!(f.kind, ml8::core::CoreFnKind::Local { .. })));

    // An escaping local variable is concretised by the verified default
    // (unit — EqSafe-clean) and the instance registers that ADT shape.
    let core = ok("let main = fun () ->
    let nv = None
    let _t = (nv, nv)
    ()");
    let opt_unit = core.adts.iter().find(|a| {
        a.def_name == "option" && matches!(a.args.as_slice(), [CoreType::Unit])
    });
    assert!(
        opt_unit.is_some(),
        "the escaping variable defaults to unit: {:?}",
        core.adts.iter().map(|a| &a.def_name).collect::<Vec<_>>()
    );
}

// ---------------------------------------------------------------------------
// Parameter destructuring
// ---------------------------------------------------------------------------

#[test]
fn param_destructuring() {
    let core = ok(
        "type wrap = Wrap of i8
let f (a, b) = a + b
let h (Wrap w) = w + 1
let k x y = x + y
let _u = f (1, 2)
let _v = h (Wrap 3)
let _w = k 1 2
let main = fun () -> ()",
    );
    // Tuple pattern: ONE argument (arity preserved), destructured into entry
    // lets that bind the pattern variables.
    let f = fn_by_name(&core, "f").remove(0);
    assert_eq!(f.params.len(), 1, "a tuple parameter is one argument");
    assert!(matches!(f.params[0].ty, CoreType::Tuple(_)));
    let mut names = vec![];
    let mut cur = b(&f.body);
    while let CoreExpr::Let { name, body, .. } = cur {
        names.push(name.clone());
        cur = body;
    }
    assert_eq!(names, vec![".0", ".1"], "field extraction lets in order");
    assert!(matches!(cur, CoreExpr::Bin { .. }), "body after destructuring: {cur:?}");
    // The extracted locals carry the source binder names at the use sites.
    let vars = collect_in_expr(
        b(&f.body),
        &|e| matches!(e, CoreExpr::Var { name, .. } if name == "a" || name == "b"),
    );
    assert_eq!(vars.len(), 2, "both binders are referenced: {vars:?}");

    // Single-constructor ADT pattern: field extraction without a tag test
    // (irrefutable — M2 guarantees).
    let h = fn_by_name(&core, "h").remove(0);
    assert_eq!(h.params.len(), 1);
    match b(&h.body) {
        CoreExpr::Let { value, .. } => match value.as_ref() {
            CoreExpr::Project { kind: ml8::core::CoreProject::CtorField { index, .. }, .. } => {
                assert_eq!(*index, 0);
            }
            other => panic!("Wrap extraction: {other:?}"),
        },
        other => panic!("h body: {other:?}"),
    }

    // Plain variable parameters keep their names.
    let k = fn_by_name(&core, "k").remove(0);
    assert_eq!(k.params.iter().map(|p| p.name.as_str()).collect::<Vec<_>>(), vec!["x", "y"]);
}

// ---------------------------------------------------------------------------
// Recursion (let rec groups, self/mutual references)
// ---------------------------------------------------------------------------

#[test]
fn let_rec_mutual_instances() {
    let core = ok(
        "let rec evn n = if n = 0 then true else od (n - 1)
and od n = if n = 0 then false else evn (n - 1)
let r = evn 5
let main = fun () -> ()",
    );
    let evn = fn_by_name(&core, "evn");
    let od = fn_by_name(&core, "od");
    assert_eq!(evn.len(), 1);
    assert_eq!(od.len(), 1, "the mutually recursive member is reached through the body");
    // evn's body calls od directly (Func callee — stable label).
    let calls_od = collect_in_expr(evn[0].body.as_ref().unwrap(), &|e| {
        matches!(e, CoreExpr::App { callee: CoreCallee::Func { .. }, .. })
    });
    assert!(!calls_od.is_empty());
}

#[test]
fn polymorphic_let_rec_member_specializes() {
    // A let-rec member generalizes after the group: external uses instantiate
    // it per concrete type; the recursion inside shares the instance.
    let core = ok(
        "let rec plen xs = match xs with
    | [] -> 0
    | _ :: t -> 1 + plen t
let n1 = plen [1; 2]
let n2 = plen ['a'; 'b']
let main = fun () -> ()",
    );
    let plens = fn_by_name(&core, "plen");
    assert_eq!(plens.len(), 2, "one instance per element type: {:?}", plens.iter().map(|f| &f.label).collect::<Vec<_>>());
    assert!(plens.iter().any(|f| f.label == "ml8_fn_plen_i8"));
    assert!(plens.iter().any(|f| f.label == "ml8_fn_plen_char"));
    // The recursive call inside each body targets its own instance.
    for f in &plens {
        let self_calls = collect_in_expr(b(&f.body), &|e| {
            matches!(e, CoreExpr::App { callee: CoreCallee::Func { func }, .. } if *func == f.id)
        });
        assert!(!self_calls.is_empty(), "{} must recurse into itself", f.label);
    }
}

// ---------------------------------------------------------------------------
// Determinism + spans
// ---------------------------------------------------------------------------

#[test]
fn determinism_same_core_twice() {
    let src = "type shape = Circle of i8 | Rect of i8 * bool
let rec evn n = if n = 0 then true else od (n - 1)
and od n = if n = 0 then false else evn (n - 1)
let mutable cnt : i8 = 0
let id x = x
let xs = [id 1; id 2]
let describe o = match o with
    | Some x -> x + 1
    | None -> 0
let _d = describe (Some 1)
let s = \"shared\"
let t = (s, id 7)
let r = evn 3
let main = fun () -> (cnt <- cnt + 1)";
    let a = ok(src);
    let bb = ok(src);
    // Identical input lowers to a byte-identical Core (Debug-comparable:
    // deterministic ids, labels, table orders).
    assert_eq!(format!("{a:?}"), format!("{bb:?}"), "lowering must be deterministic");
}

#[test]
fn spans_preserved() {
    let src = "let f x = x + 42\nlet _u = f 1\nlet main = fun () -> ()\n";
    let plus_pos = src.find('+').unwrap();
    let core = ok(src);
    let f = fn_by_name(&core, "f").remove(0);
    // The binding span covers the declaration.
    assert!(f.span.start <= plus_pos && f.span.end >= plus_pos, "fn span {:?} vs source", f.span);
    // The literal keeps its source span.
    let lits = collect_in_expr(b(&f.body), &|e| matches!(e, CoreExpr::Int { value: 42, .. }));
    assert_eq!(lits.len(), 1);
    let lit_span = lits[0].span();
    let digits = src.find("42").unwrap();
    assert_eq!(lit_span.start, digits, "literal span must point at `42`");
    assert_eq!(lit_span.end, digits + 2);
}

// ---------------------------------------------------------------------------
// A realistic mixed program end-to-end
// ---------------------------------------------------------------------------

#[test]
fn mixed_program_lowers_end_to_end() {
    let core = ok(
        "type color = Red | Green | Blue

let rec sum_list xs =
    match xs with
    | [] -> 0
    | head :: tail -> head + sum_list tail

let describe c =
    match c with
    | Red -> \"red\"
    | Green -> \"green\"
    | Blue -> \"blue\"

let classify n =
    match n with
    | 0 -> \"zero\"
    | 1 -> \"one\"
    | _ -> \"many\"

let widened : i16 = i8_to_i16 7

let mutable counter : i8 = 0

let bump () = counter <- counter + 1

let mapped = List.map i8_to_u8 [1; 2; 3]

let piped = 5 |> i8_to_i16

let _s = sum_list [1; 2]

let _d = describe Red

let _cl = classify 0

extern native_noop : u8 -> unit

let main = fun () ->
    let idl x = x
    let _a = idl 5
    let _b = idl true
    (counter <- counter + 1;
     native_noop (raw.peek8 4096);
     ())",
    );
    // Every structural piece is present and labelled per the mangling table.
    assert_eq!(fn_by_name(&core, "sum_list").len(), 1);
    assert_eq!(fn_by_name(&core, "describe").len(), 1);
    assert_eq!(fn_by_name(&core, "classify").len(), 1);
    assert_eq!(global_by_name(&core, "widened").len(), 1);
    assert_eq!(global_by_name(&core, "counter").len(), 1);
    assert_eq!(global_by_name(&core, "mapped").len(), 1);
    assert_eq!(global_by_name(&core, "piped").len(), 1);
    assert!(core.externs.iter().any(|x| x.label == "ml8_extern_native_noop"));
    assert!(core.builtins.iter().any(|x| x.label == "ml8_ns_List_map"));
    assert!(core.builtins.iter().any(|x| x.label == "ml8_ns_raw_peek8"));
    assert!(core.statics.iter().any(|s| matches!(
        &s.data,
        ml8::core::CoreStaticData::Str(b) if b == b"red"
    )), "statics: {:?}", core.statics.iter().map(|s| &s.label).collect::<Vec<_>>());
    // Local instances of the polymorphic local let.
    let locals: Vec<_> = core
        .functions
        .iter()
        .filter(|f| matches!(f.kind, ml8::core::CoreFnKind::Local { .. }))
        .collect();
    assert_eq!(locals.len(), 2);
    // The entry is main.
    match core.entry {
        Some(CoreEntry::Func(fid)) => assert_eq!(core.fn_at(fid).name, "main"),
        other => panic!("entry: {other:?}"),
    }
}
// ===========================================================================
// M3b — closure conversion / arity analysis / tail marks / RC ownership
// (IMPLEMENTATION-PLAN M3 tasks 3–5, closure half; run through the full
// `ml8::compile_to_core` pipeline: lower → closure_convert → rc_pass).
// ===========================================================================

use ml8::core::{
    AdtInstId, CoreCallee as CC, CoreExpr as CE, CoreFnKind as CFK, CoreFnShape as CFS,
    CoreProject, DtorPlan, EqPlan, TailMark,
};

/// The full M3b pipeline: parse → typecheck → lower → closure → rc.
fn m3b(src: &str) -> CoreProgram {
    let decls = parse(src);
    let prog = typecheck_program(&decls).unwrap_or_else(|e| panic!("typecheck failed: {}", e.msg));
    ml8::compile_to_core(&prog).unwrap_or_else(|e| panic!("M3b pipeline failed: {}", e.msg))
}

/// Walk every expression of the final IR (function bodies + global initialisers),
/// including the M3b nodes (Retain/Release/Move/ClosureConstruct).
fn m3b_walk(e: &CE, f: &mut dyn FnMut(&CE)) {
    // ITERATIVE (explicit stack) — deep constructor chains from flat list
    // literals must never drive recursion in a test walker either (F4).
    let mut stack: Vec<&CE> = vec![e];
    while let Some(node) = stack.pop() {
        f(node);
        match node {
            CE::Assign { value, .. } => stack.push(value),
            CE::Let { value, body, .. } => {
                stack.push(body);
                stack.push(value);
            }
            CE::Sequence { lhs, rhs, .. } => {
                stack.push(rhs);
                stack.push(lhs);
            }
            CE::If { cond, then_branch, else_branch, .. } => {
                stack.push(else_branch);
                stack.push(then_branch);
                stack.push(cond);
            }
            CE::Match { arms, .. } => {
                for arm in arms.iter().rev() {
                    stack.push(&arm.body);
                }
            }
            CE::CtorConstruct { fields, .. } | CE::TupleConstruct { fields, .. } => {
                for x in fields.iter().rev() {
                    stack.push(x);
                }
            }
            CE::ClosureConstruct { captures, .. } => {
                for x in captures.iter().rev() {
                    stack.push(x);
                }
            }
            CE::App { args, .. } => {
                for x in args.iter().rev() {
                    stack.push(x);
                }
            }
            CE::Retain { value, .. } | CE::Release { value, .. } | CE::Move { value, .. } => stack.push(value),
            CE::Convert { value, .. } | CE::Not { value, .. } | CE::Neg { value, .. } => stack.push(value),
            CE::Bin { lhs, rhs, .. }
            | CE::ShortCircuit { lhs, rhs, .. }
            | CE::Eq { lhs, rhs, .. }
            | CE::Ord { lhs, rhs, .. } => {
                stack.push(rhs);
                stack.push(lhs);
            }
            _ => {}
        }
    }
}

/// Collect every matching expression in the final IR (functions by id, then
/// initialisers by `inits` order — the same order the passes walked).
fn m3b_collect(core: &CoreProgram, pred: &dyn Fn(&CE) -> bool) -> Vec<CE> {
    let mut out = vec![];
    for fun in &core.functions {
        if let Some(b) = &fun.body {
            m3b_walk(b, &mut |e| {
                if pred(e) {
                    out.push(e.clone());
                }
            });
        }
    }
    for gid in &core.inits {
        if let Some(i) = &core.global_at(*gid).init {
            m3b_walk(i, &mut |e| {
                if pred(e) {
                    out.push(e.clone());
                }
            });
        }
    }
    out
}

/// The Var local a Release node releases (panics otherwise).
fn released_local(e: &CE) -> ml8::core::LocalId {
    match e {
        CE::Release { value, .. } => match value.as_ref() {
            CE::Var { local, .. } => *local,
            other => panic!("release of a non-local: {other:?}"),
        },
        other => panic!("expected a Release node, got {other:?}"),
    }
}

/// The Var local inside a Retain/Move node.
fn op_local(e: &CE) -> ml8::core::LocalId {
    match e {
        CE::Retain { value, .. } | CE::Move { value, .. } => match value.as_ref() {
            CE::Var { local, .. } => *local,
            other => panic!("expected a local read, got {other:?}"),
        },
        other => panic!("expected a Retain/Move node, got {other:?}"),
    }
}

// ---------------------------------------------------------------------------
// Closure conversion / arity analysis
// ---------------------------------------------------------------------------

#[test]
fn m3b_saturated_direct_call_allocates_no_closure() {
    // A saturated use of a statically known function is a direct n-ary call:
    // no closure record anywhere in the program.
    let core = m3b("let add2 a b = a + b\nlet main = fun () -> let _u = add2 1 2 in ()");
    let cc = m3b_collect(&core, &|e| matches!(e, CE::ClosureConstruct { .. }));
    assert!(cc.is_empty(), "saturated program allocated closure records: {cc:?}");
    // The call site is a direct App with both args.
    let apps = m3b_collect(&core, &|e| matches!(e, CE::App { .. }));
    assert!(apps.iter().any(|e| matches!(
        e,
        CE::App { callee: CC::Func { .. }, args, .. } if args.len() == 2
    )), "no saturated direct call: {apps:?}");
    // No lambda survives anywhere.
    let lams = m3b_collect(&core, &|e| matches!(e, CE::Lambda { .. }));
    assert!(lams.is_empty());
}

#[test]
fn m3b_alias_binding_refines_to_direct_call() {
    // `let g = f in g 5`: the alias binding emits no code and the saturated
    // use stays a direct call (no record materialisation).
    let core = m3b(
        "let add2 a b = a + b\nlet main = fun () -> let g = add2 in let _u = g 1 2 in ()",
    );
    let cc = m3b_collect(&core, &|e| matches!(e, CE::ClosureConstruct { .. }));
    assert!(cc.is_empty(), "alias refinement allocated a record: {cc:?}");
    let direct = m3b_collect(&core, &|e| matches!(
        e,
        CE::App { callee: CC::Func { .. }, args, .. } if args.len() == 2
    ));
    assert_eq!(direct.len(), 1, "the aliased saturated call must be direct: {direct:?}");
}

#[test]
fn m3b_partial_application_builds_stage_record_and_wrapper() {
    // `add2 1` of arity 2 → a closure record whose code is the stage-1 unary
    // wrapper; applying it to 2 direct-calls `add2 1 2`.
    let core = m3b(
        "let add2 a b = a + b\nlet main = fun () -> let p = add2 1 in let _q = p 2 in ()",
    );
    let recs = m3b_collect(&core, &|e| matches!(e, CE::ClosureConstruct { .. }));
    assert_eq!(recs.len(), 1, "exactly one record (the partial application): {recs:?}");
    let code = match &recs[0] {
        CE::ClosureConstruct { code, captures, .. } => {
            assert_eq!(captures.len(), 1, "the given argument is the capture");
            *code
        }
        _ => unreachable!(),
    };
    let w = core.fn_at(code);
    assert!(matches!(w.kind, CFK::Wrapper { .. }), "record code is a wrapper: {:?}", w.kind);
    assert_eq!(w.abi.shape, CFS::Closure);
    // The unary convention: exactly [env, x].
    let names: Vec<&str> = w.params.iter().map(|p| p.name.as_str()).collect();
    assert_eq!(names, vec!["_env", "x"], "wrapper params: {names:?}");
    assert_eq!(w.abi.arity, 2);
    // The wrapper body: a saturated DIRECT TAIL call with the capture read + x.
    let body = w.body.as_ref().expect("wrapper body");
    let mut found = None;
    m3b_walk(body, &mut |e| {
        if let CE::App { callee, args, tail, .. } = e {
            if matches!(callee, CC::Func { .. }) && args.len() == 2 {
                found = Some((*tail, args.clone()));
            }
        }
    });
    let (tail, args) = found.expect("wrapper saturates with a direct call");
    assert_eq!(tail, TailMark::DirectTail, "the saturating call is the wrapper's tail");
    // args = [capture read from env (the RC pass temps dangerous reads), x].
    assert!(
        matches!(&args[1], CE::Var { name, .. } if name == "x")
            || matches!(&args[1], CE::Move { value, .. } if matches!(value.as_ref(), CE::Var { name, .. } if name == "x")),
        "unexpected second arg: {:?}",
        args[1]
    );
    // The capture read (Project ClosureField 0) lives in the wrapper body —
    // inline or inside the RC temp that carries it into the call.
    let mut proj = false;
    m3b_walk(body, &mut |e| {
        if matches!(e, CE::Project { kind: CoreProject::ClosureField { index: 0 }, .. }) {
            proj = true;
        }
    });
    assert!(proj, "the wrapper reads its capture from the env cell: {:?}", body);
    // The capture layout: one i8 at payload offset 2.
    assert_eq!(w.abi.captures.len(), 1);
    assert_eq!(w.abi.captures[0].offset, 2);
    assert!(!w.abi.captures[0].is_pointer);
    // The application of `p` is an indirect call (the record is not refined).
    let indirect = m3b_collect(&core, &|e| matches!(
        e,
        CE::App { callee: CC::Value { .. }, tail: TailMark::NonTail, .. }
    ));
    assert!(!indirect.is_empty(), "applying the partial-application record is indirect");
}

#[test]
fn m3b_escaping_function_gets_staged_unary_wrappers() {
    // A bare escaping function materialises a stage-0 record; for arity 2 the
    // stage-0 wrapper builds the stage-1 record (staged unary convention),
    // and the stage-1 wrapper saturates with a direct call.
    let core = m3b(
        "let add2 a b = a + b\nlet take f = f\nlet main = fun () -> let h = add2 in let _t = take h in ()",
    );
    // Records in main's body only (wrapper bodies build the next stages).
    let main_f = fn_by_name(&core, "main").remove(0);
    let mut recs = vec![];
    m3b_walk(main_f.body.as_ref().expect("body"), &mut |e| {
        if matches!(e, CE::ClosureConstruct { .. }) {
            recs.push(e.clone());
        }
    });
    assert_eq!(recs.len(), 1, "the escaping function materialises one record: {recs:?}");
    let code0 = match &recs[0] {
        CE::ClosureConstruct { code, captures, .. } => {
            assert!(captures.is_empty(), "a closed top-level target captures nothing");
            *code
        }
        _ => unreachable!(),
    };
    let w0 = core.fn_at(code0);
    assert!(matches!(w0.kind, CFK::Wrapper { .. }));
    assert!(w0.label.contains("_0"), "stage-0 wrapper label: {}", w0.label);
    // Stage 0 (p+1 < n): builds the stage-1 record with the parameter as
    // capture (the RC pass wraps the value exit in a release Let — walk it).
    let w0body: &CE = w0.body.as_ref().expect("body");
    let mut found1 = None;
    m3b_walk(w0body, &mut |e| {
        if let CE::ClosureConstruct { code, captures, .. } = e {
            assert_eq!(captures.len(), 1, "stage-1 record captures the parameter");
            found1 = Some(*code);
        }
    });
    let code1 = found1.expect("stage-0 wrapper must build the next stage's record");
    let w1 = core.fn_at(code1);
    assert!(w1.label.contains("_1"), "stage-1 wrapper label: {}", w1.label);
    // Stage 1 (p+1 == n): the saturating direct tail call.
    let mut sat = None;
    m3b_walk(w1.body.as_ref().expect("body"), &mut |e| {
        if let CE::App { callee: CC::Func { .. }, args, tail: TailMark::DirectTail, .. } = e {
            if args.len() == 2 {
                sat = Some(true);
            }
        }
    });
    assert!(sat.is_some(), "stage-1 wrapper saturates directly: {:?}", w1.body);
}

#[test]
fn m3b_unary_escape_wrapper_calls_directly() {
    // An arity-1 escaping function: the stage-0 wrapper directly calls it.
    let core = m3b(
        "let inc x = x + 1\nlet take f = f\nlet main = fun () -> let _t = take inc in ()",
    );
    let recs = m3b_collect(&core, &|e| matches!(e, CE::ClosureConstruct { .. }));
    assert_eq!(recs.len(), 1);
    let code = match &recs[0] {
        CE::ClosureConstruct { code, .. } => *code,
        _ => unreachable!(),
    };
    let w = core.fn_at(code);
    let mut direct = None;
    m3b_walk(w.body.as_ref().expect("body"), &mut |e| {
        if let CE::App { callee: CC::Func { .. }, args, tail: TailMark::DirectTail, .. } = e {
            if args.len() == 1 {
                direct = Some(true);
            }
        }
    });
    assert!(direct.is_some(), "unary stage-0 wrapper direct-calls: {:?}", w.body);
}

#[test]
fn m3b_nested_lambda_lifted_with_captures() {
    // A nested lambda lifts to its own instance; its free variable becomes a
    // leading parameter with the SAME LocalId; the value node is a closure
    // record carrying the capture. No Lambda survives.
    let core = m3b(
        "let take f = f\nlet main = fun () ->\n    let k = 5\n    let addk = fun x -> x + k\n    let _a = addk 3\n    let _t = take addk\n    ()",
    );
    let lams = m3b_collect(&core, &|e| matches!(e, CE::Lambda { .. }));
    assert!(lams.is_empty(), "no un-lifted lambdas: {lams:?}");
    let lifted: Vec<&ml8::core::CoreFn> = core
        .functions
        .iter()
        .filter(|f| matches!(f.kind, CFK::Lifted { .. }))
        .collect();
    assert_eq!(lifted.len(), 1, "one lifted instance: {:?}", lifted.iter().map(|f| &f.label).collect::<Vec<_>>());
    let lf = lifted[0];
    // Params: [free var k, original x] — the free var keeps its LocalId.
    assert_eq!(lf.params.len(), 2);
    assert_eq!(lf.params[0].name, "k");
    assert_eq!(lf.params[1].name, "x");
    assert_eq!(lf.abi.shape, CFS::Direct, "a lifted function is direct (saturated uses allocate nothing)");
    // The call site prepends the free-var cell: 2 args, direct, no record for
    // the saturated use itself... (the `let addk = ...` binding materialises
    // the record because addk is bound as a value; the call then goes through
    // it — what matters: no Lambda and the capture is explicit.)
    let recs = m3b_collect(&core, &|e| matches!(e, CE::ClosureConstruct { .. }));
    assert!(!recs.is_empty(), "the lambda value is a closure record");
    // The record's code wrapper reads the capture from the env cell.
    let code = match &recs[0] {
        CE::ClosureConstruct { code, .. } => *code,
        _ => unreachable!(),
    };
    let w = core.fn_at(code);
    assert!(matches!(w.kind, CFK::Wrapper { .. }));
    let mut proj = false;
    m3b_walk(w.body.as_ref().expect("body"), &mut |e| {
        if matches!(e, CE::Project { kind: CoreProject::ClosureField { index: 0 }, .. }) {
            proj = true;
        }
    });
    assert!(proj, "the wrapper reads its capture from the env cell");
}

#[test]
fn m3b_saturated_lambda_alias_allocates_nothing() {
    // `let g = fun x y -> ... in g 1 2`: the tracked stage-0 instance refines
    // the saturating application to a direct call, and the dead record binding
    // is eliminated — zero closure records in the program.
    let core = m3b(
        "let main = fun () -> let g = fun x y -> x + y in let _u = g 1 2 in ()",
    );
    let cc = m3b_collect(&core, &|e| matches!(e, CE::ClosureConstruct { .. }));
    assert!(cc.is_empty(), "a saturated lambda alias must allocate nothing: {cc:?}");
    let lifted: Vec<&ml8::core::CoreFn> = core
        .functions
        .iter()
        .filter(|f| matches!(f.kind, CFK::Lifted { .. }))
        .collect();
    assert_eq!(lifted.len(), 1);
    let lf = lifted[0];
    assert_eq!(lf.params.len(), 2);
    // The direct call passes both args to the lifted instance.
    let direct = m3b_collect(&core, &|e| matches!(
        e,
        CE::App { callee: CC::Func { func }, args, .. } if args.len() == 2 && *func == lf.id
    ));
    assert_eq!(direct.len(), 1, "the refined call targets the lifted instance");
}

#[test]
fn m3b_higher_order_argument_is_a_closure_record() {
    // A lambda passed as an argument becomes a closure record; the saturated
    // builtin call stays direct.
    let core = m3b(
        "let main = fun () -> let _u = List.map (fun x -> x + 1) [1; 2] in ()",
    );
    let recs = m3b_collect(&core, &|e| matches!(e, CE::ClosureConstruct { .. }));
    assert_eq!(recs.len(), 1, "the lambda argument is the record");
    let apps = m3b_collect(&core, &|e| matches!(e, CE::App { callee: CC::Builtin { .. }, .. }));
    assert_eq!(apps.len(), 1, "the builtin call stays direct");
    match &apps[0] {
        CE::App { args, .. } => {
            assert_eq!(args.len(), 2);
            // Arg 0 is the record (possibly moved through a temp by the RC
            // pass): unwrap Move/Retain to the Var.
            let inner = match &args[0] {
                CE::Move { value, .. } | CE::Retain { value, .. } => value.as_ref(),
                other => other,
            };
            assert!(matches!(inner, CE::Var { .. }), "arg 0: {:?}", args[0]);
        }
        _ => unreachable!(),
    }
    let lifted: Vec<&ml8::core::CoreFn> = core
        .functions
        .iter()
        .filter(|f| matches!(f.kind, CFK::Lifted { .. }))
        .collect();
    assert_eq!(lifted.len(), 1);
}

#[test]
fn m3b_builtin_partial_application_staged() {
    // `List.map f` (1 of 2 args) → a stage-1 builtin wrapper; the saturated
    // `List.fold_left f z xs` stays a direct 3-arg builtin call.
    let core = m3b(
        "let main = fun () ->\n    let g = List.map (fun x -> x + 1)\n    let _h = List.fold_left (fun a b -> a + b) 0 [1; 2]\n    ()",
    );
    let wrap_b: Vec<&ml8::core::CoreFn> = core
        .functions
        .iter()
        .filter(|f| f.label.starts_with("ml8_wrap_b"))
        .collect();
    assert!(!wrap_b.is_empty(), "a builtin stage wrapper was generated: {:?}", core.functions.iter().map(|f| &f.label).collect::<Vec<_>>());
    let w = wrap_b[0];
    assert_eq!(w.abi.shape, CFS::Closure);
    assert_eq!(w.params.len(), 2);
    // Its saturating body direct-calls the builtin label.
    let mut sat = false;
    m3b_walk(w.body.as_ref().expect("body"), &mut |e| {
        if let CE::App { callee: CC::Builtin { .. }, args, tail: TailMark::DirectTail, .. } = e {
            if args.len() == 2 {
                sat = true;
            }
        }
    });
    assert!(sat, "the builtin wrapper saturates directly");
    // The fold_left call: direct, 3 args.
    let fold = m3b_collect(&core, &|e| matches!(
        e,
        CE::App { callee: CC::Builtin { .. }, args, .. } if args.len() == 3
    ));
    assert_eq!(fold.len(), 1, "saturated builtin call stays direct");
}

#[test]
fn m3b_extern_saturated_direct_and_escape_wrapped() {
    let core = m3b(
        "extern ext1 : i8 -> i8\nlet take f = f\nlet main = fun () ->\n    let _a = ext1 5\n    let _t = take ext1\n    ()",
    );
    // Saturated extern call in main: direct. (The escaping wrapper's own
    // saturating body also direct-calls the extern — counted separately.)
    let main_f = fn_by_name(&core, "main").remove(0);
    let mut direct = vec![];
    m3b_walk(main_f.body.as_ref().expect("body"), &mut |e| {
        if matches!(e, CE::App { callee: CC::Extern { .. }, .. }) {
            direct.push(e.clone());
        }
    });
    assert_eq!(direct.len(), 1, "the saturated extern call stays direct: {direct:?}");
    // Escaping extern: a stage-0 wrapper record (in main's body).
    let mut recs = vec![];
    m3b_walk(main_f.body.as_ref().expect("body"), &mut |e| {
        if matches!(e, CE::ClosureConstruct { .. }) {
            recs.push(e.clone());
        }
    });
    assert_eq!(recs.len(), 1, "the escaping extern materialises one record: {recs:?}");
    let code = match &recs[0] {
        CE::ClosureConstruct { code, .. } => *code,
        _ => unreachable!(),
    };
    let w = core.fn_at(code);
    assert!(w.label.starts_with("ml8_wrap_x"), "extern wrapper label: {}", w.label);
    assert_eq!(w.abi.shape, CFS::Closure);
}

#[test]
fn m3b_local_instance_free_vars_become_leading_params() {
    // A polymorphic local instance whose body references an enclosing local:
    // the free var becomes a leading parameter (same LocalId) and every call
    // site prepends its value — saturated, direct, no allocation.
    let core = m3b(
        "let main = fun () ->\n    let k = 5\n    let poly g = (g, k)\n    let _u = poly 3\n    let _v = poly 'c'\n    ()",
    );
    let locals: Vec<&ml8::core::CoreFn> = core
        .functions
        .iter()
        .filter(|f| matches!(f.kind, CFK::Local { .. }))
        .collect();
    assert_eq!(locals.len(), 2, "one instance per concrete type");
    for lf in &locals {
        // Params: [k (free var), g].
        assert_eq!(lf.params.len(), 2, "{}: {:?}", lf.label, lf.params.iter().map(|p| &p.name).collect::<Vec<_>>());
        assert_eq!(lf.params[0].name, "k");
        assert_eq!(lf.abi.shape, CFS::Direct);
    }
    // Call sites prepend the free-var cell (2 args each, direct).
    let calls = m3b_collect(&core, &|e| matches!(
        e,
        CE::App { callee: CC::Func { .. }, args, .. } if args.len() == 2
    ));
    assert_eq!(calls.len(), 2, "both calls are the prepended direct calls: {calls:?}");
    // No closure records: local instances never allocate for saturated uses.
    let cc = m3b_collect(&core, &|e| matches!(e, CE::ClosureConstruct { .. }));
    assert!(cc.is_empty(), "saturated local-instance calls allocate nothing: {cc:?}");
}

#[test]
fn m3b_no_frontend_nodes_survive() {
    // The final IR contains only function definitions + closure-creation
    // nodes + direct/indirect calls (+ RC ops): no Lambda / *Ref nodes.
    let core = m3b(
        "let add2 a b = a + b\nlet main = fun () ->\n    let p = add2 1\n    let _q = p 2\n    let _r = List.map (fun x -> x + 1) [1]\n    ()",
    );
    let bad = m3b_collect(&core, &|e| {
        matches!(
            e,
            CE::Lambda { .. } | CE::FuncRef { .. } | CE::BuiltinRef { .. } | CE::ExternRef { .. }
        )
    });
    assert!(bad.is_empty(), "frontend nodes survived: {bad:?}");
}

// ---------------------------------------------------------------------------
// Tail-call marks
// ---------------------------------------------------------------------------

#[test]
fn m3b_tail_marks_self_mutual_indirect() {
    let core = m3b(
        "let rec go n = if n = 0 then 0 else go (n - 1)\nlet rec even n = if n = 0 then true else odd (n - 1)\nand odd n = if n = 0 then false else even (n - 1)\nlet ap f x = f x\nlet main = fun () -> let _a = ap (fun x -> x) 5 in let _b = go 3 in let _c = even 4 in ()",
    );
    let go = fn_by_name(&core, "go").remove(0);
    let mut self_tail = false;
    m3b_walk(go.body.as_ref().expect("body"), &mut |e| {
        if let CE::App { callee: CC::Func { func }, tail: TailMark::DirectTail, .. } = e {
            if *func == go.id {
                self_tail = true;
            }
        }
    });
    assert!(self_tail, "self tail call marked DirectTail");
    let even = fn_by_name(&core, "even").remove(0);
    let odd = fn_by_name(&core, "odd").remove(0);
    let mut mutual = false;
    m3b_walk(even.body.as_ref().expect("body"), &mut |e| {
        if let CE::App { callee: CC::Func { func }, tail: TailMark::DirectTail, .. } = e {
            if *func == odd.id {
                mutual = true;
            }
        }
    });
    assert!(mutual, "mutual tail call marked DirectTail");
    // Indirect tail call: `ap`'s body applies its closure param in tail position.
    let ap = fn_by_name(&core, "ap").remove(0);
    let mut indirect = false;
    m3b_walk(ap.body.as_ref().expect("body"), &mut |e| {
        if let CE::App { callee: CC::Value { .. }, tail: TailMark::IndirectTail, .. } = e {
            indirect = true;
        }
    });
    assert!(indirect, "closure tail call marked IndirectTail");
    // Wrapper saturations are tail calls too.
    let wraps: Vec<&ml8::core::CoreFn> = core
        .functions
        .iter()
        .filter(|f| matches!(f.kind, CFK::Wrapper { .. }))
        .collect();
    assert!(!wraps.is_empty());
}

#[test]
fn m3b_tail_marks_through_if_let_sequence_match() {
    // Explicit per-position tail marks: a call in tail position of a function
    // body — through an `if` branch, a `let` body, a sequence RHS or a match
    // arm — is marked; the same call in operand/value/condition position is
    // NonTail. (F7: the previous version of this test asserted a vacuous
    // `|| true`; the marks are now pinned per position.)
    let core = m3b(
        "let f1 x = x
let if_tail c x = if c then f1 x else f1 x
let let_tail x = let t = 1 in f1 t
let seq_tail x = (() ; f1 x)
let match_tail o = match o with | Some v -> f1 v | None -> 0
let non_tail_ops x = f1 (f1 x)
let non_tail_letval x = let t = f1 x in t
let non_tail_cond c x = if c then 1 else 2
let main = fun () ->
    let _a = if_tail true 1
    let _b = let_tail 2
    let _c = seq_tail 3
    let _d = match_tail (Some 4)
    let _e = non_tail_ops 5
    let _f = non_tail_letval 6
    let _g = non_tail_cond true 7
    ()",
    );
    let marks = |fname: &str| -> Vec<TailMark> {
        let f = fn_by_name(&core, fname).remove(0);
        let body = f.body.as_ref().expect("body").clone();
        let mut out = vec![];
        m3b_walk(&body, &mut |e| {
            if let CE::App { callee: CC::Func { .. }, args, tail, .. } = e {
                if args.len() == 1 {
                    out.push(*tail);
                }
            }
        });
        out
    };
    // Tail positions: every f1-call in the body is a marked tail call.
    assert_eq!(marks("if_tail"), vec![TailMark::DirectTail, TailMark::DirectTail], "if branches");
    assert_eq!(marks("let_tail"), vec![TailMark::DirectTail], "let body");
    assert_eq!(marks("seq_tail"), vec![TailMark::DirectTail], "sequence RHS");
    assert_eq!(marks("match_tail"), vec![TailMark::DirectTail], "match arm");
    // `f1 (f1 x)`: the inner call is an operand (NonTail); the outer call is
    // the function body's tail result (DirectTail) — walk order: value first.
    assert_eq!(
        marks("non_tail_ops"),
        vec![TailMark::NonTail, TailMark::DirectTail],
        "operand NonTail, body-tail DirectTail"
    );
    assert_eq!(marks("non_tail_letval"), vec![TailMark::NonTail], "let value");
    // A condition-only function has no calls at all.
    assert!(marks("non_tail_cond").is_empty());
}

#[test]
fn m3b_tail_call_to_builtin_marked_direct_tail() {
    let core = m3b("let len_of xs = List.length xs\nlet main = fun () -> let _u = len_of [1] in ()");
    let f = fn_by_name(&core, "len_of").remove(0);
    let mut marked = false;
    m3b_walk(f.body.as_ref().expect("body"), &mut |e| {
        if let CE::App { callee: CC::Builtin { .. }, tail: TailMark::DirectTail, .. } = e {
            marked = true;
        }
    });
    assert!(marked, "a tail call to a builtin target is DirectTail");
}

// ---------------------------------------------------------------------------
// Frame padding / ABI metadata
// ---------------------------------------------------------------------------

#[test]
fn m3b_frame_padding_is_the_max_outgoing_arg_list() {
    // 32-bit args take two cells; the padding requirement is the maximum over
    // all call sites (tail or not); an indirect call adds the env cell.
    let core = m3b(
        "let s32 (a : u32) (b : u32) (c : u32) = a + b + c\nlet pad (x : u32) = s32 x x x\nlet ap f y = f y\nlet main = fun () -> let _u = pad 1 in let _v = ap (fun z -> z) 2 in ()",
    );
    let pad = fn_by_name(&core, "pad").remove(0);
    assert_eq!(pad.abi.max_out_args, 6, "three u32 args = six cells");
    let ap = fn_by_name(&core, "ap").remove(0);
    assert_eq!(ap.abi.max_out_args, 2, "indirect tail call: env cell + one arg");
    // saves_hl: pad's only call is non-tail (it feeds the Bin) → true... wait:
    // `s32 x x x` is the body's whole value → tail-marked → tail-only.
    assert!(!pad.abi.saves_hl, "a tail-only function does not save HL");
    let go = m3b("let rec loop n = if n = 0 then 0 else loop (n - 1)\nlet main = fun () -> let _u = loop 5 in ()");
    let l = fn_by_name(&go, "loop").remove(0);
    assert!(!l.abi.saves_hl, "tail-recursive loop saves no HL");
    let mixed = m3b("let id8 x = x\nlet two a b = id8 a + id8 b\nlet main = fun () -> let _u = two 1 2 in ()");
    let t = fn_by_name(&mixed, "two").remove(0);
    assert!(t.abi.saves_hl, "non-tail calls save HL");
}

#[test]
fn m3b_arity_and_frame_cells() {
    let core = m3b(
        "let add2 a b = a + b\nlet main = fun () ->\n    let y = [1]\n    let _u = add2 1 2\n    ()",
    );
    let main = fn_by_name(&core, "main").remove(0);
    assert_eq!(main.abi.arity, 1, "main takes the unit param");
    // frame_cells counts the distinct binders: param + let temps + y + _u.
    assert!(main.abi.frame_cells >= 2, "frame_cells covers the binders: {}", main.abi.frame_cells);
    let add2 = fn_by_name(&core, "add2").remove(0);
    assert_eq!(add2.abi.arity, 2);
    assert_eq!(add2.abi.shape, CFS::Direct);
    assert!(add2.abi.captures.is_empty(), "a direct function has no record captures");
}

#[test]
fn m3b_capture_layout_packs_naturally_after_code() {
    // A wrapper with mixed captures: code occupies payload+0..1, then the
    // captures pack with no alignment padding (byte-granular heap).
    let core = m3b(
        "let mk2 p q = fun y -> (p, q)\nlet take f = f\nlet main = fun () ->\n    let r = mk2 1 [2]\n    let _t = take r\n    ()",
    );
    // Find the wrapper whose record has 2 captures (p: i8 scalar, q: list).
    let wraps: Vec<&ml8::core::CoreFn> = core
        .functions
        .iter()
        .filter(|f| matches!(f.kind, CFK::Wrapper { .. }) && f.abi.captures.len() == 2)
        .collect();
    assert!(!wraps.is_empty(), "a two-capture wrapper exists");
    let w = wraps[0];
    let caps = &w.abi.captures;
    assert_eq!(caps[0].offset, 2, "first capture right after code");
    assert_eq!(caps[0].size, 1);
    assert!(!caps[0].is_pointer);
    assert_eq!(caps[1].offset, 3, "no alignment padding (byte-granular)");
    assert_eq!(caps[1].size, 2);
    assert!(caps[1].is_pointer, "the list capture is a pointer");
}

// ---------------------------------------------------------------------------
// RC ownership: moves, retains, releases, globals
// ---------------------------------------------------------------------------

#[test]
fn m3b_move_on_last_use_no_retain() {
    // A heap value consumed exactly once in a universal position moves:
    // no Retain around the use, no Release for the binder.
    let core = m3b(
        "let f x = x\nlet main = fun () ->\n    let y = [1]\n    let _r = f y\n    ()",
    );
    let retains = m3b_collect(&core, &|e| matches!(e, CE::Retain { .. }));
    let moves = m3b_collect(&core, &|e| matches!(e, CE::Move { .. }));
    assert!(moves.iter().any(|e| matches!(e, CE::Move { value, .. } if matches!(value.as_ref(), CE::Var { name, .. } if name == "y"))), "y moved into the call: {moves:?}");
    assert!(!retains.iter().any(|e| matches!(e, CE::Retain { value, .. } if matches!(value.as_ref(), CE::Var { name, .. } if name == "y"))), "move-on-last-use emitted no retain: {retains:?}");
    // y's obligation was consumed by the move: no release of y anywhere.
    let rels = m3b_collect(&core, &|e| matches!(e, CE::Release { .. }));
    assert!(!rels.iter().any(|e| released_local(e) == moved_local(moves.iter().find(|m| matches!(m, CE::Move { value, .. } if matches!(value.as_ref(), CE::Var { name, .. } if name == "y"))).expect("move"))), "the moved binder is not released: {rels:?}");
}

fn moved_local(e: &CE) -> ml8::core::LocalId {
    match e {
        CE::Move { .. } | CE::Retain { .. } => op_local(e),
        CE::Var { local, .. } => *local,
        other => panic!("expected a local-bearing node: {other:?}"),
    }
}

#[test]
fn m3b_aliasing_retains_and_last_use_moves() {
    // `f y; f y`: the first use retains (aliasing), the last moves.
    let core = m3b(
        "let f x = x\nlet main = fun () ->\n    let y = [1]\n    let _a = f y\n    let _b = f y\n    ()",
    );
    let retains_y = m3b_collect(&core, &|e| matches!(
        e,
        CE::Retain { value, .. } if matches!(value.as_ref(), CE::Var { name, .. } if name == "y")
    ));
    let moves_y = m3b_collect(&core, &|e| matches!(
        e,
        CE::Move { value, .. } if matches!(value.as_ref(), CE::Var { name, .. } if name == "y")
    ));
    assert_eq!(retains_y.len(), 1, "one aliasing retain: {retains_y:?}");
    assert_eq!(moves_y.len(), 1, "the last use moves: {moves_y:?}");
}

#[test]
fn m3b_branch_uses_retain_and_release_per_path() {
    // Branch-local uses are non-universal: they retain (never move), and an
    // exit-position If releases the binder on BOTH branch tails (snapshot /
    // restore — no path leaks, none double-frees).
    let core = m3b(
        "let f x = ()\nlet g x = ()\nlet use2 c y = if c then f y else g y\nlet main = fun () -> let _u = use2 true [1] in ()",
    );
    let use2 = fn_by_name(&core, "use2").remove(0);
    let body = use2.body.as_ref().expect("body").clone();
    let rels: Vec<_> = m3b_collect_expr(&body, &|e| matches!(e, CE::Release { .. }));
    // Both branch tails carry a release of the param binder.
    assert_eq!(rels.len(), 2, "each branch tail releases: {rels:?}");
    let ys: std::collections::HashSet<ml8::core::LocalId> = rels.iter().map(|e| released_local(e)).collect();
    assert_eq!(ys.len(), 1, "both releases target the same binder: {ys:?}");
    // No move of the param inside the branches (non-universal).
    let moves = m3b_collect_expr(&body, &|e| matches!(e, CE::Move { .. }));
    assert!(moves.is_empty(), "branch uses never move: {moves:?}");
}

fn m3b_collect_expr(e: &CE, pred: &dyn Fn(&CE) -> bool) -> Vec<CE> {
    let mut out = vec![];
    m3b_walk(e, &mut |x| {
        if pred(x) {
            out.push(x.clone());
        }
    });
    out
}

#[test]
fn m3b_region_tail_releases_once_for_branchy_value() {
    // The same branchy If NOT in tail position (inside a let value): the
    // binder is released once at the region tail, not per branch.
    let core = m3b(
        "let f x = ()\nlet g x = ()\nlet main = fun () ->\n    let y = [1]\n    let _u = (if true then f y else g y)\n    ()",
    );
    let main = fn_by_name(&core, "main").remove(0);
    let body = main.body.as_ref().expect("body").clone();
    let rels = m3b_collect_expr(&body, &|e| matches!(e, CE::Release { .. }));
    assert_eq!(rels.len(), 1, "one release at the region tail: {rels:?}");
}

#[test]
fn m3b_global_read_owned_copy_and_assign_order() {
    // Heap-typed global read in an owning position → Retain{GlobalRead};
    // assignment rewrites to the §3.3 order: RHS evaluated into a temp,
    // old cell value released, new value stored.
    let core = m3b(
        "let mutable g : list i8 = []\nlet main = fun () ->\n    let _a = g\n    (g <- [1; 2]); ()",
    );
    // The read retains.
    let retains = m3b_collect(&core, &|e| matches!(
        e,
        CE::Retain { value, .. } if matches!(value.as_ref(), CE::GlobalRead { .. })
    ));
    assert!(!retains.is_empty(), "the heap-typed global read yields an owned copy");
    // The assignment rewrite: Let{temp, rhs, Sequence{Release{GlobalRead}, Assign}}.
    let mut found_rewrite = false;
    for fun in &core.functions {
        if let Some(b) = &fun.body {
            let mut walk_outer = |e: &CE| {
                if let CE::Let { value, body, .. } = e {
                    if let CE::Sequence { lhs, rhs, .. } = body.as_ref() {
                        let rel_ok = matches!(lhs.as_ref(), CE::Release { value, .. } if matches!(value.as_ref(), CE::GlobalRead { .. }));
                        let store_ok = matches!(rhs.as_ref(), CE::Assign { .. });
                        let rhs_ok = matches!(value.as_ref(), CE::CtorConstruct { .. });
                        if rel_ok && store_ok && rhs_ok {
                            found_rewrite = true;
                        }
                    }
                }
            };
            m3b_walk(b, &mut walk_outer);
        }
    }
    assert!(found_rewrite, "the assignment follows the §3.3 order (RHS temp, release old, store)");
}

#[test]
fn m3b_assign_self_reads_old_value_first() {
    // `g <- g`: the RHS read retains the old value BEFORE the release — the
    // fixture's ordering witness (RC ordering per IMPLEMENTATION-PLAN M3 task 5).
    let core = m3b(
        "let mutable g : list i8 = [1]\nlet main = fun () -> (g <- g); ()",
    );
    // Structurally: the Let temp's value is the Retain{GlobalRead}, and the
    // release of the old cell value sits in the sequence AFTER it.
    let main = fn_by_name(&core, "main").remove(0);
    let body = main.body.as_ref().expect("body").clone();
    let mut seen = false;
    m3b_walk(&body, &mut |e| {
        if let CE::Let { value, body, .. } = e {
            let retains_old = matches!(
                value.as_ref(),
                CE::Retain { value, .. } if matches!(value.as_ref(), CE::GlobalRead { .. })
            );
            if retains_old {
                if let CE::Sequence { lhs, .. } = body.as_ref() {
                    if matches!(
                        lhs.as_ref(),
                        CE::Release { value, .. } if matches!(value.as_ref(), CE::GlobalRead { .. })
                    ) {
                        seen = true;
                    }
                }
            }
        }
    });
    assert!(seen, "g <- g retains the old value, then releases, then stores");
}

#[test]
fn m3b_static_rc0_uniform_ops_and_immediates_have_none() {
    // String literals and nullary static blocks (payload types) take the
    // uniform ops (runtime no-ops while rc == 0); all-nullary ADT immediates
    // take no ops at all.
    let core = m3b(
        "type col = Red | Green | Blue\nlet main = fun () ->\n    let _s = String.length \"abc\"\n    let _e = Red\n    ()",
    );
    // The string literal argument carries a Retain (static rc = 0 → no-op).
    let str_retain = m3b_collect(&core, &|e| matches!(
        e,
        CE::Retain { value, .. } if matches!(value.as_ref(), CE::Str { .. })
    ));
    assert!(!str_retain.is_empty(), "static string literals take the uniform retain");
    // col is all-nullary → immediate: no ops on its values.
    let imm = core.adts.iter().find(|a| a.def_name == "col");
    assert!(imm.is_some(), "col instance registered");
    let imm = imm.unwrap();
    assert!(imm.immediate, "col is an immediate (tag bytes)");
    let no_ops = m3b_collect(&core, &|e| {
        matches!(e, CE::Retain { ty, .. } | CE::Release { ty, .. } if matches!(ty, CoreType::Adt(d, _) if d.name == "col"))
    });
    assert!(no_ops.is_empty(), "immediates take no RC ops: {no_ops:?}");
    // The immediate instance has no destructor plan (no block, no RC).
    assert!(core.rc.adt_dtors[imm.inst as usize].is_none());
}

#[test]
fn m3b_needs_rc_table() {
    let core = m3b(
        "type col = Red | Green | Blue\nlet _s = \"x\"\nlet _l = [1]\nlet _o = Some 1\nlet _tu = (1, 'c')\nlet _u = ()\nlet take f = f\nlet _f = take\nlet _e = Red\nlet main = fun () -> ()",
    );
    // The table is id-indexed over the interned types.
    assert_eq!(core.rc.needs_rc.len(), core.types.len());
    let verdict = |name: &str| -> bool {
        core.types
            .iter()
            .position(|e| match (&e.ty, name) {
                (CoreType::Int(_), "int") => true,
                (CoreType::String, "string") => true,
                (CoreType::Unit, "unit") => true,
                (CoreType::Fun(_), "fun") => true,
                (CoreType::Tuple(_), "tuple") => true,
                (CoreType::Adt(d, _), n) if d.name == "sys_error" && n == "sys_error" => true,
                (CoreType::Adt(d, args), n) if d.name == "option" && n == "option" && matches!(&args[..], [CoreType::Int(_)]) => true,
                (CoreType::Adt(d, args), n) if d.name == "list" && n == "list" && matches!(&args[..], [CoreType::Int(_)]) => true,
                (CoreType::Adt(d, _), n) if d.name == "col" && n == "col" => true,
                _ => false,
            })
            .map(|i| core.rc.needs_rc[i])
            .unwrap_or_else(|| panic!("type {name} not interned"))
    };
    assert!(!verdict("int"), "scalars need no RC");
    assert!(verdict("string"), "strings are heap blocks");
    assert!(!verdict("unit"), "unit is zero-size");
    assert!(verdict("fun"), "closures are heap records");
    assert!(verdict("tuple"), "tuples are heap blocks");
    assert!(verdict("option"), "fielded ADTs are heap blocks");
    assert!(verdict("list"), "lists are heap blocks");
    assert!(!verdict("col"), "all-nullary ADTs are immediates — no RC");
}

#[test]
fn m3b_closure_capture_retain_release_and_destructor() {
    // `mk xs = ((fun y -> xs), xs)`: the capture (non-last use) retains; the
    // tuple field (last use) moves; the wrapper reads its capture with a
    // retain and releases the env record; the record's destructor plan
    // releases the pointer capture.
    let core = m3b(
        "let mk (xs : list i8) = ((fun (y : i8) -> xs), xs)\nlet main = fun () -> let _r = mk [1] in ()",
    );
    // The capture construction retains the heap capture.
    let recs = m3b_collect(&core, &|e| matches!(e, CE::ClosureConstruct { .. }));
    assert!(!recs.is_empty(), "the lambda materialises a record");
    let capture_retained = recs.iter().any(|r| matches!(r, CE::ClosureConstruct { captures, .. } if captures.iter().any(|c| matches!(c, CE::Retain { ty, .. } if matches!(ty, CoreType::Adt(_, _))))));
    assert!(capture_retained, "the heap capture is retained at construction: {recs:?}");
    // The tuple's second field (xs, last use) moves.
    let moves = m3b_collect(&core, &|e| matches!(e, CE::Move { .. }));
    assert!(!moves.is_empty(), "the last use moves");
    // The wrapper: retain of the capture read + release of the env record.
    let wraps: Vec<&ml8::core::CoreFn> = core
        .functions
        .iter()
        .filter(|f| matches!(f.kind, CFK::Wrapper { .. }) && !f.abi.captures.is_empty())
        .collect();
    assert!(!wraps.is_empty());
    let w = wraps[0];
    let mut proj_retained = false;
    let mut env_released = false;
    m3b_walk(w.body.as_ref().expect("body"), &mut |e| {
        if matches!(
            e,
            CE::Retain { value, .. } if matches!(value.as_ref(), CE::Project { kind: CoreProject::ClosureField { .. }, .. })
        ) {
            proj_retained = true;
        }
        if matches!(e, CE::Release { value, .. } if matches!(value.as_ref(), CE::Var { name, .. } if name == "_env")) {
            env_released = true;
        }
    });
    assert!(proj_retained, "the wrapper retains its pointer capture read");
    assert!(env_released, "the wrapper releases the env record");
    // The destructor plan for the wrapper's record: pointer capture index 0.
    let dtor = core.rc.closure_dtors[w.id as usize].as_ref().expect("closure dtor");
    match dtor {
        DtorPlan::Closure { pointer_captures, payload_size } => {
            assert_eq!(pointer_captures, &vec![0usize]);
            assert_eq!(*payload_size, 2 + 2, "code u16 + one pointer cell");
        }
        other => panic!("unexpected dtor plan: {other:?}"),
    }
}

#[test]
fn m3b_extraction_outputs_are_borrows() {
    // Match-extraction outputs alias the scrutinee block's fields: own-position
    // reads RETAIN (never move — they own nothing) and are never released.
    let core = m3b(
        "let f x = x\nlet main = fun () ->\n    let o = Some [1]\n    let _r = match o with | Some v -> f v | None -> []\n    ()",
    );
    let main = fn_by_name(&core, "main").remove(0);
    let body = main.body.as_ref().expect("body").clone();
    // Find the extraction output local (the arm's Var used by f).
    let mut v_local = None;
    m3b_walk(&body, &mut |e| {
        if let CE::App { callee: CC::Func { .. }, args, .. } = e {
            if let Some(arg0) = args.first() {
                // The borrow retains for the consumer: unwrap the RC op.
                let inner = match arg0 {
                    CE::Retain { value, .. } | CE::Move { value, .. } => value.as_ref(),
                    other => other,
                };
                if let CE::Var { local, .. } = inner {
                    v_local = Some(*local);
                }
            }
        }
    });
    let v = v_local.expect("the arm binds the extracted field");
    let retains_v = m3b_collect_expr(&body, &|e| matches!(
        e,
        CE::Retain { value, .. } if matches!(value.as_ref(), CE::Var { local, .. } if *local == v)
    ));
    let moves_v = m3b_collect_expr(&body, &|e| matches!(
        e,
        CE::Move { value, .. } if matches!(value.as_ref(), CE::Var { local, .. } if *local == v)
    ));
    let releases_v = m3b_collect_expr(&body, &|e| matches!(e, CE::Release { .. } if released_local(e) == v));
    assert!(!retains_v.is_empty(), "the borrow retains for the consumer");
    assert!(moves_v.is_empty(), "a borrow binder never moves");
    assert!(releases_v.is_empty(), "a borrow binder is never released");
}

#[test]
fn m3b_indirect_env_move_vs_retain() {
    // `ap f x = f x`: the env read is the last use → moves inline (no retain).
    let core = m3b("let ap f x = f x\nlet main = fun () -> let _u = ap (fun z -> z) 5 in ()");
    let ap = fn_by_name(&core, "ap").remove(0);
    let body = ap.body.as_ref().expect("body").clone();
    let rels = m3b_collect_expr(&body, &|e| matches!(e, CE::Retain { .. }));
    assert!(rels.is_empty(), "a last-use env moves inline without a retain: {rels:?}");
    // `app2x f x = f (f x)`: the inner env retains (f used twice), the outer
    // moves; the retained env goes through a temp cell.
    let core2 = m3b("let app2x f x = f (f x)\nlet main = fun () -> let _u = app2x (fun z -> z) 5 in ()");
    let ap2 = fn_by_name(&core2, "app2x").remove(0);
    let body2 = ap2.body.as_ref().expect("body").clone();
    let retains_f = m3b_collect_expr(&body2, &|e| matches!(
        e,
        CE::Retain { value, .. } if matches!(value.as_ref(), CE::Var { ty, .. } if matches!(ty, CoreType::Fun(_)))
    ));
    assert_eq!(retains_f.len(), 1, "the inner env read retains: {retains_f:?}");
    // The retained env is carried by a temp local (the env cell needs a cell).
    let has_temp = m3b_collect_expr(&body2, &|e| matches!(
        e,
        CE::Let { value, .. } if matches!(value.as_ref(), CE::Retain { .. })
    ));
    assert!(!has_temp.is_empty(), "the retained env goes through a temp");
}

// ---------------------------------------------------------------------------
// Destructor / equality plans
// ---------------------------------------------------------------------------

#[test]
fn m3b_destructor_tag_dispatch_per_ctor() {
    // `type w = Wrap of i8 * list i8 | Bare`: the plan releases exactly the
    // actual constructor's pointer fields (Wrap → field 1; Bare → none), then
    // returns the block to the allocator.
    let core = m3b(
        "type w = Wrap of i8 * list i8 | Bare\nlet mkw x = Wrap (1, [x])\nlet bare () = Bare\nlet main = fun () ->\n    let _a = mkw 2\n    let _b = bare ()\n    ()",
    );
    let inst = core.adts.iter().find(|a| a.def_name == "w").expect("w instance").inst;
    match core.rc.adt_dtors[inst as usize].as_ref().expect("dtor plan") {
        DtorPlan::TagDispatch { tag_fields, .. } => {
            assert_eq!(tag_fields.len(), 2, "one entry per constructor");
            assert_eq!(tag_fields[0], vec![1usize], "Wrap: only the list field is a pointer");
            assert_eq!(tag_fields[1], Vec::<usize>::new(), "Bare: no pointer fields");
        }
        other => panic!("expected tag dispatch, got {other:?}"),
    }
}

#[test]
fn m3b_list_destructor_is_single_spine_loop() {
    // A 1000-node list shape frees without recursion: the list instance's
    // destructor plan is the SpineLoop (head fields released per cell, tail
    // followed iteratively) — the plan structure is length-independent, and
    // the worklist drain itself is iterative (brief §3.3). The head fields
    // are PRE-FILTERED to pointer fields only (F5): `list i8`'s head is an
    // inline byte — nothing to release.
    let core = m3b(
        "let len xs = List.length xs\nlet main = fun () -> let _u = len [1; 2; 3] in ()",
    );
    let list_inst = core
        .adts
        .iter()
        .find(|a| a.def_name == "list" && matches!(a.args.as_slice(), [CoreType::Int(_)]))
        .expect("list i8 instance")
        .inst;
    match core.rc.adt_dtors[list_inst as usize].as_ref().expect("list dtor") {
        DtorPlan::SpineLoop { cons_tag, nil_tag, head_fields, tail_field, .. } => {
            assert_eq!(*cons_tag, 1, ":: is tag 1");
            assert_eq!(*nil_tag, 0, "[] is tag 0");
            assert!(head_fields.is_empty(), "list i8: the inline head byte is not a pointer field: {head_fields:?}");
            assert_eq!(*tail_field, 1, "the tail field is followed as the next block");
        }
        other => panic!("expected the single-spine loop plan, got {other:?}"),
    }
    // Immediate ADTs have no plan at all (no block, no RC).
    let imm = core.adts.iter().find(|a| a.immediate);
    if let Some(imm) = imm {
        assert!(core.rc.adt_dtors[imm.inst as usize].is_none());
    }
}

#[test]
fn m3b_spine_loop_head_fields_are_pointer_filtered() {
    // F5 pinning: the SpineLoop head_fields list contains ONLY pointer
    // fields of the cons cell — an immediate-element list (`list col`) and
    // a scalar-element list (`list i8`) contribute none; a pointer-element
    // list (`list (list i8)`) contributes the head field. The tail link is
    // never in the list.
    let core = m3b(
        "type col = Red | Green | Blue
let len xs = List.length xs
let main = fun () ->
    let _a = len [1; 2]
    let _b = len [Red; Green]
    let _c = len [[1]; [2]]
    ()",
    );
    let spine = |inst: AdtInstId| -> (Vec<usize>, usize) {
        match core.rc.adt_dtors[inst as usize].as_ref().expect("list dtor") {
            DtorPlan::SpineLoop { head_fields, tail_field, .. } => (head_fields.clone(), *tail_field),
            other => panic!("expected SpineLoop, got {other:?}"),
        }
    };
    let find_list = |elem: &dyn Fn(&CoreType) -> bool| -> AdtInstId {
        core.adts
            .iter()
            .find(|a| a.def_name == "list" && a.args.len() == 1 && elem(&a.args[0]))
            .unwrap_or_else(|| panic!("matching list instance"))
            .inst
    };
    let (hf, tf) = spine(find_list(&|t| matches!(t, CoreType::Int(_))));
    assert!(hf.is_empty(), "list i8 head is an inline byte: {hf:?}");
    assert_eq!(tf, 1);
    let (hf, _) = spine(find_list(&|t| matches!(t, CoreType::Adt(d, _) if d.name == "col")));
    assert!(hf.is_empty(), "list col head is an immediate byte: {hf:?}");
    let (hf, _) = spine(find_list(&|t| matches!(t, CoreType::Adt(d, _) if d.name == "list")));
    assert_eq!(hf, vec![0usize], "list (list i8) head is a pointer: {hf:?}");
}

#[test]
fn m3b_list_equality_plan_iterates_the_spine() {
    // Structural equality on lists is the spine-iteration plan (never
    // per-element recursion); nested lists compose spine plans.
    let core = m3b(
        "let main = fun () -> let _u = ([1; 2] = [1; 2]) in ()",
    );
    assert!(!core.rc.eq_plans.is_empty());
    match &core.rc.eq_plans[0] {
        EqPlan::ListSpine { elem, .. } => match elem.as_ref() {
            EqPlan::Scalar => {}
            other => panic!("list i8 element plan: {other:?}"),
        },
        other => panic!("expected the list spine plan, got {other:?}"),
    }
    // Nested lists: the element plan is itself a spine plan.
    let core2 = m3b("let main = fun () -> let _u = ([[1]; [2]] = [[1]; [2]]) in ()");
    match &core2.rc.eq_plans[0] {
        EqPlan::ListSpine { elem, .. } => match elem.as_ref() {
            EqPlan::ListSpine { .. } => {}
            other => panic!("nested list element plan: {other:?}"),
        },
        other => panic!("expected nested spine plans, got {other:?}"),
    }
}

#[test]
fn m3b_eq_plans_for_all_shapes() {
    let core = m3b(
        "let main = fun () ->\n    let _a = (1 = 1)\n    let _b = (\"s\" = \"s\")\n    let _c = ((1, 'c') = (1, 'c'))\n    let _d = (Some 1 = Some 1)\n    ()",
    );
    // Four Eq nodes: int, string, tuple, option.
    assert_eq!(core.rc.eq_plans.len(), 4, "{:?}", core.rc.eq_plans);
    assert!(matches!(core.rc.eq_plans[0], EqPlan::Scalar));
    assert!(matches!(core.rc.eq_plans[1], EqPlan::Seq));
    match &core.rc.eq_plans[2] {
        EqPlan::Tuple(fields) => {
            assert_eq!(fields.len(), 2);
            assert!(matches!(fields[0], EqPlan::Scalar));
            assert!(matches!(fields[1], EqPlan::Scalar));
        }
        other => panic!("tuple plan: {other:?}"),
    }
    match &core.rc.eq_plans[3] {
        EqPlan::Adt { tag_fields, .. } => {
            assert_eq!(tag_fields.len(), 2, "None | Some");
            assert!(tag_fields[0].is_empty(), "None has no fields");
            assert_eq!(tag_fields[1].len(), 1, "Some has one field");
            assert!(matches!(tag_fields[1][0], EqPlan::Scalar));
        }
        other => panic!("option plan: {other:?}"),
    }
}

#[test]
fn m3b_recursive_adt_equality_plan_terminates() {
    // A self-recursive ADT: the plan terminates through the Recursive marker
    // (M4 emits one equality routine per such instance).
    let core = m3b(
        "type tree = Leaf | Node of tree * i8\nlet main = fun () -> let _u = (Leaf : tree) = Leaf in ()",
    );
    let mut found_recursive = false;
    fn scan(p: &EqPlan, hit: &mut bool) {
        match p {
            EqPlan::Recursive { .. } => *hit = true,
            EqPlan::Tuple(v) => {
                for x in v {
                    scan(x, hit);
                }
            }
            EqPlan::Adt { tag_fields, .. } => {
                for row in tag_fields {
                    for f in row {
                        scan(f, hit);
                    }
                }
            }
            EqPlan::ListSpine { elem, .. } => scan(elem, hit),
            _ => {}
        }
    }
    for p in &core.rc.eq_plans {
        scan(p, &mut found_recursive);
    }
    assert!(found_recursive, "the recursive shape terminates via the Recursive marker: {:?}", core.rc.eq_plans);
}

#[test]
fn m3b_ordering_domains_are_concrete() {
    // Ordering: the node carries the concrete domain (int/char/string — §3.1);
    // ADT/tuple ordering is a static error upstream (never reaches Core).
    let core = m3b("let main = fun () ->\n    let _a = (1 < 2)\n    let _b = (\"a\" < \"b\")\n    ()");
    let ords = m3b_collect(&core, &|e| matches!(e, CE::Ord { .. }));
    let domains: Vec<String> = ords
        .iter()
        .map(|e| match e {
            CE::Ord { domain, .. } => format!("{domain:?}"),
            _ => unreachable!(),
        })
        .collect();
    assert_eq!(domains.len(), 2);
    assert!(domains[0].contains("I8") || domains[0].contains("Int"));
    assert!(domains[1].contains("String"));
}

// ---------------------------------------------------------------------------
// Pipeline-level properties
// ---------------------------------------------------------------------------

#[test]
fn m3b_determinism_full_pipeline() {
    let src = "let add2 a b = a + b\nlet rec go n = if n = 0 then 0 else go (n - 1)\nlet take f = f\nlet main = fun () ->\n    let p = add2 1\n    let _q = p 2\n    let _r = take add2\n    let _s = go 5\n    ()";
    let a = format!("{:?}", m3b(src));
    let b = format!("{:?}", m3b(src));
    assert_eq!(a, b, "the M3b pipeline is deterministic");
}

#[test]
fn m3b_evaluation_order_preserved() {
    // The Let-temp chain IS the evaluation order (M3a contract): M3b adds RC
    // ops and marks but never reorders — the calls still appear left to right.
    let core = m3b(
        "let first a = a\nlet second a = a\nlet pair a b = (a, b)\nlet main = fun () -> let _r = pair (first 1) (second 2) in ()",
    );
    let main = fn_by_name(&core, "main").remove(0);
    let body = main.body.as_ref().expect("body").clone();
    let mut order = vec![];
    m3b_walk(&body, &mut |e| {
        if let CE::App { callee: CC::Func { func }, .. } = e {
            order.push(core.fn_at(*func).name.clone());
        }
    });
    assert_eq!(order, vec!["first".to_string(), "second".to_string(), "pair".to_string()], "left-to-right order preserved: {order:?}");
}

#[test]
fn m3b_entry_via_global_alias_materialises_a_record() {
    // `let main = run`: the entry is the global cell; its initialiser
    // materialises the function value as a stage-0 record.
    let core = m3b("let run () = ()\nlet main = run");
    match core.entry {
        Some(CoreEntry::Global(gid)) => {
            let init = core.global_at(gid).init.as_ref().expect("init").clone();
            let recs = m3b_collect_expr(&init, &|e| matches!(e, CE::ClosureConstruct { .. }));
            assert_eq!(recs.len(), 1, "the alias initialiser materialises one record: {init:?}");
        }
        other => panic!("expected the global-alias entry, got {other:?}"),
    }
}

#[test]
fn m3b_pipeline_api_stages_are_individually_usable() {
    // lower_to_core stays usable (M3a product: placeholder ABI, empty rc
    // tables); compile_to_core is the final M4-ready program.
    let src = "let add2 a b = a + b\nlet main = fun () -> let _u = add2 1 2 in ()";
    let decls = parse(src);
    let typed = typecheck_program(&decls).unwrap();
    let m3a = ml8::mono::lower_to_core(&typed).unwrap();
    assert!(m3a.rc.adt_dtors.is_empty());
    assert!(m3a.rc.eq_plans.is_empty());
    assert!(m3a.rc.needs_rc.is_empty());
    for f in &m3a.functions {
        assert_eq!(f.abi.max_out_args, 0, "mono emits placeholder ABI metadata");
        assert_eq!(f.abi.shape, CFS::Direct);
    }
    // The closure stage alone: no lambdas, marks set, ABI computed.
    let closed = ml8::closure::closure_convert(ml8::mono::lower_to_core(&typed).unwrap()).unwrap();
    let lams: Vec<&CE> = vec![];
    let _ = lams;
    for f in &closed.functions {
        if let Some(b) = &f.body {
            assert!(!matches!(b.as_ref(), CE::Lambda { .. }));
        }
        assert!(f.abi.arity as usize == f.params.len());
    }
    // The full pipeline: tables filled.
    let full = ml8::compile_to_core(&typed).unwrap();
    assert!(!full.rc.needs_rc.is_empty());
    assert!(full.rc.seq_dtor.is_some());
    assert!(full.rc.file_dtor.is_some());
}

#[test]
fn m3b_closures_reference_globals_by_address() {
    // A lambda reading a mutable global captures NOTHING (the global is a
    // permanent root read by address — brief §3.3): the lifted instance has
    // no free vars and the value materialises an empty-capture record.
    let core = m3b(
        "let mutable g : list i8 = []\nlet take f = f\nlet main = fun () ->\n    let f = fun () -> g\n    let _t = take f\n    ()",
    );
    let lifted: Vec<&ml8::core::CoreFn> = core
        .functions
        .iter()
        .filter(|f| matches!(f.kind, CFK::Lifted { .. }))
        .collect();
    assert_eq!(lifted.len(), 1);
    assert_eq!(lifted[0].params.len(), 1, "only the unit param — the global is not captured: {:?}", lifted[0].params.iter().map(|p| &p.name).collect::<Vec<_>>());
    let recs = m3b_collect(&core, &|e| matches!(e, CE::ClosureConstruct { .. }));
    assert!(recs.iter().any(|r| matches!(r, CE::ClosureConstruct { captures, .. } if captures.is_empty())), "the record carries no captures: {recs:?}");
}

#[test]
fn m3b_spans_preserved_through_m3b() {
    // Lifted instances carry the lambda's span; the transformed nodes keep
    // their original spans (diagnostics stay positioned).
    let src = "let main = fun () ->\n    let g = fun (x : i8) -> x\n    let _u = g 1\n    ()";
    let core = m3b(src);
    let lifted: Vec<&ml8::core::CoreFn> = core
        .functions
        .iter()
        .filter(|f| matches!(f.kind, CFK::Lifted { .. }))
        .collect();
    assert_eq!(lifted.len(), 1);
    // The lambda's span occurs in the source and points at the lambda.
    let lspan = lifted[0].span;
    assert!(lspan.start < lspan.end, "non-empty span");
    assert!(
        lspan.end <= src.len(),
        "span inside the source: {:?} vs {}",
        lspan,
        src.len()
    );
    let spanned = &src[lspan.start..lspan.end];
    // M3a gives a local function-form binding's Lambda the binding's span;
    // M3b preserves it on the lifted instance.
    assert!(spanned.contains("fun") && spanned.contains("x : i8"), "the lifted span covers the lambda: {spanned:?}");
    // Every App in the final IR keeps a source span inside the program text.
    let apps = m3b_collect(&core, &|e| matches!(e, CE::App { .. }));
    assert!(!apps.is_empty());
    for a in &apps {
        let s = a.span();
        assert!(s.end <= src.len() as u32 as usize, "span {:?} outside the source", s);
    }
}

#[test]
fn m3b_tail_call_in_match_arm_releases_before_jump() {
    // A tail call inside a match arm: the protocol releases the dying owned
    // binders BEFORE the jump, and the extraction-output borrow is retained
    // through a temp so the retained copy outlives the release.
    let core = m3b(
        "let rec f xs = match xs with | [] -> () | h :: t -> f t\nlet main = fun () -> let _u = f [1; 2] in ()",
    );
    let f = fn_by_name(&core, "f").remove(0);
    let body = f.body.as_ref().expect("body").clone();
    // The recursive call is marked.
    let mut tail_mark = None;
    m3b_walk(&body, &mut |e| {
        if let CE::App { callee: CC::Func { .. }, tail, .. } = e {
            tail_mark = Some(*tail);
        }
    });
    assert_eq!(tail_mark, Some(TailMark::DirectTail), "the arm tail call is marked");
    // Structure: the arm body tempes the borrowed tail, releases the dying
    // binders, then jumps — the release sits in a Sequence lhs before the App.
    let mut protocol = false;
    m3b_walk(&body, &mut |e| {
        if let CE::Sequence { lhs, rhs, .. } = e {
            if matches!(lhs.as_ref(), CE::Release { .. }) && matches!(rhs.as_ref(), CE::App { tail: TailMark::DirectTail, .. }) {
                protocol = true;
            }
        }
    });
    assert!(protocol, "releases precede the tail jump: {:?}", body);
    // The scrutinee binder (the param) is released by the protocol.
    let rels = m3b_collect_expr(&body, &|e| matches!(e, CE::Release { .. }));
    assert!(!rels.is_empty(), "owned binders are released before the jump");
}

#[test]
fn m3b_heap_let_in_non_exit_position_releases_at_its_scope_end() {
    // A heap-typed `let` whose body completes in a NON-exit position (inside
    // a let-value): the binder dies when the body completes — the pass must
    // still release it (through a temp after the body's value). Here both
    // branch uses retain (non-universal), so the binder is owed at the inner
    // scope's end: a Release of THAT binder must exist (the discriminator
    // against the outer result's own tail release).
    let core = m3b(
        "let f x = x\nlet g x = x\nlet main = fun () ->\n    let _u = (let y = [1] in if true then f y else g y)\n    ()",
    );
    let main = fn_by_name(&core, "main").remove(0);
    let body = main.body.as_ref().expect("body").clone();
    // The inner binder: the local retained by the branch uses.
    let retains = m3b_collect_expr(&body, &|e| matches!(e, CE::Retain { .. }));
    let mut y_local = None;
    for r in &retains {
        if let CE::Retain { value, .. } = r {
            if let CE::Var { local, ty, .. } = value.as_ref() {
                if matches!(ty, CoreType::Adt(_, _)) {
                    y_local = Some(*local);
                }
            }
        }
    }
    let y = y_local.expect("a branch use retains the heap binder");
    let rels_y = m3b_collect_expr(&body, &|e| matches!(e, CE::Release { .. }) && released_local(e) == y);
    assert!(!rels_y.is_empty(), "the non-exit heap let is released at its scope end");
    // Structure: the release follows the body's value through a temp Let.
    let mut wrapped = false;
    m3b_walk(&body, &mut |e| {
        if let CE::Let { body, .. } = e {
            if let CE::Sequence { lhs, rhs, .. } = body.as_ref() {
                if matches!(lhs.as_ref(), CE::Release { .. }) && matches!(rhs.as_ref(), CE::Var { .. }) {
                    wrapped = true;
                }
            }
        }
    });
    assert!(wrapped, "the release wraps the completed body value through a temp");
}

/// Every local read of a function body must be bound by a `Let`, a parameter
/// or a match-extraction output (the emitter's frame-slot set). A dangling
/// read is the signature of a dropped binding (the M4 escalation defect).
fn assert_no_dangling_locals(f: &ml8::core::CoreFn) {
    let body = f.body.as_ref().expect("body");
    let mut binds: std::collections::HashSet<ml8::core::LocalId> = f.params.iter().map(|p| p.local).collect();
    let mut reads: Vec<(ml8::core::LocalId, &'static str)> = vec![];
    let nodes = m3b_collect_expr(
        body,
        &|e| matches!(e, CE::Let { .. } | CE::Var { .. } | CE::Project { .. } | CE::App { .. } | CE::Match { .. }),
    );
    for e in &nodes {
        match e {
            CE::Let { local, .. } => {
                binds.insert(*local);
            }
            CE::Var { local, .. } => reads.push((*local, "Var")),
            CE::Project { target, .. } => reads.push((*target, "Project")),
            CE::App { callee: CC::Value { local }, .. } => reads.push((*local, "call callee")),
            CE::Match { scrut, arms, .. } => {
                reads.push((*scrut, "match scrutinee"));
                for arm in arms {
                    for s in &arm.steps {
                        match s {
                            CoreStep::ExtractCtorField { out, value, .. }
                            | CoreStep::ExtractTupleField { out, value, .. } => {
                                binds.insert(*out);
                                reads.push((*value, "extraction source"));
                            }
                            CoreStep::TestTag { value, .. }
                            | CoreStep::TestIntEq { value, .. }
                            | CoreStep::TestCharEq { value, .. }
                            | CoreStep::TestBoolEq { value, .. }
                            | CoreStep::TestStrEq { value, .. } => reads.push((*value, "test source")),
                        }
                    }
                }
            }
            _ => {}
        }
    }
    for (local, what) in &reads {
        assert!(
            binds.contains(local),
            "dangling {what}: local {local} is never bound in `{}`",
            f.name
        );
    }
}

#[test]
fn m3b_let_nonexit_release_keeps_the_binding_and_its_value() {
    // Regression (M4 escalation): the non-exit heap-let release path used to
    // REPLACE the whole `Let{local, value}` with the temp/release wrap —
    // dropping the original binding and its value (the call vanished and
    // every read of the binder, the release included, dangled). Trigger: mono
    // lifts `classify 3` into an evaluation-order temp inside the `=` operand,
    // so the heap binder dies at a non-exit position. The pinned shape:
    //   Let{y, value: v, body: Let{t, value: b, body: Seq{Release(Var y), Var t}}}
    let core = m3b(
        "let classify n = match n with | 0 -> \"zero\" | _ -> \"many\"\n\
         let main = fun () -> let b = classify 3 = \"zero\" in ()",
    );
    let main = fn_by_name(&core, "main").remove(0);
    let body = main.body.as_ref().expect("body").clone();
    // Exactly one release — the dying binder's (the statics borrow).
    let rels = m3b_collect_expr(&body, &|e| matches!(e, CE::Release { .. }));
    assert_eq!(rels.len(), 1, "the non-exit binder is released exactly once: {rels:?}");
    let y = released_local(&rels[0]);
    // The binding survives: a Let{y, …} exists and its value still holds the call.
    let lets = m3b_collect_expr(&body, &|e| matches!(e, CE::Let { .. }));
    let l2 = lets
        .iter()
        .find(|e| matches!(e, CE::Let { local, .. } if *local == y))
        .expect("Let{y, …} survives — the wrap must not drop the binding");
    let (value2, wrap_body) = match l2 {
        CE::Let { value, body, .. } => (value, body),
        _ => unreachable!("filtered to Let nodes"),
    };
    let apps = m3b_collect_expr(&value2, &|e| matches!(e, CE::App { .. }));
    assert!(!apps.is_empty(), "the binder's value keeps the call (no missing App)");
    // The body is the wrap: Let{t, value: b, body: Seq{Release(Var y), Var t}}.
    match wrap_body.as_ref() {
        CE::Let { local: t, value: b2, body: seq, .. } => {
            match seq.as_ref() {
                CE::Sequence { lhs, rhs, .. } => {
                    assert!(
                        matches!(lhs.as_ref(), CE::Release { value, .. }
                            if matches!(value.as_ref(), CE::Var { local, .. } if *local == y)),
                        "the sequence's lhs releases the binder: {lhs:?}"
                    );
                    assert!(
                        matches!(rhs.as_ref(), CE::Var { local, .. } if local == t),
                        "the sequence's rhs reads the temp: {rhs:?}"
                    );
                }
                other => panic!("the wrap body is not the release/read sequence: {other:?}"),
            }
            // The comparison (the binder's use) lives in the captured body
            // value — evaluated BEFORE the release (release/use order).
            let eqs = m3b_collect_expr(b2, &|e| matches!(e, CE::Eq { .. }));
            assert_eq!(eqs.len(), 1, "the use stays inside the captured body value: {b2:?}");
        }
        other => panic!("the binder's body is not the temp wrap: {other:?}"),
    }
    // No dangling reads anywhere in the program (the defect's signature).
    for f in &core.functions {
        assert_no_dangling_locals(f);
    }
}

#[test]
fn m3b_moved_inner_let_needs_no_release() {
    // The same non-exit shape where the binder's last use MOVES it: the
    // obligation is consumed — no release of that binder may be emitted
    // (no double-free).
    let core = m3b(
        "let f x = x\nlet main = fun () ->\n    let _u = (let y = [1] in f y)\n    ()",
    );
    let main = fn_by_name(&core, "main").remove(0);
    let body = main.body.as_ref().expect("body").clone();
    // y is the local moved into f.
    let moves = m3b_collect_expr(&body, &|e| matches!(e, CE::Move { .. }));
    assert_eq!(moves.len(), 1, "the inner binder moves into the call: {moves:?}");
    let y = op_local(&moves[0]);
    let rels_y = m3b_collect_expr(&body, &|e| matches!(e, CE::Release { .. }) && released_local(e) == y);
    assert!(rels_y.is_empty(), "a moved binder is never released: {rels_y:?}");
}

#[test]
fn m3b_mixed_program_end_to_end() {
    // The rich M3a fixture through the FULL M3b pipeline: recursion, matches,
    // builtins, externs, mutables/assignment, local polymorphic instances,
    // conversions — every M3b invariant holds on the result.
    let core = m3b(
        "type color = Red | Green | Blue

let rec sum_list xs =
    match xs with
    | [] -> 0
    | head :: tail -> head + sum_list tail

let describe c =
    match c with
    | Red -> \"red\"
    | Green -> \"green\"
    | Blue -> \"blue\"

let rec collect n acc =
    match n with
    | 0 -> acc
    | _ -> collect (n - 1) (acc + n)

let mutable counter : i8 = 0

let mapped = List.map i8_to_u8 [1; 2; 3]

extern native_noop : u8 -> unit

let main = fun () ->
    let idl x = x
    let _a = idl 5
    let _b = idl true
    let _s2 = sum_list [1; 2]
    let _s3 = collect 5 0
    (counter <- counter + 1;
     native_noop (raw.peek8 4096);
     ())",
    );
    // No un-lifted lambdas / raw refs anywhere.
    let bad = m3b_collect(&core, &|e| {
        matches!(
            e,
            CE::Lambda { .. } | CE::FuncRef { .. } | CE::BuiltinRef { .. } | CE::ExternRef { .. }
        )
    });
    assert!(bad.is_empty(), "frontend nodes survived: {bad:?}");
    // sum_list accumulates (`head + sum_list tail`): its recursive call is
    // an OPERAND — NonTail (the marks distinguish tail positions honestly).
    let sum = fn_by_name(&core, "sum_list").remove(0);
    let mut sum_tail = None;
    m3b_walk(sum.body.as_ref().expect("body"), &mut |e| {
        if let CE::App { callee: CC::Func { func }, tail, .. } = e {
            if *func == sum.id {
                sum_tail = Some(*tail);
            }
        }
    });
    assert_eq!(sum_tail, Some(TailMark::NonTail), "the accumulating call is not a tail call");
    // collect's arm-body call IS the arm's tail result: DirectTail.
    let coll = fn_by_name(&core, "collect").remove(0);
    let mut coll_tail = None;
    m3b_walk(coll.body.as_ref().expect("body"), &mut |e| {
        if let CE::App { callee: CC::Func { func }, tail, .. } = e {
            if *func == coll.id {
                coll_tail = Some(*tail);
            }
        }
    });
    assert_eq!(coll_tail, Some(TailMark::DirectTail), "self tail call in the match arm");
    // The local polymorphic instances emitted (two concrete types).
    let locals: Vec<&ml8::core::CoreFn> = core
        .functions
        .iter()
        .filter(|f| matches!(f.kind, CFK::Local { .. }))
        .collect();
    assert_eq!(locals.len(), 2);
    // The mutable-global assignment survives (counter is scalar — the plain
    // node form; heap-typed globals get the §3.3 rewrite, covered above).
    let assigns = m3b_collect(&core, &|e| matches!(e, CE::Assign { .. }));
    assert!(!assigns.is_empty(), "the counter assignment survived the pipeline");
    // Tables filled.
    assert!(!core.rc.needs_rc.is_empty());
    assert_eq!(core.rc.needs_rc.len(), core.types.len());
    assert!(core.rc.seq_dtor.is_some());
    assert!(core.rc.file_dtor.is_some());
    // list i8 has the spine-loop destructor; color (all-nullary) is immediate.
    let list_inst = core
        .adts
        .iter()
        .find(|a| a.def_name == "list")
        .map(|a| a.inst)
        .expect("list instance");
    assert!(matches!(
        core.rc.adt_dtors[list_inst as usize],
        Some(DtorPlan::SpineLoop { .. })
    ));
    let color_inst = core.adts.iter().find(|a| a.def_name == "color").map(|a| a.inst);
    if let Some(ci) = color_inst {
        assert!(core.rc.adt_dtors[ci as usize].is_none(), "all-nullary: immediate, no dtor");
    }
    // Determinism of the full pipeline on the rich program.
    let again = m3b(
        "type color = Red | Green | Blue

let rec sum_list xs =
    match xs with
    | [] -> 0
    | head :: tail -> head + sum_list tail

let describe c =
    match c with
    | Red -> \"red\"
    | Green -> \"green\"
    | Blue -> \"blue\"

let rec collect n acc =
    match n with
    | 0 -> acc
    | _ -> collect (n - 1) (acc + n)

let mutable counter : i8 = 0

let mapped = List.map i8_to_u8 [1; 2; 3]

extern native_noop : u8 -> unit

let main = fun () ->
    let idl x = x
    let _a = idl 5
    let _b = idl true
    let _s2 = sum_list [1; 2]
    let _s3 = collect 5 0
    (counter <- counter + 1;
     native_noop (raw.peek8 4096);
     ())",
    );
    assert_eq!(format!("{:?}", core), format!("{:?}", again), "deterministic");
}

// ===========================================================================
// M3b REVIEW FIXES — regression tests F1..F9 (+ the eq-plan order pin)
// ===========================================================================

use ml8::core::CoreType as CT;

/// Every `Value`-callee App in the final IR carries exactly ONE argument —
/// the unary closure ABI (§3.6), whole-program scan.
fn assert_unary_value_calls(core: &CoreProgram) {
    let pred = |e: &CE| matches!(e, CE::App { callee: CC::Value { .. }, args, .. } if args.len() != 1);
    let mut bad = vec![];
    for f in &core.functions {
        if let Some(b) = &f.body {
            for e in m3b_collect_expr(b, &pred) {
                if let CE::App { callee: CC::Value { local }, args, .. } = &e {
                    bad.push((*local, args.len()));
                }
            }
        }
    }
    for g in &core.globals {
        if let Some(i) = &g.init {
            for e in m3b_collect_expr(i, &pred) {
                if let CE::App { callee: CC::Value { local }, args, .. } = &e {
                    bad.push((*local, args.len()));
                }
            }
        }
    }
    assert!(bad.is_empty(), "multi-arg closure-record calls violate the unary ABI: {bad:?}");
}

// ---------------------------------------------------------------------------
// F1 — multi-arg calls through closure records
// ---------------------------------------------------------------------------

#[test]
fn m3b_r1_multi_arg_value_call_decomposed() {
    // `apply2 f x y = f x y` applied to `add2`: the two-arg call through the
    // function-typed PARAMETER decomposes into a chain of unary applications
    // (fresh temp binders), evaluation order left-to-right, the outermost
    // call keeping the tail mark.
    let core = m3b(
        "let add2 a b = a + b
let apply2 f x y = f x y
let main = fun () -> let _u = apply2 add2 1 2 in ()",
    );
    assert_unary_value_calls(&core);
    let apply2 = fn_by_name(&core, "apply2").remove(0);
    let body = apply2.body.as_ref().expect("body").clone();
    // The decomposition is present: a Let binding an intermediate temp whose
    // value is a single-arg Value call, and the outer call consumes the temp.
    let mut chain = false;
    m3b_walk(&body, &mut |e| {
        if let CE::Let { value, .. } = e {
            if let CE::App { callee: CC::Value { .. }, args, tail: TailMark::NonTail, .. } = value.as_ref() {
                if args.len() == 1 {
                    chain = true;
                }
            }
        }
    });
    assert!(chain, "the multi-arg record call decomposed into unary steps: {body:?}");
    // The saturated DIRECT call (`apply2 add2 1 2`) stays n-ary.
    let direct = m3b_collect(&core, &|e| matches!(
        e,
        CE::App { callee: CC::Func { .. }, args, .. } if args.len() == 3
    ));
    assert_eq!(direct.len(), 1, "the known-target saturated call stays n-ary direct");
}

#[test]
fn m3b_r1_partial_app_through_lambda_alias_refines() {
    // Partial application through a tracked lambda-alias local: `g 1 2`
    // (2 of 3) refines to a staged record — no multi-arg record call — and
    // the re-application `h 3` is a single-arg indirect call.
    let core = m3b(
        "let main = fun () ->
    let g = fun a b c -> a + b + c in
    let h = g 1 2 in
    let _u = h 3 in
    ()",
    );
    assert_unary_value_calls(&core);
    // `g 1 2` produced a stage-2 record (captures [1, 2]).
    let recs = m3b_collect(&core, &|e| matches!(e, CE::ClosureConstruct { .. }));
    assert!(recs.iter().any(|r| matches!(r, CE::ClosureConstruct { captures, .. } if captures.len() == 2)), "the partial application staged a record: {recs:?}");
    // No Value-callee App carries more than one arg (assert_unary_value_calls).
}

#[test]
fn m3b_r1_computed_head_partial_then_reapply() {
    // The same shape with an immediately-applied lambda head (computed head):
    // `let h = (fun a b c -> …) 1 2 in h 3`.
    let core = m3b(
        "let main = fun () ->
    let h = (fun a b c -> a + b + c) 1 2 in
    let _u = h 3 in
    ()",
    );
    assert_unary_value_calls(&core);
    let recs = m3b_collect(&core, &|e| matches!(e, CE::ClosureConstruct { .. }));
    assert!(!recs.is_empty(), "a staged record exists for the partial application");
}

#[test]
fn m3b_r1_mid_stage_record_reapplication_decomposed() {
    // Re-application of a MID-STAGE record with multiple args (`p1 2 3`
    // where p1 = `add3 1`): decomposed into unary steps (F1).
    let core = m3b(
        "let add3 a b c = a + b + c
let main = fun () ->
    let p1 = add3 1 in
    let _r = p1 2 3 in
    ()",
    );
    assert_unary_value_calls(&core);
    let main = fn_by_name(&core, "main").remove(0);
    let body = main.body.as_ref().expect("body").clone();
    let mut chain = false;
    m3b_walk(&body, &mut |e| {
        if let CE::Let { value, .. } = e {
            if let CE::App { callee: CC::Value { .. }, args, .. } = value.as_ref() {
                if args.len() == 1 {
                    chain = true;
                }
            }
        }
    });
    assert!(chain, "the mid-stage record's multi-arg application decomposed: {body:?}");
}

// ---------------------------------------------------------------------------
// M3 ACCEPTANCE FOLLOW-UP LOW-1 — decomposition ordering: every argument is
// evaluated into its own sibling let BEFORE the first chained application
// ---------------------------------------------------------------------------

#[test]
fn m3b_low1_decomposed_call_binds_every_argument_before_the_chain() {
    // A multi-arg call through an opaque (parameter) head decomposes into a
    // chain of unary applications. Two arguments are bare function references
    // whose value uses MATERIALISE allocation nodes in the closure pass
    // (mono's operand atomicity does not survive the pass's own refinement);
    // the third is a plain parameter read. The guarantee: every argument —
    // allocating or not, early or late — is evaluated into its own sibling
    // let temp before the FIRST chained App, and the chain reads only temps.
    // Under the old shape the later allocating argument's construction was
    // nested inside a later chain App — i.e. ordered AFTER the earlier
    // intermediate application (`let t1 = f g1 in let t2 = t1 g2 in t2 x`).
    let core = m3b(
        "let add3 a b c = a + b + c
let apply3 f x = f add3 add3 x + 0
let main = fun () -> let _u = apply3 (fun a b c -> c) 5 in ()",
    );
    assert_unary_value_calls(&core);
    let apply3 = fn_by_name(&core, "apply3").remove(0);
    let body = apply3.body.as_ref().expect("body");
    // Pre-order visit sequence (m3b_walk: node, then value subtree, then body).
    let mut seq: Vec<CE> = vec![];
    m3b_walk(body, &mut |e| seq.push(e.clone()));
    let first_chain_app = seq
        .iter()
        .position(|e| matches!(e, CE::App { callee: CC::Value { .. }, .. }))
        .expect("the call decomposed into a chain of unary applications");
    // Every allocation node in the body is an ARGUMENT construction bound
    // before the chain — none is nested in (or comes after) a chained App.
    let allocs: Vec<usize> = seq
        .iter()
        .enumerate()
        .filter(|(_, e)| matches!(e, CE::ClosureConstruct { .. }))
        .map(|(i, _)| i)
        .collect();
    assert_eq!(allocs.len(), 2, "the two bare references materialised as records: {body:?}");
    assert!(
        allocs.iter().all(|&i| i < first_chain_app),
        "every allocating argument construction precedes the first chained App: {body:?}"
    );
    // The argument bindings are sibling LETS whose value IS the allocation
    // (not an application of the chain), and they precede the chain too.
    let arg_lets: Vec<usize> = seq
        .iter()
        .enumerate()
        .filter(|(_, e)| {
            matches!(e, CE::Let { value, .. } if matches!(value.as_ref(), CE::ClosureConstruct { .. }))
        })
        .map(|(i, _)| i)
        .collect();
    assert_eq!(arg_lets.len(), 2, "each allocating argument is bound by its own sibling let: {body:?}");
    assert!(
        arg_lets.iter().all(|&i| i < first_chain_app),
        "the argument let-bindings precede the first chained App: {body:?}"
    );
    // Semantic witness: none is available pre-M4 (no emitter/runtime yet —
    // the observable order is the emitted code order); the structure above IS
    // the contract M4 emits in node order.
}

#[test]
fn m3b_low1_decomposition_keeps_the_outermost_tail_mark() {
    // The rewritten decomposition preserves the tail-mark contract: a
    // tail-position decomposed call keeps its outer mark on the OUTERMOST
    // (final) chain step; the inner steps are NonTail.
    let core = m3b(
        "let add3 a b c = a + b + c
let apply3 f x = if true then f add3 add3 x else 0
let main = fun () -> let _u = apply3 (fun a b c -> c) 5 in ()",
    );
    assert_unary_value_calls(&core);
    let apply3 = fn_by_name(&core, "apply3").remove(0);
    let body = apply3.body.as_ref().expect("body");
    let mut marks = vec![];
    m3b_walk(body, &mut |e| {
        if let CE::App { callee: CC::Value { .. }, tail, .. } = e {
            marks.push(*tail);
        }
    });
    assert_eq!(marks.len(), 3, "the 3-arg call decomposed into 3 unary steps: {body:?}");
    assert_eq!(marks[0], TailMark::NonTail, "inner step");
    assert_eq!(marks[1], TailMark::NonTail, "inner step");
    assert_eq!(marks[2], TailMark::IndirectTail, "the outermost call keeps the tail mark");
}

// ---------------------------------------------------------------------------
// F2 — local polymorphic instance keys under extended sigma
// ---------------------------------------------------------------------------

#[test]
fn m3b_r2_sequential_binding_instance_registers() {
    // Reviewer repro 1: a partial application bound to a local, then applied
    // — the enclosing poly slot's use inside the instance initializer lowers
    // under an EXTENDED sigma; the re-entrant prescan registers the
    // concretised instance so resolution finds it (previously: internal
    // "no monomorphized instance recorded").
    let core = m3b(
        "let main = fun () ->
    let k = 5 in
    let poly3 a b c = (a, b, c) in
    let p2 = poly3 1 2 in
    let _u = p2 k in
    ()",
    );
    let locals: Vec<&ml8::core::CoreFn> = core
        .functions
        .iter()
        .filter(|f| matches!(f.kind, CFK::Local { .. }))
        .collect();
    assert!(!locals.is_empty(), "instances emitted");
    // Every poly3 instance has arity 3 (free-var/prefix cells included only
    // when the body needs them — poly3's body references nothing outer).
    for l in &locals {
        assert_eq!(l.params.len(), 3, "{}: {:?}", l.label, l.params.iter().map(|p| &p.name).collect::<Vec<_>>());
    }
    assert_unary_value_calls(&core);
}

#[test]
fn m3b_r2_nested_initializer_instance_registers() {
    // Reviewer repro 2: the partial application nested inside another
    // binding's initializer.
    let core = m3b(
        "let main = fun () ->
    let k = 5 in
    let poly3 a b c = (a, b, c) in
    let _u = (let q = poly3 1 2 in q k) in
    ()",
    );
    let locals: Vec<&ml8::core::CoreFn> = core
        .functions
        .iter()
        .filter(|f| matches!(f.kind, CFK::Local { .. }))
        .collect();
    assert!(!locals.is_empty());
    assert_unary_value_calls(&core);
}

#[test]
fn m3b_r2_nested_lambda_initializer_instance() {
    // A nested lambda inside a poly-value binding's scope, referencing the
    // hoisted temp by an ENV-HEAD read (id-only reference). Two paths:
    // - the unannotated binding monomorphizes through mono's local-instance
    //   path (LocFn);
    // - the annotated binding stays a local lambda and LIFTS through the
    //   closure pass — the original panic shape ("free-var read carries a
    //   type"): the scan now derives the env head's type from args+result.
    // Both prepend the hoisted-temp free var as a leading parameter.
    let core = m3b(
        "let main = fun () ->
    let k = 5 in
    let poly3 a b c = (a, b, c) in
    let _u = (let q = poly3 1 2 in (let f = fun z -> (q z, z) in f k)) in
    let _v = (let q2 = poly3 1 2 in
        (let fs : i8 -> (i8 * i8 * i8) * i8 = fun z -> (q2 z, z) in fs k)) in
    ()",
    );
    let f_local = core
        .functions
        .iter()
        .find(|f| matches!(f.kind, CFK::Local { .. }) && f.name == "f")
        .expect("the unannotated nested lambda became a local instance");
    assert_eq!(f_local.params.len(), 2, "free var prepended: {:?}", f_local.params.iter().map(|p| &p.name).collect::<Vec<_>>());
    assert!(matches!(f_local.params[0].ty, CT::Fun(_)), "the hoisted temp's type was derived: {:?}", f_local.params[0].ty);
    let lifted = core
        .functions
        .iter()
        .find(|f| matches!(f.kind, CFK::Lifted { .. }))
        .expect("the annotated nested lambda lifted through the closure pass");
    assert_eq!(lifted.params.len(), 2, "free var prepended: {:?}", lifted.params.iter().map(|p| &p.name).collect::<Vec<_>>());
    assert!(matches!(lifted.params[0].ty, CT::Fun(_)), "env-head type derived: {:?}", lifted.params[0].ty);
    assert_unary_value_calls(&core);
}

#[test]
fn m3b_r2_instance_selection_structural_invariant() {
    // No coincidental wrong-instance selection: two uses at the SAME concrete
    // instantiation share one instance; different instantiations get distinct
    // instances — including under extended sigma.
    let core = m3b(
        "let main = fun () ->
    let k = 5 in
    let poly3 a b c = (a, b, c) in
    let p2 = poly3 1 2 in
    let _u = p2 k in
    let _v = (let q = poly3 1 2 in q k) in
    let _w = (let r = poly3 'x' 'y' in r 9) in
    ()",
    );
    let locals: Vec<&ml8::core::CoreFn> = core
        .functions
        .iter()
        .filter(|f| matches!(f.kind, CFK::Local { .. }) && f.name == "poly3")
        .collect();
    // Labels embed the concrete type args. The i8 instantiation used twice
    // (`p2 k` and the nested `q k`) is ONE shared instance — same concrete
    // key ⇒ same instance (the structural invariant). The char use resolves
    // its own instantiation; the binding-position scan may additionally leave
    // an earlier-sigma (defaulting) instance unreferenced — a documented
    // backstop cost, never a wrong selection (resolution keys are exact
    // concrete types).
    let labels: Vec<&str> = locals.iter().map(|f| f.label.as_str()).collect();
    let i8_instances: Vec<&&str> = labels.iter().filter(|l| l.contains("_i8_i8_i8")).collect();
    assert_eq!(i8_instances.len(), 1, "the i8 instantiation is ONE shared instance: {labels:?}");
    let char_i8: Vec<&&str> = labels.iter().filter(|l| l.contains("char") && l.contains("_i8")).collect();
    assert_eq!(char_i8.len(), 1, "the char×i8 instantiation exists exactly once: {labels:?}");
    assert_unary_value_calls(&core);
}

// ---------------------------------------------------------------------------
// F3 — immediately-applied lambda heads (M2 no longer mutates the head type)
// ---------------------------------------------------------------------------

#[test]
fn m3b_r3_immediately_applied_lambda_heads() {
    // The reviewer's repro set: every shape must lower AND compile through
    // the full pipeline (previously: mono crashed with "`function` is not a
    // function at argument 0").
    for src in [
        "let main = fun () -> let _u = (fun x -> x) 5 in ()",
        "let main = fun () -> let _u = ((fun a b c -> a + b + c) 1 2) 3 in ()",
        "let main = fun () -> let _u = ((fun x -> x) : i8 -> i8) 5 in ()",
        "let main = fun () -> let _u = 5 |> (fun x -> x + 1) in ()",
        // Computed non-Fun head: a parenthesised `if` returning a function,
        // applied immediately.
        "let main = fun () -> let _u = ((if true then (fun x -> x + 1) else (fun x -> x * 2)) : i8 -> i8) 5 in ()",
        // …and a `match` head.
        "let main = fun () -> let _u = (match true with | true -> (fun x -> x) | false -> (fun x -> x * 2)) 9 in ()",
    ] {
        let core = m3b(src);
        // The App node's own result type is the application RESULT (never
        // the mutated head shape): spot-check the simplest case's types.
        if src.contains("(fun x -> x) 5") {
            let apps = m3b_collect(&core, &|e| matches!(e, CE::App { .. }));
            assert!(!apps.is_empty());
            assert!(apps.iter().all(|a| !matches!(a.ty(), CT::Fun(_))), "the App carries the result type: {apps:?}");
        }
    }
}

// ---------------------------------------------------------------------------
// F4 — deep Core chains: iterative handling + the positioned guard
// ---------------------------------------------------------------------------

#[test]
fn m3b_r4_deep_list_literal_full_pipeline() {
    // A 10,000-element flat list literal lowers through mono → closure → rc
    // in a DEBUG build without abort (chain-shaped walkers are iterative),
    // and the program drops safely. Runtime kept reasonable: one compile.
    let n = 10_000usize;
    let items: Vec<String> = (0..n).map(|i| (i % 8).to_string()).collect();
    let src = format!(
        "let len xs = List.length xs\nlet main = fun () -> let _u = len [{}] in ()",
        items.join("; ")
    );
    let core = m3b(&src);
    // Structure preserved: the cons chain survived both passes intact.
    // (No `body.clone()` here — a DEEP clone would recurse per chain level on
    // the test thread; the walk borrows.)
    let main = fn_by_name(&core, "main").remove(0);
    let body = main.body.as_ref().expect("body");
    let mut cons_cells = 0usize;
    m3b_walk(body, &mut |e| {
        if let CE::CtorConstruct { fields, .. } = e {
            if fields.len() == 2 {
                cons_cells += 1;
            }
        }
    });
    assert_eq!(cons_cells, n, "the chain shape survived closure+rc intact");
    assert_unary_value_calls(&core);
    drop(core);
}

#[test]
fn m3b_r4_depth_guard_positioned_diagnostic() {
    // Beyond CORE_DEPTH_LIMIT: a clean POSITIONED diagnostic — never an
    // abort. (13,000 elements → depth ~13,003.)
    use ml8::core::CORE_DEPTH_LIMIT;
    let n = (CORE_DEPTH_LIMIT + 1_000) as usize;
    let items: Vec<String> = (0..n).map(|i| (i % 8).to_string()).collect();
    let src = format!(
        "let len xs = List.length xs\nlet main = fun () -> let _u = len [{}] in ()",
        items.join("; ")
    );
    let decls = parse(&src);
    let typed = typecheck_program(&decls).expect("typecheck");
    let err = match ml8::compile_to_core(&typed) {
        Ok(_) => panic!("the depth guard did not fire at n={n}"),
        Err(e) => e,
    };
    assert!(err.msg.contains("exceeds the supported limit"), "guard message: {}", err.msg);
    assert!(err.msg.contains("split the literal"), "guard guidance: {}", err.msg);
    // Positioned: the span points inside the source.
    assert!(err.span.start > 0 && err.span.start < src.len(), "guard span {:?} inside the source", err.span);
}

#[test]
fn m3b_r4_moderate_chain_transforms_correctly() {
    // A moderate deep chain (300) transforms correctly through both passes:
    // the fast path preserves every cell and head.
    let n = 300usize;
    let items: Vec<String> = (0..n).map(|i| (i % 100).to_string()).collect();
    let src = format!(
        "let len xs = List.length xs\nlet main = fun () -> let _u = len [{}] in ()",
        items.join("; ")
    );
    let core = m3b(&src);
    let main = fn_by_name(&core, "main").remove(0);
    let body = main.body.as_ref().expect("body");
    let mut heads = vec![];
    m3b_walk(body, &mut |e| {
        if let CE::CtorConstruct { fields, .. } = e {
            if fields.len() == 2 {
                heads.push(fields[0].ty().clone());
            }
        }
    });
    assert_eq!(heads.len(), n);
    assert!(heads.iter().all(|t| matches!(t, CT::Int(_))), "heads preserved");
}

// ---------------------------------------------------------------------------
// F6 — wrapper result types; F9 — layout ceilings
// ---------------------------------------------------------------------------

#[test]
fn m3b_r6_every_body_type_equals_declared_ret() {
    // Invariant: for every function instance, the body's type IS the declared
    // result type (mid-stage wrappers return the next stage's record type).
    let core = m3b(
        "let add3 a b c = a + b + c
let take f = f
let main = fun () ->
    let p1 = add3 1 in
    let _t = take p1 in
    let _r = p1 2 3 in
    ()",
    );
    for f in &core.functions {
        let body = f.body.as_ref().unwrap_or_else(|| panic!("{} has no body", f.label));
        // M3b-synthesized wrapper types are not interned (mono owns the
        // interner), so compare by structural rendering.
        assert_eq!(
            format!("{:?}", body.ty()),
            format!("{:?}", f.ret),
            "{}: body type != ret",
            f.label
        );
    }
}

#[test]
fn m3b_r9_tuple_ceiling_rejected() {
    // F9: a tuple whose packed payload would exceed the block format ceiling
    // (16,384 × i32 = 65,536 > 65,535) is a clean error, not a wrapped u16
    // offset.
    let n = 16_384usize;
    let items = vec!["1"; n];
    let ty_ann = format!("{}i32", vec!["i32 * "; n - 1].concat());
    let src = format!("let t : {ty_ann} = ({})\nlet main = fun () -> ()", items.join(", "));
    let msg = {
        let decls = parse(&src);
        let typed = typecheck_program(&decls).expect("typecheck");
        match ml8::compile_to_core(&typed) {
            Ok(_) => panic!("the tuple ceiling check did not fire"),
            Err(e) => e.msg,
        }
    };
    assert!(msg.contains("ceiling"), "ceiling diagnostic: {msg}");
}

// ---------------------------------------------------------------------------
// probe14-style: eq_plans consumed in pre-order (order pinned, not just count)
// ---------------------------------------------------------------------------

#[test]
fn m3b_r14_eq_plans_pre_order_consumption() {
    // The table's order IS the pass's walk order: function bodies by id
    // (pre-order), then global initialisers by `inits` — an M4 consumer can
    // zip its own walk against `rc.eq_plans` entry by entry.
    let core = m3b(
        "type col = Red | Green | Blue
let cmp_int a b = a = b
let cmp_str a b = a = b
let cmp_opt a b = a = b
let cmp_col a b = a = b
let g_cmp a b = a = b
let main = fun () ->
    let _a = cmp_int 1 2
    let _b = cmp_str \"s\" \"t\"
    let _c = cmp_opt (Some 1) (Some 2)
    let _d = cmp_col Red Green
    let _u = g_cmp 1 2
    let _v = g_cmp \"s\" \"t\"
    ()",
    );
    // The expected plan sequence: walk the final IR exactly the way the pass
    // did (functions by id, then inits; pre-order within each body) and
    // recompute each Eq node's plan with the same pure function.
    let mut expected_kinds = vec![];
    for f in &core.functions {
        if let Some(b) = &f.body {
            m3b_walk(b, &mut |e| {
                if let CE::Eq { cmp_ty, .. } = e {
                    let p = ml8::rc::eq_plan_of(cmp_ty, &core).expect("plan");
                    expected_kinds.push(describe_plan_kind(&p));
                }
            });
        }
    }
    for gid in &core.inits {
        if let Some(i) = &core.global_at(*gid).init {
            m3b_walk(i, &mut |e| {
                if let CE::Eq { cmp_ty, .. } = e {
                    let p = ml8::rc::eq_plan_of(cmp_ty, &core).expect("plan");
                    expected_kinds.push(describe_plan_kind(&p));
                }
            });
        }
    }
    let actual_kinds: Vec<String> = core.rc.eq_plans.iter().map(|p| describe_plan_kind(p)).collect();
    assert_eq!(actual_kinds, expected_kinds, "eq_plans order/content pinned");
    // Content spot-checks: int → Scalar, string → Seq, option → Adt, col →
    // Adt (immediate ctor tags still tag-dispatched).
    assert!(actual_kinds.iter().any(|k| k == "Scalar"), "{actual_kinds:?}");
    assert!(actual_kinds.iter().any(|k| k == "Seq"), "{actual_kinds:?}");
    assert!(actual_kinds.iter().any(|k| k.starts_with("Adt#")), "Adt plans: {actual_kinds:?}");
}

fn describe_plan_kind(p: &EqPlan) -> String {
    match p {
        EqPlan::Scalar => "Scalar".into(),
        EqPlan::Seq => "Seq".into(),
        EqPlan::Tuple(v) => format!("Tuple[{}]", v.len()),
        EqPlan::Adt { inst, tag_fields } => format!("Adt#{inst}({})", tag_fields.len()),
        EqPlan::ListSpine { inst, .. } => format!("ListSpine#{inst}"),
        EqPlan::Recursive { inst } => format!("Recursive#{inst}"),
        EqPlan::Impossible => "Impossible".into(),
    }
}

// ---------------------------------------------------------------------------
// probe8-style: tail call with a heap accumulator — releases precede the jump
// ---------------------------------------------------------------------------

#[test]
fn m3b_r8_tailcall_heap_accumulator_releases_before_jump() {
    let core = m3b(
        "let rec go xs acc =
    match xs with
    | [] -> acc
    | h :: t -> go t (h :: acc)
let main = fun () -> let _u = go [1; 2] [3] in ()",
    );
    let go = fn_by_name(&core, "go").remove(0);
    let body = go.body.as_ref().expect("body").clone();
    // The recursive call is tail-marked…
    let mut tail_ok = false;
    m3b_walk(&body, &mut |e| {
        if let CE::App { callee: CC::Func { .. }, tail: TailMark::DirectTail, .. } = e {
            tail_ok = true;
        }
    });
    assert!(tail_ok, "the accumulator loop is a marked tail call");
    // …and the jump is preceded by release chains: a Sequence whose RHS is
    // the tail-marked App and whose LHS contains Releases (the cons cell and
    // the accumulator are heap-typed — the pre-jump protocol must release
    // them; the retained copies ride the argument temps).
    let mut rel_before_app = false;
    fn lhs_has_release(e: &CE) -> bool {
        let mut found = false;
        m3b_walk(e, &mut |x| {
            if matches!(x, CE::Release { .. }) {
                found = true;
            }
        });
        found
    }
    m3b_walk(&body, &mut |e| {
        if let CE::Sequence { lhs, rhs, .. } = e {
            if matches!(rhs.as_ref(), CE::App { tail: TailMark::DirectTail, .. }) && lhs_has_release(lhs) {
                rel_before_app = true;
            }
        }
    });
    assert!(rel_before_app, "releases precede the tail jump");
}

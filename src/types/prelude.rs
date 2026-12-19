use std::collections::HashMap;
use std::sync::Arc;

use crate::span::Span;
use crate::unify::Typer;

use super::{AdtDef, CtorInfo, Env, Prim, RefKind, SchField, Scheme, TypeCtor, UType, ValueInfo, VarKind};

/// The 12 compiler-provided namespaces (brief §4/§5).
pub const NAMESPACES: [&str; 12] = [
    "List",
    "Option",
    "Result",
    "String",
    "Bytes",
    "Char",
    "Print",
    "Debug",
    "File",
    "Dir",
    "Sys",
    "raw",
];

// ---------------------------------------------------------------------------
// Prelude construction
// ---------------------------------------------------------------------------

/// The six integer type names, in conversion-table order.
const INT_NAMES: [&str; 6] = ["i8", "i16", "i32", "u8", "u16", "u32"];

/// Build the compiler-provided prelude: ADTs + constructors, flat
/// conversions and the namespace signature tables — the STANDALONE path:
/// every namespace table is installed as builtin targets (the M3/M4
/// `ml8_ns_*` interface). The M5 combined path uses
/// [`build_prelude_combined`]. Type variables inside scheme bodies are
/// allocated here (and never unified — prelude schemes are only ever
/// *instantiated*, never used directly).
pub fn build_prelude(typer: &mut Typer) -> Env {
    let (mut env, sigs) = build_prelude_base(typer);
    for (ns, members) in sigs {
        env.insert_namespace(ns, members);
    }
    env
}

/// M5 combined path (stdlib compiled by the same pipeline): the prelude as
/// above, but ONLY the `raw` namespace is installed for resolution — the
/// other eleven are supplied by the compiled stdlib definitions (their
/// members register as real top-level bindings). Returns the full expected
/// signature tables for [`crate::stdlib::verify_signatures`].
pub fn build_prelude_combined(typer: &mut Typer) -> (Env, HashMap<String, HashMap<String, ValueInfo>>) {
    let (mut env, sigs) = build_prelude_base(typer);
    if let Some(raw) = sigs.get("raw") {
        env.insert_namespace("raw".to_string(), raw.clone());
    }
    (env, sigs)
}

/// The prelude without any namespace installation: ADTs + constructors,
/// flat conversions, reserved names, plus the expected §5 signature tables
/// (not installed — the callers decide: [`build_prelude`] installs all,
/// [`build_prelude_combined`] installs `raw` only).
fn build_prelude_base(typer: &mut Typer) -> (Env, HashMap<String, HashMap<String, ValueInfo>>) {
    let mut env = Env::new();
    let mut globals: HashMap<String, ValueInfo> = HashMap::new();
    let mut types: HashMap<String, Arc<TypeCtor>> = HashMap::new();
    let mut ctors: HashMap<String, Arc<CtorInfo>> = HashMap::new();
    let mut reserved: Vec<String> = vec!["raw".to_string()];

    // -- prelude ADTs (brief §5) --------------------------------------------
    // `list 'a = [] | :: of 'a * 'a list` — the `::` tail field references
    // the list ADT itself; the field builder closure receives the
    // `Arc<AdtDef>` so self-reference is direct (recursion lives in the
    // Arc identity).
    make_builtin_adt(
        &mut types,
        &mut ctors,
        "list",
        vec!["a".to_string()],
        vec![
            ("[]".to_string(), Box::new(|_def| vec![])),
            (
                "::".to_string(),
                Box::new(|def| {
                    vec![SchField::Slot(0), SchField::Adt(def.clone(), vec![SchField::Slot(0)])]
                }),
            ),
        ],
    );
    make_builtin_adt(
        &mut types,
        &mut ctors,
        "option",
        vec!["a".to_string()],
        vec![
            ("None".to_string(), Box::new(|_def| vec![])),
            ("Some".to_string(), Box::new(|_def| vec![SchField::Slot(0)])),
        ],
    );
    make_builtin_adt(
        &mut types,
        &mut ctors,
        "result",
        vec!["a".to_string(), "e".to_string()],
        vec![
            ("Ok".to_string(), Box::new(|_def| vec![SchField::Slot(0)])),
            ("Error".to_string(), Box::new(|_def| vec![SchField::Slot(1)])),
        ],
    );
    make_builtin_adt(
        &mut types,
        &mut ctors,
        "sys_error",
        vec![],
        vec![
            ("Protocol".to_string(), Box::new(|_def| vec![])),
            ("Timeout".to_string(), Box::new(|_def| vec![])),
            ("NotAvailable".to_string(), Box::new(|_def| vec![])),
            ("Format".to_string(), Box::new(|_def| vec![])),
            ("TooLarge".to_string(), Box::new(|_def| vec![])),
            ("Other".to_string(), Box::new(|_def| vec![SchField::Prim(Prim::U8)])),
        ],
    );

    // -- flat conversions (brief §3.1): 30 ordered integer pairs + chars ----
    for s in INT_NAMES {
        for d in INT_NAMES {
            if s == d {
                continue;
            }
            let src = Prim::from_name(s).unwrap();
            let dst = Prim::from_name(d).unwrap();
            let name = format!("{s}_to_{d}");
            let ty = UType::fun(UType::Prim(src), UType::Prim(dst));
            globals.insert(name.clone(), ValueInfo::mono(ty, RefKind::Builtin, Span::default()));
            reserved.push(name);
        }
    }
    for (name, src, dst) in [
        ("char_to_u8", Prim::Char, Prim::U8),
        ("u8_to_char", Prim::U8, Prim::Char),
    ] {
        let ty = UType::fun(UType::Prim(src), UType::Prim(dst));
        globals.insert(name.to_string(), ValueInfo::mono(ty, RefKind::Builtin, Span::default()));
        reserved.push(name.to_string());
    }

    env.set_globals(globals);
    env.set_types(types);
    env.set_ctors(ctors);
    env.reserve_names(&reserved);

    // -- the expected §5 signature tables (not installed here) -------------
    let sigs = namespace_signatures(typer, &env);
    (env, sigs)
}

impl Env {
    fn reserve_names(&mut self, names: &[String]) {
        Arc::make_mut(&mut self.reserved_values).extend(names.iter().cloned());
    }
}

/// One constructor factory: the builder produces the constructor's scheme
/// fields from the ADT's own `Arc` (type alias keeps the signature readable).
type CtorFactory = Box<dyn FnOnce(&Arc<AdtDef>) -> Vec<SchField>>;

/// Build one builtin ADT and register its type constructor + constructors.
/// Each constructor's field tree is built by a closure receiving the
/// `Arc<AdtDef>` (so a constructor can reference its own ADT — `::`).
fn make_builtin_adt(
    types: &mut HashMap<String, Arc<TypeCtor>>,
    ctors: &mut HashMap<String, Arc<CtorInfo>>,
    name: &str,
    tyvars: Vec<String>,
    ctor_defs: Vec<(String, CtorFactory)>,
) -> Arc<AdtDef> {
    let def = Arc::new(AdtDef {
        name: name.to_string(),
        tyvar_names: tyvars,
        ctors: std::sync::Mutex::new(vec![]),
        builtin: true,
    });
    for (cname, build) in ctor_defs {
        let fields = build(&def);
        let info = Arc::new(CtorInfo {
            name: cname.clone(),
            adt: def.clone(),
            fields,
            span: Span::default(),
        });
        ctors.insert(cname, info.clone());
        def.ctors.lock().unwrap().push(info);
    }
    types.insert(
        name.to_string(),
        Arc::new(TypeCtor {
            def: def.clone(),
            name: name.to_string(),
            arity: def.tyvar_names.len(),
            span: Span::default(),
        }),
    );
    def
}

// ---------------------------------------------------------------------------
// Namespace signature tables (brief §5 / §3.4 — exact member signatures)
// ---------------------------------------------------------------------------

/// A fresh ordinary variable (unnamed; diagnostics show `'_`).
fn tv(typer: &mut Typer) -> u32 {
    typer.new_var(VarKind::Ordinary)
}

/// Collect every variable id occurring in `ty` (prelude scheme bodies are
/// allocated fresh and never unified, so every variable of a prelude scheme
/// is quantified).
fn collect_vars(ty: &UType, out: &mut Vec<u32>) {
    match ty {
        UType::Var(id) => {
            if !out.contains(id) {
                out.push(*id);
            }
        }
        UType::Prim(_) => {}
        UType::Adt(_, args) | UType::Tuple(args) => {
            for a in args.iter() {
                collect_vars(a, out);
            }
        }
        UType::Fun(f) => {
            collect_vars(&f.arg, out);
            collect_vars(&f.res, out);
        }
    }
}

/// Register one namespace member with its (poly)scheme body.
fn member(ns: &mut HashMap<String, ValueInfo>, name: &str, ty: UType) {
    let mut quantified = Vec::new();
    collect_vars(&ty, &mut quantified);
    ns.insert(
        name.to_string(),
        ValueInfo {
            scheme: Scheme { ty, quantified, constraints: vec![] },
            kind: RefKind::NamespaceMember,
            span: Span::default(),
            slot: 0,
        },
    );
}

/// The expected namespace signature tables (brief §5/§3.4 — transcribed
/// exactly; arrows are right-associative throughout: `a -> b -> c` =
/// `a -> (b -> c)`). Two consumers: [`build_prelude`] installs them as the
/// standalone builtin-resolution path, and the M5 combined path verifies
/// the compiled stdlib against them ([`crate::stdlib::verify_signatures`]).
/// The ADT identities come from `env`'s prelude type table, so expected
/// and loaded schemes share the same `Arc<AdtDef>`s.
pub fn namespace_signatures(typer: &mut Typer, env: &Env) -> HashMap<String, HashMap<String, ValueInfo>> {
    let mut tables: HashMap<String, HashMap<String, ValueInfo>> = HashMap::new();
    let list = env.get_type_ctor("list").unwrap().def.clone();
    let option = env.get_type_ctor("option").unwrap().def.clone();
    let result = env.get_type_ctor("result").unwrap().def.clone();
    let sys_error = env.get_type_ctor("sys_error").unwrap().def.clone();
    // Fresh primitive UType per use (UType is not Copy; sharing is
    // irrelevant for leaves and avoids move errors).
    macro_rules! pt {
        ($p:expr) => {
            UType::Prim($p)
        };
    }
    let lst = |def: &Arc<AdtDef>, a: UType| UType::adt(def.clone(), vec![a]);

    // -- List -----------------------------------------------------------------
    {
        let mut ns: HashMap<String, ValueInfo> = HashMap::new();
        let a = tv(typer);
        let b = tv(typer);
        member(
            &mut ns,
            "map",
            UType::fun(
                UType::fun(UType::Var(a), UType::Var(b)),
                UType::fun(lst(&list, UType::Var(a)), lst(&list, UType::Var(b))),
            ),
        );
        let a = tv(typer);
        member(&mut ns, "filter", UType::fun(UType::fun(UType::Var(a), pt!(Prim::Bool)), UType::fun(lst(&list, UType::Var(a)), lst(&list, UType::Var(a)))));
        let b = tv(typer);
        let a = tv(typer);
        member(
            &mut ns,
            "fold_left",
            // ('b -> 'a -> 'b) -> 'b -> list 'a -> 'b   (right-associative!)
            UType::fun(
                UType::fun(UType::Var(b), UType::fun(UType::Var(a), UType::Var(b))),
                UType::fun(UType::Var(b), UType::fun(lst(&list, UType::Var(a)), UType::Var(b))),
            ),
        );
        let a = tv(typer);
        let b = tv(typer);
        member(
            &mut ns,
            "fold_right",
            UType::fun(
                UType::fun(UType::Var(a), UType::fun(UType::Var(b), UType::Var(b))),
                UType::fun(lst(&list, UType::Var(a)), UType::fun(UType::Var(b), UType::Var(b))),
            ),
        );
        let a = tv(typer);
        member(&mut ns, "length", UType::fun(lst(&list, UType::Var(a)), pt!(Prim::U16)));
        let a = tv(typer);
        member(&mut ns, "append", UType::fun(lst(&list, UType::Var(a)), UType::fun(lst(&list, UType::Var(a)), lst(&list, UType::Var(a)))));
        let a = tv(typer);
        member(&mut ns, "rev", UType::fun(lst(&list, UType::Var(a)), lst(&list, UType::Var(a))));
        let a = tv(typer);
        member(&mut ns, "nth", UType::fun(lst(&list, UType::Var(a)), UType::fun(pt!(Prim::U16), lst(&option, UType::Var(a)))));
        let a = tv(typer);
        member(&mut ns, "find", UType::fun(UType::fun(UType::Var(a), pt!(Prim::Bool)), UType::fun(lst(&list, UType::Var(a)), lst(&option, UType::Var(a)))));
        let a = tv(typer);
        member(&mut ns, "exists", UType::fun(UType::fun(UType::Var(a), pt!(Prim::Bool)), UType::fun(lst(&list, UType::Var(a)), pt!(Prim::Bool))));
        let a = tv(typer);
        member(&mut ns, "for_all", UType::fun(UType::fun(UType::Var(a), pt!(Prim::Bool)), UType::fun(lst(&list, UType::Var(a)), pt!(Prim::Bool))));
        tables.insert("List".to_string(), ns);
    }

    // -- Option ---------------------------------------------------------------
    {
        let mut ns: HashMap<String, ValueInfo> = HashMap::new();
        let a = tv(typer);
        let b = tv(typer);
        member(&mut ns, "map", UType::fun(UType::fun(UType::Var(a), UType::Var(b)), UType::fun(lst(&option, UType::Var(a)), lst(&option, UType::Var(b)))));
        let a = tv(typer);
        let b = tv(typer);
        member(&mut ns, "bind", UType::fun(UType::fun(UType::Var(a), lst(&option, UType::Var(b))), UType::fun(lst(&option, UType::Var(a)), lst(&option, UType::Var(b)))));
        let a = tv(typer);
        member(&mut ns, "is_some", UType::fun(lst(&option, UType::Var(a)), pt!(Prim::Bool)));
        let a = tv(typer);
        member(&mut ns, "is_none", UType::fun(lst(&option, UType::Var(a)), pt!(Prim::Bool)));
        let a = tv(typer);
        member(&mut ns, "default", UType::fun(UType::Var(a), UType::fun(lst(&option, UType::Var(a)), UType::Var(a))));
        tables.insert("Option".to_string(), ns);
    }

    // -- Result ---------------------------------------------------------------
    {
        let mut ns: HashMap<String, ValueInfo> = HashMap::new();
        let a = tv(typer);
        let b = tv(typer);
        let e = tv(typer);
        member(
            &mut ns,
            "map",
            UType::fun(
                UType::fun(UType::Var(a), UType::Var(b)),
                UType::fun(
                    UType::adt(result.clone(), vec![UType::Var(a), UType::Var(e)]),
                    UType::adt(result.clone(), vec![UType::Var(b), UType::Var(e)]),
                ),
            ),
        );
        let a = tv(typer);
        let e = tv(typer);
        let f = tv(typer);
        member(
            &mut ns,
            "map_error",
            UType::fun(
                UType::fun(UType::Var(e), UType::Var(f)),
                UType::fun(
                    UType::adt(result.clone(), vec![UType::Var(a), UType::Var(e)]),
                    UType::adt(result.clone(), vec![UType::Var(a), UType::Var(f)]),
                ),
            ),
        );
        let a = tv(typer);
        let b = tv(typer);
        let e = tv(typer);
        member(
            &mut ns,
            "bind",
            UType::fun(
                UType::fun(UType::Var(a), UType::adt(result.clone(), vec![UType::Var(b), UType::Var(e)])),
                UType::fun(
                    UType::adt(result.clone(), vec![UType::Var(a), UType::Var(e)]),
                    UType::adt(result.clone(), vec![UType::Var(b), UType::Var(e)]),
                ),
            ),
        );
        let a = tv(typer);
        let e = tv(typer);
        member(&mut ns, "is_ok", UType::fun(UType::adt(result.clone(), vec![UType::Var(a), UType::Var(e)]), pt!(Prim::Bool)));
        let a = tv(typer);
        let e = tv(typer);
        member(&mut ns, "is_error", UType::fun(UType::adt(result.clone(), vec![UType::Var(a), UType::Var(e)]), pt!(Prim::Bool)));
        tables.insert("Result".to_string(), ns);
    }

    // -- String ----------------------------------------------------------------
    {
        let mut ns: HashMap<String, ValueInfo> = HashMap::new();
        member(&mut ns, "length", UType::fun(pt!(Prim::String), pt!(Prim::U16)));
        member(&mut ns, "get", UType::fun(pt!(Prim::String), UType::fun(pt!(Prim::U16), lst(&option, pt!(Prim::Char)))));
        member(&mut ns, "concat", UType::fun(pt!(Prim::String), UType::fun(pt!(Prim::String), pt!(Prim::String))));
        member(&mut ns, "compare", UType::fun(pt!(Prim::String), UType::fun(pt!(Prim::String), pt!(Prim::I8))));
        member(&mut ns, "equal", UType::fun(pt!(Prim::String), UType::fun(pt!(Prim::String), pt!(Prim::Bool))));
        member(&mut ns, "to_bytes", UType::fun(pt!(Prim::String), pt!(Prim::Bytes)));
        member(&mut ns, "of_bytes", UType::fun(pt!(Prim::Bytes), pt!(Prim::String)));
        tables.insert("String".to_string(), ns);
    }

    // -- Bytes ------------------------------------------------------------------
    {
        let mut ns: HashMap<String, ValueInfo> = HashMap::new();
        member(&mut ns, "create", UType::fun(pt!(Prim::U16), pt!(Prim::Bytes)));
        member(&mut ns, "length", UType::fun(pt!(Prim::Bytes), pt!(Prim::U16)));
        member(&mut ns, "get", UType::fun(pt!(Prim::Bytes), UType::fun(pt!(Prim::U16), lst(&option, pt!(Prim::U8)))));
        member(&mut ns, "set", UType::fun(pt!(Prim::Bytes), UType::fun(pt!(Prim::U16), UType::fun(pt!(Prim::U8), pt!(Prim::Bool)))));
        member(&mut ns, "copy", UType::fun(pt!(Prim::Bytes), pt!(Prim::Bytes)));
        member(&mut ns, "fill", UType::fun(pt!(Prim::Bytes), UType::fun(pt!(Prim::U8), pt!(Prim::Unit))));
        tables.insert("Bytes".to_string(), ns);
    }

    // -- Char -------------------------------------------------------------------
    {
        let mut ns: HashMap<String, ValueInfo> = HashMap::new();
        member(&mut ns, "to_u8", UType::fun(pt!(Prim::Char), pt!(Prim::U8)));
        member(&mut ns, "of_u8", UType::fun(pt!(Prim::U8), pt!(Prim::Char)));
        for name in ["is_digit", "is_alpha", "is_alnum", "is_space", "is_upper", "is_lower"] {
            member(&mut ns, name, UType::fun(pt!(Prim::Char), pt!(Prim::Bool)));
        }
        tables.insert("Char".to_string(), ns);
    }

    // -- Print --------------------------------------------------------------------
    {
        let mut ns: HashMap<String, ValueInfo> = HashMap::new();
        member(&mut ns, "char", UType::fun(pt!(Prim::Char), pt!(Prim::Unit)));
        member(&mut ns, "string", UType::fun(pt!(Prim::String), pt!(Prim::Unit)));
        for (name, p) in [
            ("i8", pt!(Prim::I8)),
            ("i16", UType::Prim(Prim::I16)),
            ("i32", UType::Prim(Prim::I32)),
            ("u8", pt!(Prim::U8)),
            ("u16", pt!(Prim::U16)),
            ("u32", pt!(Prim::U32)),
        ] {
            member(&mut ns, name, UType::fun(p, pt!(Prim::Unit)));
        }
        member(&mut ns, "newline", UType::fun(pt!(Prim::Unit), pt!(Prim::Unit)));
        tables.insert("Print".to_string(), ns);
    }

    // -- Debug --------------------------------------------------------------------
    {
        let mut ns: HashMap<String, ValueInfo> = HashMap::new();
        member(&mut ns, "char", UType::fun(pt!(Prim::Char), pt!(Prim::Unit)));
        member(&mut ns, "string", UType::fun(pt!(Prim::String), pt!(Prim::Unit)));
        tables.insert("Debug".to_string(), ns);
    }

    // -- File ----------------------------------------------------------------------
    {
        let mut ns: HashMap<String, ValueInfo> = HashMap::new();
        member(&mut ns, "open", UType::fun(pt!(Prim::String), UType::adt(result.clone(), vec![pt!(Prim::File), UType::adt(sys_error.clone(), vec![])])));
        member(&mut ns, "close", UType::fun(pt!(Prim::File), pt!(Prim::Unit)));
        member(&mut ns, "read", UType::fun(pt!(Prim::File), UType::fun(pt!(Prim::U16), UType::adt(result.clone(), vec![pt!(Prim::Bytes), UType::adt(sys_error.clone(), vec![])]))));
        member(&mut ns, "read_all", UType::fun(pt!(Prim::String), UType::adt(result.clone(), vec![pt!(Prim::Bytes), UType::adt(sys_error.clone(), vec![])])));
        tables.insert("File".to_string(), ns);
    }

    // -- Dir -------------------------------------------------------------------------
    {
        let mut ns: HashMap<String, ValueInfo> = HashMap::new();
        // list : string -> result (list (string * u32 * bool)) sys_error
        let entries = UType::adt(list.clone(), vec![UType::tuple(vec![pt!(Prim::String), pt!(Prim::U32), pt!(Prim::Bool)])]);
        member(
            &mut ns,
            "list",
            UType::fun(pt!(Prim::String), UType::adt(result, vec![entries, UType::adt(sys_error, vec![])])),
        );
        tables.insert("Dir".to_string(), ns);
    }

    // -- Sys ----------------------------------------------------------------------------
    {
        let mut ns: HashMap<String, ValueInfo> = HashMap::new();
        member(&mut ns, "command_line", UType::fun(pt!(Prim::Unit), UType::adt(list.clone(), vec![pt!(Prim::String)])));
        member(&mut ns, "args", UType::fun(pt!(Prim::Unit), UType::adt(list, vec![pt!(Prim::String)])));
        member(&mut ns, "read_char", UType::fun(pt!(Prim::Unit), UType::adt(option, vec![pt!(Prim::Char)])));
        member(&mut ns, "print_error", UType::fun(pt!(Prim::U8), pt!(Prim::Unit)));
        member(&mut ns, "kernel_version", UType::fun(pt!(Prim::Unit), UType::tuple(vec![pt!(Prim::U8), pt!(Prim::U8), pt!(Prim::U8)])));
        member(&mut ns, "exit", UType::fun(pt!(Prim::Unit), pt!(Prim::Unit)));
        tables.insert("Sys".to_string(), ns);
    }

    // -- raw (lowercase; brief §3.4) ----------------------------------------------------
    {
        let mut ns: HashMap<String, ValueInfo> = HashMap::new();
        member(&mut ns, "peek8", UType::fun(pt!(Prim::U16), pt!(Prim::U8)));
        member(&mut ns, "poke8", UType::fun(pt!(Prim::U16), UType::fun(pt!(Prim::U8), pt!(Prim::Unit))));
        member(&mut ns, "addr_of", UType::fun(pt!(Prim::Bytes), pt!(Prim::U16)));
        member(&mut ns, "syscall", UType::fun(pt!(Prim::U8), UType::fun(pt!(Prim::U16), UType::fun(pt!(Prim::U16), UType::fun(pt!(Prim::U16), pt!(Prim::U16))))));
        tables.insert("raw".to_string(), ns);
    }
    tables
}

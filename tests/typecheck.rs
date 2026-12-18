//! M2 acceptance tests (IMPLEMENTATION-PLAN M2 tasks 1–6): name resolution /
//! scoping, HM inference with integer-kind defaulting, equality-safe and
//! ordered constraints (incl. the M3 leftover handoff), exhaustiveness and
//! irrefutability, assignment/extern/main rules, the CLI behaviour, and the
//! fixture sweeps over `tests/fixtures/m2/{pos,neg}`.
//!
//! These tests complement `tests/frontend.rs` (M1, parse-level): M1's
//! positive fixtures are parse/golden fixtures that deliberately do NOT
//! typecheck (they reference undeclared names), so they stay library-level
//! parse tests; the M2 fixtures under `tests/fixtures/m2/` are full
//! typecheck fixtures.

use ml8::infer::{typecheck_program, Callee, TypedDecl, TypedExpr as TypedExprNode, TypedProgram};
use ml8::types::ConstraintKind;
use ml8::unify::TypeError;
use std::fs;
use std::path::Path;
use std::process::Command;
use std::time::Instant;

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

fn parse(src: &str) -> Vec<ml8::ast::Decl> {
    ml8::parse_program(src).unwrap_or_else(|e| panic!("parse failed: {e:?}"))
}

fn tc(src: &str) -> Result<TypedProgram, TypeError> {
    typecheck_program(&parse(src))
}

fn ok(src: &str) -> TypedProgram {
    tc(src).unwrap_or_else(|e| panic!("expected success, got: {}", e.msg))
}

fn err(src: &str) -> String {
    match tc(src) {
        Ok(_) => panic!("expected a type error, program typechecked"),
        Err(e) => e.msg,
    }
}

/// A minimal entry point appended to programs under test.
fn with_main(body: &str) -> String {
    format!("{body}\nlet main = fun () -> ()\n")
}

fn ty_of(prog: &TypedProgram, name: &str) -> String {
    prog.scheme_str(name)
        .unwrap_or_else(|| panic!("no top-level value `{name}`"))
}

fn kind_of(prog: &TypedProgram, name: &str) -> ml8::types::RefKind {
    prog.top_values
        .iter()
        .find(|t| t.name == name)
        .unwrap_or_else(|| panic!("no top-level value `{name}`"))
        .kind
}

fn fixture_dir(sub: &str) -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("fixtures")
        .join("m2")
        .join(sub)
}

fn fixtures(sub: &str) -> Vec<std::path::PathBuf> {
    let mut entries: Vec<_> = fs::read_dir(fixture_dir(sub))
        .unwrap_or_else(|e| panic!("missing {:?}: {e}", fixture_dir(sub)))
        .map(|r| r.unwrap().path())
        .filter(|p| p.extension().map(|e| e == "ml8").unwrap_or(false))
        .collect();
    entries.sort();
    assert!(!entries.is_empty(), "no {sub} fixtures found");
    entries
}

// ---------------------------------------------------------------------------
// Fixture sweeps
// ---------------------------------------------------------------------------

#[test]
fn m2_positive_fixtures_typecheck() {
    for path in fixtures("pos") {
        let src = fs::read_to_string(&path).unwrap();
        ok(&src);
    }
}

/// Pinned expected diagnostic substrings for every negative fixture
/// (M2 review F5): each fixture must fail with ITS OWN error class — a
/// regressed class can no longer pass via a missing-`main` (or any other)
/// error. The sweep also asserts the map and the fixture directory agree.
const NEG_EXPECTED: &[(&str, &str)] = &[
    ("arrow_param_extern", "arrow types are not allowed as extern parameters"),
    ("assign_compound", "bare top-level mutable global identifier"),
    ("assign_local", "cannot assign to local binding"),
    ("bad_ordering", "requires an ordered type"),
    ("bare_fielded_ctor", "takes 1 field(s)"),
    ("duplicate_binder", "duplicate binder `a`"),
    ("duplicate_ctor", "duplicate constructor `A`"),
    ("duplicate_value", "duplicate top-level name `x`"),
    ("extern_typevar", "extern types are monomorphic"),
    ("file_equality", "equality-safe type, but `file`"),
    ("fn_equality", "contains a function value"),
    ("forward_type", "unknown type `later`"),
    ("forward_value", "unknown name `b`"),
    ("let_mutable_no_annotation", "requires a `: t` type annotation"),
    ("missing_main", "missing entry point"),
    ("mixed_widths", "`i16` does not match `i8`"),
    ("namespace_as_value", "compiler-provided namespace"),
    ("non_exhaustive_adt", "`Green` case"),
    ("non_exhaustive_int_literals", "wildcard or variable arm"),
    ("non_exhaustive_list", "`::` case"),
    ("non_scalar_extern", "not a scalar type"),
    ("out_of_range_literal", "out of range for `i8`"),
    ("out_of_range_pattern", "out of range for `i8`"),
    ("polymorphic_recursion", "polymorphic recursion"),
    ("refutable_param", "refutable pattern in parameter position"),
    ("string_too_long", "65533-byte representable content ceiling"),
    ("unknown_member", "unknown member `List.nope`"),
    ("unknown_namespace", "unknown namespace `Foo`"),
    ("unknown_type", "unknown type `nosuch`"),
    ("wrong_main", "`main : unit -> unit` is required"),
];

#[test]
fn m2_negative_fixtures_fail() {
    let stems: Vec<String> = fixtures("neg")
        .iter()
        .map(|p| p.file_stem().unwrap().to_string_lossy().into_owned())
        .collect();
    assert_eq!(NEG_EXPECTED.len(), stems.len(), "expectation map and fixture dir disagree");
    for stem in &stems {
        assert!(
            NEG_EXPECTED.iter().any(|(n, _)| n == stem),
            "no pinned expectation for fixture {stem}"
        );
    }
    for (stem, expected) in NEG_EXPECTED {
        let path = fixture_dir("neg").join(format!("{stem}.ml8"));
        let src = fs::read_to_string(&path).unwrap();
        // They must PARSE (M1 accepted the shapes) and fail TYPECHECKING
        // with their own pinned error class.
        let _ = parse(&src);
        let m = err(&src);
        assert!(m.contains(expected), "fixture {stem}: expected `{expected}` in: {m}");
    }
}

// ---------------------------------------------------------------------------
// Positive: inference, defaulting, principal types, annotations
// ---------------------------------------------------------------------------

#[test]
fn principal_identity_and_defaulting() {
    let prog = ok(&with_main(
        "let id x = x
let a = id 5
let b = id true",
    ));
    assert!(ty_of(&prog, "id").starts_with("forall"), "{}", ty_of(&prog, "id"));
    assert_eq!(ty_of(&prog, "a"), "i8");
    assert_eq!(ty_of(&prog, "b"), "bool");
}

#[test]
fn integer_defaulting_at_let_boundaries() {
    // `let g x = x + 1` : i8 -> i8 (the plan's pinned positive).
    let prog = ok(&with_main("let g x = x + 1"));
    assert_eq!(ty_of(&prog, "g"), "i8 -> i8");
    // Literals default too.
    let prog = ok(&with_main("let n = 42"));
    assert_eq!(ty_of(&prog, "n"), "i8");
    // Operators share ONE integer kind (not width-polymorphic).
    let prog = ok(&with_main("let f x y = x + y * 2 - 1"));
    assert_eq!(ty_of(&prog, "f"), "i8 -> i8 -> i8");
    // Lists of defaulted literals.
    let prog = ok(&with_main("let xs = [1; 2; 3]"));
    assert_eq!(ty_of(&prog, "xs"), "list i8");
}

#[test]
fn annotated_parameters_get_other_widths() {
    let prog = ok(&with_main(
        "let f (x : i16) = x + 1
let g (x : u32) = x * 2
let h (x : i8) = x lsl 1",
    ));
    assert_eq!(ty_of(&prog, "f"), "i16 -> i16");
    assert_eq!(ty_of(&prog, "g"), "u32 -> u32");
    assert_eq!(ty_of(&prog, "h"), "i8 -> i8");
}

#[test]
fn annotations_expressions_and_patterns() {
    let prog = ok(&with_main(
        "let a = (5 : u16)
let b (n : u8) = n
let c = ((1, true) : i8 * bool)",
    ));
    assert_eq!(ty_of(&prog, "a"), "u16");
    assert_eq!(ty_of(&prog, "b"), "u8 -> u8");
    assert_eq!(ty_of(&prog, "c"), "i8 * bool");
    // Annotation type variables are ordinary variables (scoped to the
    // definition), checked by unification — no rigid skolems.
    let prog = ok(&with_main("let f (x : 'a) = x"));
    assert!(ty_of(&prog, "f").starts_with("forall"), "{}", ty_of(&prog, "f"));
}

#[test]
fn mixed_width_annotation_unifies() {
    // The annotation fixes the shared integer kind.
    let prog = ok(&with_main("let f (x : i16) = x + 300"));
    assert_eq!(ty_of(&prog, "f"), "i16 -> i16");
}

#[test]
fn local_shadowing_allowed_top_level_duplicate_rejected() {
    let prog = ok(
        "let x = 1
let f = let x = true in x
let y = x
let main = fun () -> ()",
    );
    assert_eq!(ty_of(&prog, "f"), "bool");
    assert_eq!(ty_of(&prog, "y"), "i8");
    // Local shadowing of a prelude value is fine (reservation is top-level).
    ok(&with_main("let f = let i8_to_i16 = 5 in i8_to_i16"));
    // Top-level redefinition is not.
    let m = err("let i8_to_i16 = 5");
    assert!(m.contains("reserved"), "{m}");
}

#[test]
fn let_polymorphism_local_and_global() {
    // A local let is generalized at its own boundary.
    let prog = ok("let pair = let id x = x in (id 1, id true)\nlet main = fun () -> ()");
    assert_eq!(ty_of(&prog, "pair"), "i8 * bool");
    // Two uses of a global scheme instantiate independently.
    let prog = ok(&with_main("let id x = x\nlet p = id 5\nlet q = id true"));
    assert_eq!(ty_of(&prog, "p"), "i8");
    assert_eq!(ty_of(&prog, "q"), "bool");
    // The classic level-based-generalization guard: `g` stays monomorphic
    // inside `f` (outer-scope variables are not quantified at inner lets).
    ok(&with_main("let f g = let h = g in h"));
    // `h` stays monomorphic in `g`: using it at two types is an error —
    // pinned concretely (F5: no vacuous assertions).
    let m = err(&with_main("let f g = let h = g in h 1; (h true)"));
    assert!(m.contains("integer") && m.contains("bool"), "{m}");
}

// ---------------------------------------------------------------------------
// Positive: let rec groups, type groups, parametric types
// ---------------------------------------------------------------------------

#[test]
fn rec_group_mutual_scope_and_types() {
    let prog = ok(&with_main(
        "let rec evn n = if n = 0 then true else od (n - 1)
and od n = if n = 0 then false else evn (n - 1)",
    ));
    assert_eq!(ty_of(&prog, "evn"), "i8 -> bool");
    assert_eq!(ty_of(&prog, "od"), "i8 -> bool");
}

#[test]
fn rec_group_monomorphic_inside_generalized_after() {
    let prog = ok(&with_main(
        "let rec len xs = match xs with
    | [] -> 0
    | _ :: t -> 1 + len t",
    ));
    // Monomorphic inside the group (α fixed), generalized afterwards.
    let t = ty_of(&prog, "len");
    assert!(t.starts_with("forall"), "{t}");
    assert!(t.contains("list"), "{t}");
    // The generalized scheme instantiates at more than one type.
    ok(&with_main(
        "let rec len xs = match xs with
    | [] -> 0
    | _ :: t -> 1 + len t
let a = len [1; 2]
let b = len [true; false]",
    ));
}

#[test]
fn rec_member_annotated_form() {
    let prog = ok(&with_main("let rec f : i8 -> i8 = fun x -> x + 1"));
    assert_eq!(ty_of(&prog, "f"), "i8 -> i8");
}

#[test]
fn rec_group_must_be_functions() {
    let m = err(&with_main("let rec f = 5"));
    assert!(m.contains("not a function"), "{m}");
    let m = err(&with_main("let rec f : i8 = 5"));
    assert!(m.contains("not a function"), "{m}");
}

#[test]
fn polymorphic_recursion_rejected() {
    // The recursive reference would need the strictly-more-general type
    // `list (list δ)` where the group fixed `list δ`.
    let m = err(
        "let rec f xs = match xs with
    | [] -> 0
    | _ :: t -> 1 + f [t]",
    );
    assert!(m.contains("polymorphic recursion"), "{m}");
}

#[test]
fn type_and_groups_are_mutual() {
    ok(&with_main(
        "type a = A of b and b = B of i8 | C
let f x = match x with
    | A bb -> 1
let g y = match y with
    | B n -> n
    | C -> 0",
    ));
    // Mutual recursion through the group's types.
    ok(&with_main(
        "type tree 'a = Leaf | Node of 'a * tree 'a
let rec depth t = match t with
    | Leaf -> 0
    | Node (_, r) -> 1 + depth r",
    ));
}

#[test]
fn parametric_types_instantiate_per_use() {
    let prog = ok(&with_main(
        "type box 'a = Box of 'a
let x = Box 5
let y = Box true",
    ));
    assert_eq!(ty_of(&prog, "x"), "box i8");
    assert_eq!(ty_of(&prog, "y"), "box bool");
}

// ---------------------------------------------------------------------------
// Positive: namespaces, constructors, patterns
// ---------------------------------------------------------------------------

#[test]
fn namespace_resolution() {
    let prog = ok(&with_main(
        "let p = raw.peek8 4096
let q = raw.addr_of (Bytes.create 4)
let m = List.map i8_to_u8 [1; 2; 3]
let o = Option.default 0 None
let r = Result.map i8_to_u8 (Ok 1)
let s = String.compare \"a\" \"b\"
let f = File.open \"p\"
let d = Dir.list \".\"
let k = Sys.kernel_version ()",
    ));
    assert_eq!(ty_of(&prog, "p"), "u8");
    assert_eq!(ty_of(&prog, "m"), "list u8");
    assert_eq!(ty_of(&prog, "o"), "i8");
    assert!(ty_of(&prog, "r").contains("result u8"), "{}", ty_of(&prog, "r"));
    assert_eq!(ty_of(&prog, "s"), "i8");
    assert_eq!(ty_of(&prog, "f"), "result file sys_error");
    assert!(ty_of(&prog, "d").starts_with("result (list (string * u32 * bool))"), "{}", ty_of(&prog, "d"));
    assert_eq!(ty_of(&prog, "k"), "u8 * u8 * u8");
    // Eta-expansion of a namespace member works.
    ok(&with_main("let m = List.map"));
}

#[test]
fn fold_left_signature_is_right_associated() {
    // Regression: ('b -> 'a -> 'b) — NOT (('b -> 'a) -> 'b).
    let prog = ok(&with_main(
        "let t = List.fold_left (fun acc x -> acc + x) 0 [1; 2; 3]
let u = List.fold_right (fun x acc -> acc) [1] 0",
    ));
    assert_eq!(ty_of(&prog, "t"), "i8");
    assert_eq!(ty_of(&prog, "u"), "i8");
}

#[test]
fn constructors_and_prelude_adts() {
    let prog = ok(&with_main(
        "let n = None
let s = Some 1
let ok = Ok 5
let er = Error TooLarge
let c = 1 :: 2 :: []
let l = []",
    ));
    assert!(ty_of(&prog, "n").contains("option"), "{}", ty_of(&prog, "n"));
    assert_eq!(ty_of(&prog, "s"), "option i8");
    assert!(ty_of(&prog, "ok").contains("result i8"), "{}", ty_of(&prog, "ok"));
    let er_t = ty_of(&prog, "er");
    assert!(er_t.contains("result") && er_t.contains("sys_error"), "{er_t}");
    assert_eq!(ty_of(&prog, "c"), "list i8");
    assert!(ty_of(&prog, "l").contains("list"), "{}", ty_of(&prog, "l"));
    // sys_error constructors from the prelude.
    ok(&with_main(
        "let f e = match e with
    | Protocol -> 0
    | Timeout -> 1
    | NotAvailable -> 2
    | Format -> 3
    | TooLarge -> 4
    | Other n -> 5",
    ));
}

#[test]
fn bare_non_nullary_constructor_is_an_error() {
    let m = err(&with_main("let f = Some"));
    assert!(m.contains("bare non-nullary constructor") || m.contains("field"), "{m}");
    let m = err(&with_main("let f = Ok"));
    assert!(m.contains("field") || m.contains("bare"), "{m}");
    // Nullary constructors ARE values.
    ok(&with_main("let f = None"));
}

#[test]
fn literal_patterns_both_dialects() {
    // Negative int patterns, unit pattern, char/string/bool patterns.
    ok(&with_main(
        "let f n = match n with
    | -1 -> 0
    | _ -> 1",
    ));
    ok(&with_main("let f u = match u with | () -> 0"));
    ok(&with_main(
        "let f s = match s with
    | \"abc\" -> 1
    | \"\" -> 2
    | _ -> 3",
    ));
    // Unit parameter pattern is irrefutable.
    let prog = ok(&with_main("let f () = 0"));
    assert_eq!(ty_of(&prog, "f"), "unit -> i8");
    // Bool is enumerable — true/false arms suffice, no wildcard.
    ok(&with_main(
        "let f b = match b with
    | true -> 1
    | false -> 2",
    ));
}

#[test]
fn nested_and_as_annotated_patterns() {
    ok(&with_main(
        "let f o = match o with
    | Some (Some x) -> x
    | Some None -> 0
    | None -> -1",
    ));
    ok(&with_main(
        "let f xs = match xs with
    | [] as whole -> 0
    | h :: t -> 1",
    ));
    ok(&with_main(
        "let f w = match w with
    | (n : i8) -> n
    | _ -> 0",
    ));
    // List-shape coverage: [] + [a] + cons-rest is exhaustive.
    ok(&with_main(
        "let f xs = match xs with
    | [] -> 0
    | [a] -> a
    | _ :: _ -> 1",
    ));
}

#[test]
fn all_thirty_conversions_plus_chars() {
    let ints = ["i8", "i16", "i32", "u8", "u16", "u32"];
    let mut src = String::new();
    let mut expected: Vec<(String, String)> = vec![];
    for s in ints {
        for d in ints {
            if s == d {
                continue;
            }
            let name = format!("{s}_to_{d}");
            src.push_str(&format!("let c_{name} = {name}\n"));
            expected.push((format!("c_{name}"), format!("{s} -> {d}")));
        }
    }
    src.push_str("let c_char_to_u8 = char_to_u8\nlet c_u8_to_char = u8_to_char\n");
    expected.push(("c_char_to_u8".to_string(), "char -> u8".to_string()));
    expected.push(("c_u8_to_char".to_string(), "u8 -> char".to_string()));
    let prog = ok(&with_main(&src));
    assert_eq!(expected.len(), 32);
    for (name, ty) in expected {
        assert_eq!(ty_of(&prog, &name), ty, "conversion {name}");
    }
    // Mixing widths WITHOUT conversion is an error.
    let m = err(&with_main("let f (a : i8) (b : i16) = a + b"));
    assert!(m.contains("does not match") || m.contains("integer"), "{m}");
}

// ---------------------------------------------------------------------------
// Positive: if/sequence/let/blocks, assignment, main, extern
// ---------------------------------------------------------------------------

#[test]
fn if_sequence_block_typing() {
    let prog = ok(&with_main(
        "let f c = if c then 1 elif c then 2 else 3
let g = (); 5
let h =
    let a = 1
    a + 1",
    ));
    assert_eq!(ty_of(&prog, "f"), "bool -> i8");
    assert_eq!(ty_of(&prog, "g"), "i8");
    assert_eq!(ty_of(&prog, "h"), "i8");
    // `;` requires unit on the left.
    let m = err(&with_main("let f = 5; 6"));
    assert!(m.contains("unit"), "{m}");
    // Conditions are strictly bool.
    let m = err(&with_main("let f = if 1 then 2 else 3"));
    assert!(m.contains("bool"), "{m}");
    // Branches share one type (concretely pinned — F5).
    let m = err(&with_main("let f c = if c then (1 : i8) else true"));
    assert!(m.contains("branches must share one type") && m.contains("does not match"), "{m}");
}

#[test]
fn pipe_operator() {
    let prog = ok(&with_main("let double n = n * 2
let f = 5 |> double
let g = [1; 2] |> List.rev"));
    assert_eq!(ty_of(&prog, "f"), "i8");
    assert_eq!(ty_of(&prog, "g"), "list i8");
}

#[test]
fn assignment_typing() {
    let prog = ok(
        "let mutable g : i8 = 0
let f = g <- 5
let h = g <- 6; g
let main = fun () -> ()",
    );
    assert_eq!(ty_of(&prog, "f"), "unit");
    assert_eq!(ty_of(&prog, "h"), "i8");
    assert_eq!(kind_of(&prog, "g"), ml8::types::RefKind::MutableGlobal);
    // RHS must equal the declared type.
    let m = err(
        "let mutable g : i8 = 0
let f = g <- true",
    );
    assert!(m.contains("does not match"), "{m}");
    // The annotation is required.
    let m = err("let mutable g = 0");
    assert!(m.contains("annotation"), "{m}");
    // Local `let mutable` is rejected.
    let m = err(&with_main("let f = let mutable y : i8 = 0 in y"));
    assert!(m.contains("top level"), "{m}");
    // Globals are monomorphic — integer kinds default to i8 (spec), other
    // unresolved variables are errors.
    let prog = ok("let mutable g : 'a = 5\nlet main = fun () -> ()");
    assert_eq!(ty_of(&prog, "g"), "i8");
    let m = err("let mutable g : 'a -> 'a = fun x -> x");
    assert!(m.contains("monomorphic"), "{m}");
}

#[test]
fn assignment_target_rules() {
    // Locals.
    let m = err(&with_main("let f x = x <- 1"));
    assert!(m.contains("local"), "{m}");
    // Immutable bindings (values and functions).
    let m = err(&with_main("let g = 5\nlet f = g <- 6"));
    assert!(m.contains("immutable"), "{m}");
    let m = err(&with_main("let fn x = x\nlet f = fn <- 1"));
    assert!(m.contains("immutable"), "{m}");
    // Externs.
    let m = err(&with_main("extern e : u8 -> u8\nlet f = e <- 1"));
    assert!(m.contains("extern"), "{m}");
    // Compound targets.
    let m = err(&with_main("let mutable g : i8 -> i8 = fun x -> x\nlet f = (g 1) <- 2"));
    assert!(m.contains("bare"), "{m}");
    // Qualified targets.
    let m = err(&with_main("let f = List.map <- 1"));
    assert!(m.contains("bare"), "{m}");
    // Mutable globals ARE assignable (positive, above).
}

#[test]
fn main_rules() {
    // Present and well-typed.
    ok("let main = fun () -> ()");
    ok("let main () = ()");
    // main may be recursive.
    ok("let rec loop n = if n = 0 then () else loop (n - 1)\nlet main = fun () -> loop 3");
    // Missing.
    let m = err("let f = 1");
    assert!(m.contains("missing entry point"), "{m}");
    // Wrong type.
    let m = err("let main = 5");
    assert!(m.contains("main"), "{m}");
    let m = err("let main x = x + 1");
    assert!(m.contains("integer") || m.contains("does not match"), "{m}");
    // Not an immutable user binding.
    let m = err("let mutable main : unit -> unit = fun () -> ()");
    assert!(m.contains("immutable"), "{m}");
    let m = err("extern main : unit -> unit");
    assert!(m.contains("immutable"), "{m}");
}

#[test]
fn extern_rules() {
    // Scalar chains are fine.
    let prog = ok(&with_main(
        "extern jsqrt : i8 -> i8
extern sys_write : u8 -> u16 -> unit
extern noop : unit -> unit
let r = jsqrt 4",
    ));
    assert_eq!(ty_of(&prog, "r"), "i8");
    assert_eq!(kind_of(&prog, "jsqrt"), ml8::types::RefKind::Extern);
    // Non-scalar parameter/result.
    for src in [
        "extern f : string -> u8",
        "extern f : bytes -> u8",
        "extern f : file -> u8",
        "extern f : u8 -> list u8",
        "extern f : (list i8) -> unit",
    ] {
        let m = err(src);
        assert!(m.contains("scalar"), "{src}: {m}");
    }
    // Arrow-as-parameter.
    let m = err("extern f : (u8 -> u8) -> u8");
    assert!(m.contains("arrow") || m.contains("parameter"), "{m}");
    // Type variable (polymorphic extern).
    let m = err("extern f : 'a -> 'a");
    assert!(m.contains("monomorphic"), "{m}");
    // Tuple.
    let m = err("extern f : (u8 * u8) -> u8");
    assert!(m.contains("scalar") || m.contains("tuple"), "{m}");
    // Duplicate name.
    let m = err(&with_main("extern f : u8 -> u8\nlet f = 1"));
    assert!(m.contains("duplicate"), "{m}");
}

// ---------------------------------------------------------------------------
// Negative: name resolution / scoping
// ---------------------------------------------------------------------------

#[test]
fn forward_references_are_errors() {
    // Later top-level value.
    let m = err("let a = b\nlet b = 1");
    assert!(m.contains("unknown name"), "{m}");
    // Later top-level type.
    let m = err("let f (x : later) = x\ntype later = L");
    assert!(m.contains("unknown type"), "{m}");
    // Later type inside an earlier constructor field.
    let m = err("type t = A of later\ntype later = L");
    assert!(m.contains("unknown type"), "{m}");
}

#[test]
fn duplicates_and_reservations() {
    let m = err("let x = 1\nlet x = 2");
    assert!(m.contains("duplicate top-level name"), "{m}");
    let m = err("type t = A\ntype t = B");
    assert!(m.contains("type name"), "{m}");
    let m = err("type t = A\ntype u = A");
    assert!(m.contains("duplicate constructor"), "{m}");
    // Prelude redefinitions.
    let m = err("let i8_to_i16 = 5");
    assert!(m.contains("reserved"), "{m}");
    let m = err("let raw = 5");
    assert!(m.contains("reserved"), "{m}");
    let m = err("type list 'a = L");
    assert!(m.contains("type name"), "{m}");
    let m = err("type i8 = A");
    assert!(m.contains("reserved primitive"), "{m}");
    let m = err("type t = None");
    assert!(m.contains("duplicate constructor"), "{m}");
    let m = err("type t = Some of i8");
    assert!(m.contains("duplicate constructor"), "{m}");
    // A constructor may not take a namespace name.
    let m = err("type t = List");
    assert!(m.contains("namespace"), "{m}");
}

#[test]
fn unknown_names_types_constructors() {
    let m = err(&with_main("let f = nosuchname"));
    assert!(m.contains("unknown name"), "{m}");
    let m = err(&with_main("let f (x : nosuch) = x"));
    assert!(m.contains("unknown type"), "{m}");
    let m = err(&with_main("let f = match () with | Nope -> 1 | () -> 2"));
    assert!(m.contains("unknown constructor"), "{m}");
    // Unknown namespace / member.
    let m = err(&with_main("let f = Foo.bar"));
    assert!(m.contains("unknown namespace"), "{m}");
    let m = err(&with_main("let f = List.nope"));
    assert!(m.contains("unknown member"), "{m}");
    // Namespace as a value.
    let m = err(&with_main("let f = List"));
    assert!(m.contains("namespace"), "{m}");
    let m = err(&with_main("let f = raw"));
    assert!(m.contains("namespace"), "{m}");
    // Type arity.
    let m = err(&with_main("type box 'a = Box of 'a\nlet f (x : box) = x"));
    assert!(m.contains("type argument"), "{m}");
    let m = err(&with_main("type box 'a = Box of 'a\nlet f (x : box i8 i8) = x"));
    assert!(m.contains("type argument"), "{m}");
}

#[test]
fn refutable_parameter_patterns() {
    // Negative literal.
    let m = err("let f -1 = 0");
    assert!(m.contains("refutable"), "{m}");
    // Cons pattern (parenthesised).
    let m = err("let f (h :: t) = 0");
    assert!(m.contains("refutable"), "{m}");
    // Constructor pattern — does not cover every value of the option type.
    let m = err("let f (Some x) = 0");
    assert!(m.contains("refutable"), "{m}");
    // A single bool arm.
    let m = err("let f true = 0");
    assert!(m.contains("refutable"), "{m}");
    // Bare nullary ctor of a multi-ctor ADT.
    let m = err("let f None = 0");
    assert!(m.contains("refutable"), "{m}");
    // fun parameter positions too.
    let m = err(&with_main("let f = fun (Some x) -> x"));
    assert!(m.contains("refutable"), "{m}");
    // A SINGLE-constructor ADT pattern is irrefutable (every value of `t`
    // is `A v`) — accepted.
    ok(&with_main("type t = A of i8\nlet f (A x) = x"));
}

#[test]
fn bare_fielded_ctor_in_parameter_position() {
    // `let f Some x` parses as two parameters — `Some` bare with fields is
    // the M1 handoff arity/field error.
    let m = err("let f Some x = 0");
    assert!(m.contains("field"), "{m}");
    // Parenthesised application in a parameter position typechecks (but is
    // refutable for a multi-constructor ADT — see above); for a
    // single-constructor ADT it is fine:
    ok(&with_main("type t = A of i8\nlet f (A x) = x"));
}

#[test]
fn duplicate_pattern_binder() {
    let m = err(&with_main(
        "let f p = match p with
    | (a, a) -> 1
    | _ -> 2",
    ));
    assert!(m.contains("duplicate binder"), "{m}");
}

// ---------------------------------------------------------------------------
// Exhaustiveness negatives
// ---------------------------------------------------------------------------

#[test]
fn non_exhaustive_matches() {
    // ADT: missing constructor.
    let m = err(&with_main(
        "type color = Red | Green | Blue
let f c = match c with
    | Red -> 1
    | Blue -> 2",
    ));
    assert!(m.contains("non-exhaustive") && m.contains("Green"), "{m}");
    // List: `[]` alone misses the cons case.
    let m = err(&with_main(
        "let f xs = match xs with
    | [] -> 0",
    ));
    assert!(m.contains("non-exhaustive") && m.contains("::"), "{m}");
    // Bool: missing `false`.
    let m = err(&with_main(
        "let f b = match b with
    | true -> 1",
    ));
    assert!(m.contains("non-exhaustive") && m.contains("false"), "{m}");
    // Integer literals without a wildcard.
    let m = err(&with_main(
        "let f n = match n with
    | 0 -> 1
    | 1 -> 2",
    ));
    assert!(m.contains("non-exhaustive") && m.contains("wildcard"), "{m}");
    // Char / string literals likewise.
    let m = err(&with_main(
        "let f c = match c with
    | 'a' -> 1",
    ));
    assert!(m.contains("non-exhaustive"), "{m}");
    let m = err(&with_main(
        "let f s = match s with
    | \"a\" -> 1",
    ));
    assert!(m.contains("non-exhaustive"), "{m}");
    // Nested: `Some None` missing inside `Some`.
    let m = err(&with_main(
        "let f o = match o with
    | Some 1 -> 1
    | None -> 2",
    ));
    assert!(m.contains("non-exhaustive") && m.contains("Some"), "{m}");
    // Unit: `()` is exhaustive for unit (positive), but a literal arm on an
    // int domain is not.
    ok(&with_main("let f u = match u with | () -> 0"));
}

#[test]
fn redundant_patterns_warn_not_fail() {
    let prog = ok(&with_main(
        "let f n = match n with
    | 0 -> 1
    | _ -> 2
    | 1 -> 3",
    ));
    assert_eq!(prog.warnings.len(), 1, "{:?}", prog.warnings);
    assert_eq!(prog.warnings[0].kind, "redundant-pattern");
    // No warning when arms are genuinely disjoint.
    let prog = ok(&with_main(
        "let f n = match n with
    | 0 -> 1
    | 1 -> 2
    | _ -> 3",
    ));
    assert!(prog.warnings.is_empty(), "{:?}", prog.warnings);
    let prog = ok(&with_main(
        "type t = A | B
let f x = match x with
    | A -> 1
    | B -> 2",
    ));
    assert!(prog.warnings.is_empty(), "{:?}", prog.warnings);
}

// ---------------------------------------------------------------------------
// Equality-safe / ordered constraints (brief §3.1) and the M3 handoff
// ---------------------------------------------------------------------------

#[test]
fn equality_and_ordering_positives() {
    // Structural equality over data types incl. string content.
    ok(&with_main(
        "let a = 1 = 2
let b = \"x\" = \"y\"
let c = (1, true) = (2, false)
let d = [1; 2] = [1; 2]
let e = None = Some 1
let f = 1 <> 2",
    ));
    // Ordering over ints, char, string.
    ok(&with_main(
        "let a = 1 < 2
let b = 'x' <= 'y'
let c = \"a\" > \"b\"
let d = 1 >= 2",
    ));
    // Polymorphic comparisons: the constraint rides the scheme (checked at
    // instantiation in M2 where concrete; leftover goes to M3).
    ok(&with_main("let f x = x = x"));
    ok(&with_main("let f x y = x < y"));
    // Concrete instantiations satisfy the constraints.
    ok(&with_main("let g = (fun a -> a = a) 5"));
    ok(&with_main("let h = (fun a b -> a < b) 1 2"));
}

#[test]
fn bytes_equality_and_ordering_boundaries() {
    // `bytes` supports structural (content) equality …
    ok(&with_main("let f b = b = b"));
    // … but not ordering — concretely (polymorphically the Ordered
    // constraint rides the scheme to M3, like EqSafe above).
    let ok_prog = ok(&with_main("let f b = b < b"));
    let found = ok_prog.decls.iter().any(|d| match d {
        TypedDecl::Let { b, .. } => {
            b.name == "f" && b.scheme.constraints.iter().any(|(_, k)| *k == ConstraintKind::Ordered)
        }
        _ => false,
    });
    assert!(found, "f's scheme should carry the deferred Ordered constraint");
    let m = err(&with_main("let f = (fun b -> b < b) (Bytes.create 1)"));
    assert!(m.contains("ordered"), "{m}");
    // Functions are not ordered either (concrete instantiation).
    let m = err(&with_main("let f = (fun g -> g < g) (fun x -> x)"));
    assert!(m.contains("ordered"), "{m}");
    // bool / unit are not ordered.
    let m = err(&with_main("let f b = b < true"));
    assert!(m.contains("ordered"), "{m}");
    let m = err(&with_main("let f u = u < ()"));
    assert!(m.contains("ordered") || m.contains("does not match"), "{m}");
}

#[test]
fn scheme_carries_constraints_for_m3() {
    // The M2→M3 interface: `let f x = x = x` generalizes with an EqSafe
    // constraint on the quantified variable (Scheme::constraints); M3 must
    // re-check it at monomorphization.
    let prog = ok(&with_main("let f x = x = x"));
    let found = prog.decls.iter().any(|d| match d {
        TypedDecl::Let { b, .. } => {
            b.name == "f" && b.scheme.constraints.iter().any(|(_, k)| *k == ConstraintKind::EqSafe)
        }
        _ => false,
    });
    assert!(found, "f's scheme should carry an EqSafe constraint: {:?}", prog.decls);
    let prog = ok(&with_main("let f x y = x < y"));
    let found = prog.decls.iter().any(|d| match d {
        TypedDecl::Let { b, .. } => {
            b.name == "f" && b.scheme.constraints.iter().any(|(_, k)| *k == ConstraintKind::Ordered)
        }
        _ => false,
    });
    assert!(found, "f's scheme should carry an Ordered constraint");
    // Residual list exists (empty here — every constraint resolved concretely
    // or rode a scheme).
    assert!(prog.residual_constraints.is_empty());
}

#[test]
fn equality_violations_are_static_errors() {
    // Function-containing type compared: static error (concrete case).
    let m = err(&with_main("let f = (fun a -> a) = (fun b -> b)"));
    assert!(m.contains("equality-safe"), "{m}");
    // Through a polymorphic comparison instantiated at a function type: the
    // constraint transfers at instantiation and is checked concrete in M2.
    let m = err(&with_main("let cmp a b = a = b\nlet bad = cmp (fun x -> x) (fun y -> y)"));
    assert!(m.contains("equality-safe"), "{m}");
    // The opaque `file` handle is not equality-safe.
    let m = err(&with_main(
        "let f p = match File.open p with
    | Ok fh -> fh = fh
    | Error _ -> false",
    ));
    assert!(m.contains("equality-safe") || m.contains("file"), "{m}");
    // A function inside a data type, concrete at the comparison: error.
    let m = err(&with_main("let f = (fun g -> [g] = [g]) (fun x -> x)"));
    assert!(m.contains("equality-safe"), "{m}");
}

#[test]
fn function_contained_equality_defers_polymorphically() {
    // `let f g = [g] = [g]`: g's type is still polymorphic at M2 — the
    // EqSafe constraint rides f's scheme and is checked at instantiation /
    // monomorphization (M3), per brief §3.1 ("leftover polymorphic cases
    // in M3"). Instantiating at a concrete function type errors in M2 via
    // the transferred constraint.
    let prog = ok(&with_main("let f g = [g] = [g]"));
    let found = prog.decls.iter().any(|d| match d {
        TypedDecl::Let { b, .. } => {
            b.name == "f" && b.scheme.constraints.iter().any(|(_, k)| *k == ConstraintKind::EqSafe)
        }
        _ => false,
    });
    assert!(found, "f's scheme should carry the deferred EqSafe constraint");
    let m = err(&with_main(
        "let f g = [g] = [g]
let bad = f (fun x -> x)",
    ));
    assert!(m.contains("equality-safe"), "{m}");
}

#[test]
fn ordering_violations_are_static_errors() {
    // bools are not ordered.
    let m = err(&with_main("let f = (fun a b -> a < b) true false"));
    assert!(m.contains("ordered"), "{m}");
    // ADTs are not ordered.
    let m = err(&with_main("let f = (fun a -> a < a) (Some 1)"));
    assert!(m.contains("ordered"), "{m}");
    // Tuples, bytes, unit are not ordered.
    let m = err(&with_main("let f = (fun a -> a < a) (1, 2)"));
    assert!(m.contains("ordered"), "{m}");
    let m = err(&with_main("let f = (fun a -> a < a) (Bytes.create 1)"));
    assert!(m.contains("ordered"), "{m}");
    // The opaque file handle is not ordered.
    let m = err(&with_main(
        "let f p = match File.open p with
    | Ok fh -> fh < fh
    | Error _ -> false",
    ));
    assert!(m.contains("ordered"), "{m}");
}

// ---------------------------------------------------------------------------
// Integer literals: range checks
// ---------------------------------------------------------------------------

#[test]
fn integer_range_checks() {
    // Boundaries pass.
    ok(&with_main(
        "let a : i8 = 127
let b : i8 = -128
let c : u8 = 255
let d : i16 = 32767
let e : u16 = 65535
let f : i32 = 2147483647
let g : u32 = 4294967295",
    ));
    // Out of range (expressions).
    for src in [
        "let x : i8 = 300",
        "let x : u8 = 256",
        "let x : i16 = 40000",
        "let x : u32 = 4294967296",
        "let x : u8 = -1",
        "let x : i8 = -129",
        "let x : i32 = 99999999999999999999999",
    ] {
        let m = err(&with_main(src));
        assert!(m.contains("out of range") || m.contains("too large"), "{src}: {m}");
    }
    // Out of range (patterns).
    let m = err(&with_main(
        "let f (n : i8) = match n with
    | 300 -> 1
    | _ -> 2",
    ));
    assert!(m.contains("out of range"), "{m}");
    // Defaulted contexts range-check too.
    let m = err(&with_main("let f = 300"));
    assert!(m.contains("out of range"), "{m}");
    let m = err(&with_main("let f n = match n with | 300 -> 1 | _ -> 2"));
    assert!(m.contains("out of range"), "{m}");
}

#[test]
fn string_content_ceiling() {
    // 65,533 is the representable content ceiling (brief §3.1) — one byte
    // over is a compile error; at the ceiling is fine.
    let at = "a".repeat(65_533);
    ok(&with_main(&format!("let s = \"{at}\"")));
    let over = "a".repeat(65_534);
    let m = err(&with_main(&format!("let s = \"{over}\"")));
    assert!(m.contains("65533") || m.contains("ceiling"), "{m}");
}

// ---------------------------------------------------------------------------
// Shifts / boolean ops / char arithmetic
// ---------------------------------------------------------------------------

#[test]
fn shift_and_bool_ops() {
    let prog = ok(&with_main(
        "let f (x : u8) = (x lsl 1) lor 1
let g (x : i16) = x asr 2
let h a b = not a && b || not b",
    ));
    assert_eq!(ty_of(&prog, "f"), "u8 -> u8");
    assert_eq!(ty_of(&prog, "g"), "i16 -> i16");
    assert_eq!(ty_of(&prog, "h"), "bool -> bool -> bool");
    // Shift count shares the operand type (not width-polymorphic).
    let m = err(&with_main("let f (x : i8) (n : i16) = x lsl n"));
    assert!(m.contains("does not match") || m.contains("integer"), "{m}");
    // char has no arithmetic.
    let m = err(&with_main("let f (c : char) = c + 1"));
    assert!(m.contains("integer"), "{m}");
    // not is bool-only; && / || are bool-only.
    let m = err(&with_main("let f = not 1"));
    assert!(m.contains("bool") || m.contains("does not match"), "{m}");
    let m = err(&with_main("let f = 1 && true"));
    assert!(m.contains("bool") || m.contains("does not match") || m.contains("integer"), "{m}");
}

// ---------------------------------------------------------------------------
// CLI behaviour
// ---------------------------------------------------------------------------

fn ml8_bin() -> &'static str {
    env!("CARGO_BIN_EXE_ml8")
}

#[test]
fn cli_success_dumps_ast_and_types() {
    let path = fixture_dir("pos").join("programs.ml8");
    let out = Command::new(ml8_bin())
        .arg(&path)
        .output()
        .expect("run ml8");
    assert!(out.status.success(), "exit {:?}: {}", out.status, String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("(let main"), "AST dump missing: {stdout}");
    assert!(stdout.contains("--- inferred types ---"));
    assert!(stdout.contains("main : unit -> unit"));
    assert!(stdout.contains("sum_list : (list i8) -> i8"), "{stdout}");
}

#[test]
fn cli_type_error_exits_1_with_position() {
    let path = fixture_dir("neg").join("mixed_widths.ml8");
    let out = Command::new(ml8_bin())
        .arg(&path)
        .output()
        .expect("run ml8");
    assert_eq!(out.status.code(), Some(1));
    let stderr = String::from_utf8_lossy(&out.stderr);
    // `path:line:col:` positioned diagnostic.
    assert!(stderr.contains("mixed_widths.ml8:1:"), "{stderr}");
    assert!(stderr.is_empty() == false);
}

#[test]
fn cli_ast_flag_keeps_m1_parse_only_mode() {
    // M1's positive fixtures deliberately do not typecheck (undeclared
    // names); `--ast` keeps the M1 parse-only golden-regeneration path.
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("fixtures")
        .join("pos")
        .join("expr_forms.ml8");
    let out = Command::new(ml8_bin())
        .args(["--ast"])
        .arg(&path)
        .output()
        .expect("run ml8 --ast");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("(let u (unit))"));
    // Default mode runs the typecheck and fails on those undeclared names.
    let out = Command::new(ml8_bin())
        .arg(&path)
        .output()
        .expect("run ml8");
    assert_eq!(out.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&out.stderr).contains("unknown name"));
}

#[test]
fn cli_warnings_go_to_stderr() {
    let home = std::env::var("HOME").unwrap_or_else(|_| "/root".to_string());
    let dir = std::path::Path::new(&home).join(".local/tmp/ml8-m2-cli-warn");
    let _ = fs::create_dir_all(&dir);
    let path = dir.join("warn.ml8");
    fs::write(
        &path,
        "let f n = match n with
    | 0 -> 1
    | _ -> 2
    | 1 -> 3
let main = fun () -> ()\n",
    )
    .unwrap();
    let out = Command::new(ml8_bin())
        .arg(&path)
        .output()
        .expect("run ml8");
    assert!(out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("warning[redundant-pattern]"), "{stderr}");
    let _ = fs::remove_dir_all(&dir);
}
// ---------------------------------------------------------------------------
// M2 review regressions: F1 depth budget, F2 scaling, F3 rec diagnostic,
// F4 qualified callee, F5/F6 residual pin
// ---------------------------------------------------------------------------

#[test]
fn typechecks_at_the_depth_budget_limit() {
    // F1: programs at the parser's accepted nesting limit (AST depth ≤ 256;
    // `let d = [[…[1]…]]` with k lists nests to k+2) must TYPECHECK in the
    // debug profile — the pre-fix typechecker overflowed its stack around
    // depth ~148. Exact shape that crashed: nested lists.
    for k in [250usize, 252, 253, 254] {
        let src = format!("let d = {}1{}\nlet main = fun () -> ()\n", "[".repeat(k), "]".repeat(k));
        ok(&src);
    }
}

#[test]
fn typechecks_deep_let_in_and_application_chains() {
    // The other accepted deep shapes from the M1 depth-guard fixture.
    let mut body = String::from("1");
    for i in 0..126 {
        body = format!("let a{i} = {body} in a{i}");
    }
    ok(&format!("let d = {body}\nlet main = fun () -> ()\n"));
    let mut body = String::from("1");
    for _ in 0..120 {
        body = format!("(fun x -> x) ({body})");
    }
    ok(&format!("let d = {body}\nlet main = fun () -> ()\n"));
}

#[test]
fn cli_typechecks_depth_limit_program() {
    // Same guarantee through the CLI (large-stack worker thread).
    let src = format!(
        "let d = {}1{}\nlet main = fun () -> ()\n",
        "[".repeat(254),
        "]".repeat(254)
    );
    let home = std::env::var("HOME").unwrap_or_else(|_| "/root".to_string());
    let dir = std::path::Path::new(&home).join(".local/tmp/ml8-m2-depth");
    fs::create_dir_all(&dir).unwrap();
    let path = dir.join("deep254.ml8");
    fs::write(&path, &src).unwrap();
    let out = Command::new(ml8_bin()).arg(&path).output().expect("run ml8");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn scaling_tuple_doubling_chain() {
    // F2: reviewer evidence — K=18 took ~5 s / 500 MB (debug) and the 23-line
    // K=22 case ~95 s / 8 GB before structural sharing. With shared type
    // nodes + the closed-node cache these are linear; generous debug bounds
    // so the test can't be flaky.
    for k in [16usize, 22] {
        let mut src = String::from("let t0 = (1, 2)\n");
        for i in 1..=k {
            src.push_str(&format!("let t{i} = (t{}, t{})\n", i - 1, i - 1));
        }
        src.push_str("let main = fun () -> ()\n");
        let start = Instant::now();
        let prog = ok(&src);
        let elapsed = start.elapsed();
        assert!(elapsed.as_secs_f64() < 10.0, "K={k} tuple doubling took {elapsed:?}");
        // The deepest scheme renders CAPPED (never the expanded 2^K tree).
        let s = prog.scheme_str(&format!("t{k}")).unwrap();
        assert!(
            s.len() < 2 * (ml8::unify::RENDER_CAP as usize) + 8,
            "rendered {} chars for t{k}",
            s.len()
        );
    }
}

#[test]
fn scaling_linear_declaration_chain() {
    // F2: the reviewer's 10k-declaration `let t_k = (t_{k-1}, 1)` chain
    // timed out (>300 s) before the fixes; 2000 declarations here with a
    // generous bound pins the near-linear behaviour (per-declaration env
    // clone is O(scope), type work is O(new nodes)).
    let n = 2000;
    let mut src = String::from("let t0 = (1, 2)\n");
    for i in 1..=n {
        src.push_str(&format!("let t{i} = (t{}, 1)\n", i - 1));
    }
    src.push_str("let main = fun () -> ()\n");
    let start = Instant::now();
    ok(&src);
    let elapsed = start.elapsed();
    assert!(elapsed.as_secs_f64() < 10.0, "{n}-declaration chain took {elapsed:?}");
}

#[test]
fn residual_leftover_constraint_reaches_m3() {
    // F5/F6: a NON-EMPTY residual_constraints list. Witness (the
    // reviewer's): `List.nth [] 0` : option α; the match compares
    // `v = v` (EqSafe on α) and α escapes generalisation (the binding
    // result drops it) — the constraint stays pending at finalisation and
    // is recorded for M3 with its declaring index (Some(0), never a
    // synthetic sentinel) and the comparison span.
    let prog = ok(
        "let g = (fun () ->
    let o = List.nth [] 0 in
    let c = (match o with
        | Some v -> v = v
        | None -> false) in
    0)
let main = fun () -> ()",
    );
    assert!(!prog.residual_constraints.is_empty(), "expected a leftover constraint");
    let r = &prog.residual_constraints[0];
    assert_eq!(r.kind, ConstraintKind::EqSafe);
    assert_eq!(r.decl_idx, Some(0));
}

#[test]
fn rec_member_rhs_unification_gets_group_diagnostic() {
    // F3: `let rec f x = f` fails in the member-vs-RHS unification (an
    // occurs cycle on the group's result variable) — it must get the
    // group/polymorphic-recursion diagnostic, not a bare occurs message.
    let m = err("let rec f x = f\nlet main = fun () -> ()");
    assert!(
        m.contains("monomorphic within the group") || m.contains("polymorphic recursion"),
        "{m}"
    );
}

#[test]
fn qualified_head_applications_carry_namespace_callee() {
    // F4: applications with a qualified head carry Callee::Namespace;
    // constructor heads keep Callee::Ctor.
    let prog = ok(&with_main("let f = List.map i8_to_u8"));
    let found = prog.decls.iter().any(|d| match d {
        TypedDecl::Let { b, .. } if b.name == "f" => match &b.rhs.node {
            TypedExprNode::App { callee: Some(Callee::Namespace { ns, member }), .. } => {
                ns == "List" && member == "map"
            }
            _ => false,
        },
        _ => false,
    });
    assert!(found, "List.map application should carry Callee::Namespace");
    let prog = ok(&with_main("let f = Some 1"));
    let found = prog.decls.iter().any(|d| match d {
        TypedDecl::Let { b, .. } if b.name == "f" => match &b.rhs.node {
            TypedExprNode::App { callee: Some(Callee::Ctor(c)), .. } => c.name == "Some",
            _ => false,
        },
        _ => false,
    });
    assert!(found, "Some 1 should carry Callee::Ctor");
}

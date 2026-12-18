//! M5 acceptance tests (IMPLEMENTATION-PLAN M5 tasks 2–3): the embedded
//! stdlib loads and verifies as one program through the same combined path
//! the CLI uses (`compile_source` → `typecheck_combined`), the DESIGN-BRIEF
//! §5 surface is pinned by usage (every member applied at its documented
//! scheme, results consumed at their documented types), and the encapsulation
//! rules hold: `__ml8_*` primitives are stdlib-only and `_`-prefixed
//! helpers are not exported.
//!
//! Runtime behaviour (hardware) lives in `tools/smoke.py` / the M5 probe
//! battery; this file covers the compiler-side contract only.

use ml8::emit::{compile_source, DEFAULT_HEAP_SIZE};
use ml8::infer::typecheck_combined;

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

fn combined(src: &str) -> Result<ml8::infer::TypedProgram, ml8::unify::TypeError> {
    let decls = ml8::parse_program(src).unwrap_or_else(|e| panic!("parse failed: {e:?}"));
    typecheck_combined(&decls, true)
}

fn ok(src: &str) {
    combined(src)
        .unwrap_or_else(|e| panic!("expected success, got: {}", e.msg));
}

fn err_msg(src: &str) -> String {
    match combined(src) {
        Ok(_) => panic!("expected a type error, program typechecked"),
        Err(e) => e.msg,
    }
}

// ---------------------------------------------------------------------------
// Loading and verification
// ---------------------------------------------------------------------------

#[test]
fn empty_user_program_loads_and_verifies_the_stdlib() {
    // Every compile runs the stdlib load + §5 signature verification; an
    // empty user program proves the machinery itself is sound.
    ok("let main = fun () -> ()");
    let asm = compile_source("let main = fun () -> ()", DEFAULT_HEAP_SIZE)
        .unwrap_or_else(|e| panic!("compile_source failed: {}", e.msg));
    // Namespaces are compiler-internal: no `ml8_ns_*` import surface leaks
    // into the emitted program.
    assert!(!asm.contains("ml8_ns_"), "namespace import leaked into the asm");
}

#[test]
fn stdlib_order_is_the_dependency_contract() {
    let order: Vec<&str> = ml8::stdlib::STDLIB_FILES.iter().map(|f| f.ns).collect();
    assert_eq!(
        order,
        vec![
            "Char", "Option", "Result", "List", "Bytes", "String", "Print", "Debug", "Sys",
            "File", "Dir"
        ]
    );
}

// ---------------------------------------------------------------------------
// §5 signature checklist (pinned by usage)
// ---------------------------------------------------------------------------

const SIGNATURE_CHECKLIST: &str = r#"
let main = fun () -> ()

(* -- List -- *)
let m_map = List.map i8_to_u8 [1; 2; 3]
let m_filter = List.filter (fun x -> x > 0) [1; 2; 3]
let m_foldl = List.fold_left (fun a b -> a + b) 0 [1; 2; 3]
let m_foldr = List.fold_right (fun x a -> x - a) [1; 2; 3] 0
let m_len = List.length [1; 2; 3]
let m_app = List.append [1] [2]
let m_rev = List.rev [1; 2; 3]
let m_nth = List.nth [1; 2; 3] 1
let m_find = List.find (fun x -> x > 1) [1; 2; 3]
let m_exists = List.exists (fun x -> x = 2) [1; 2; 3]
let m_forall = List.for_all (fun x -> x > 0) [1; 2; 3]

(* -- Option -- *)
let o_map = Option.map i8_to_u8 (Some 1)
let o_bind = Option.bind (fun x -> Some x) (Some 1)
let o_some = Option.is_some (Some 1)
let o_none = Option.is_none None
let o_def = Option.default 9 None + 1

(* -- Result -- *)
let r_map = Result.map i8_to_u8 (Ok 1)
let r_maperr = Result.map_error (fun c -> c + 1) (Error (1 : i8))
let r_bind = Result.bind (fun x -> Ok (x * 2)) (Ok (1 : i8))
let r_ok = Result.is_ok (Ok 1)
let r_err = Result.is_error (Error 1)

(* -- String -- *)
let s_len = String.length "ab"
let s_get = String.get "ab" 0
let s_concat = String.concat "a" "b"
let s_cmp = String.compare "a" "b"
let s_eq = String.equal "a" "b"
let s_tob = String.to_bytes "ab"
let s_ofb = String.of_bytes (String.to_bytes "ab")

(* -- Bytes -- *)
let b_create = Bytes.create 4
let b_len = Bytes.length (Bytes.create 1)
let b_get = Bytes.get (Bytes.create 1) 0
let b_set = Bytes.set (Bytes.create 1) 0 1
let b_copy = Bytes.copy (Bytes.create 1)
let b_fill = Bytes.fill (Bytes.create 1) 2

(* -- Char -- *)
let c_tou8 = Char.to_u8 'A'
let c_ofu8 = Char.of_u8 65
let c_digit = Char.is_digit '5'
let c_alpha = Char.is_alpha 'q'
let c_alnum = Char.is_alnum '7'
let c_space = Char.is_space ' '
let c_upper = Char.is_upper 'A'
let c_lower = Char.is_lower 'z'

(* -- Print / Debug -- *)
let pr_char = Print.char 'x'
let pr_str = Print.string "x"
let pr_i8 = Print.i8 1
let pr_i16 = Print.i16 1
let pr_i32 = Print.i32 1
let pr_u8 = Print.u8 1
let pr_u16 = Print.u16 1
let pr_u32 = Print.u32 1
let pr_nl = Print.newline ()
let db_char = Debug.char 'x'
let db_str = Debug.string "x"

(* -- File: results consumed at their documented types -- *)
let f_open_use =
    match File.open "p" with
    | Ok f -> (File.close f; Print.string "open")
    | Error _ -> Print.string "cerr"
let f_read_use (f : file) =
    match File.read f 4 with
    | Ok b -> Print.u16 (Bytes.length b)
    | Error _ -> Print.newline ()
let f_readall_use =
    match File.read_all "p" with
    | Ok b -> Print.u16 (Bytes.length b)
    | Error _ -> Print.newline ()

(* -- Dir: the element tuple is pinned field by field -- *)
let d_use =
    match Dir.list "./" with
    | Ok l ->
        match List.nth l 0 with
        | Some (s, n, isd) ->
            (Print.string s;
             Print.u32 n;
             Print.char (if isd then 'D' else 'F'))
        | None -> Print.newline ()
    | Error _ -> Print.newline ()

(* -- Sys -- *)
let sy_cl = Sys.command_line ()
let sy_cl0 =
    match List.nth sy_cl 0 with
    | Some s -> Print.string s
    | None -> Print.newline ()
let sy_ar = Sys.args ()
let sy_arlen = Print.u16 (List.length sy_ar)
let sy_rc =
    match Sys.read_char () with
    | Some c -> Print.char c
    | None -> Print.newline ()
let sy_kv =
    match Sys.kernel_version () with
    | (ma, mi, mr) -> (Print.u8 ma; Print.char '.'; Print.u8 mi; Print.char '.'; Print.u8 mr)
let sy_pe = Sys.print_error 3
let sy_exit = Sys.exit ()
"#;

#[test]
fn signature_checklist_section5() {
    ok(SIGNATURE_CHECKLIST);
}

// ---------------------------------------------------------------------------
// Negative checks: wrong argument types are rejected
// ---------------------------------------------------------------------------

#[test]
fn wrong_argument_types_are_rejected() {
    // M5 review m-3: each negative pins the EXPECTED rejection class and
    // the type names involved — a non-empty message alone would also pass
    // for an unrelated failure (or a panic-flavoured diagnostic).
    let negatives: &[(&str, &[&str])] = &[
        // (source, expected substrings)
        ("let main = fun () -> ()\nlet x = List.map 5 [1]",
         &["argument type", "not an integer type"]),
        ("let main = fun () -> ()\nlet x = String.length 5",
         &["argument type", "`string`", "not an integer type"]),
        ("let main = fun () -> ()\nlet x = Bytes.create \"s\"",
         &["argument type", "`string`", "does not match `u16`"]),
        ("let main = fun () -> ()\nlet x = Char.to_u8 5",
         &["argument type", "`char`", "not an integer type"]),
        ("let main = fun () -> ()\nlet x = File.open 5",
         &["argument type", "`string`", "not an integer type"]),
        ("let main = fun () -> ()\nlet x = Print.char 5",
         &["argument type", "`char`", "not an integer type"]),
        ("let main = fun () -> ()\nlet x = Option.default 9 (Some 'c')",
         &["argument type", "`char`"]),
        ("let main = fun () -> ()\nlet x = List.nth [1] \"i\"",
         &["argument type", "`string`", "does not match `u16`"]),
        ("let main = fun () -> ()\nlet x = Result.is_ok 5",
         &["argument type", "`result", "not an integer type"]),
        ("let main = fun () -> ()\nlet x = Sys.kernel_version 5",
         &["argument type", "`unit`", "not an integer type"]),
        // Over-application: the callee is not a function at all.
        ("let main = fun () -> ()\nlet x = Dir.list \"a\" \"b\"",
         &["the callee must be a function"]),
    ];
    for (src, wanted) in negatives {
        let m = err_msg(src);
        for w in *wanted {
            assert!(
                m.contains(w),
                "negative case {src:?}: expected {w:?} in the rejection, got: {m}"
            );
        }
    }
}

// ---------------------------------------------------------------------------
// Encapsulation: primitives and internal helpers
// ---------------------------------------------------------------------------

#[test]
fn primitives_are_stdlib_only() {
    // Every `__ml8_*` primitive is invisible to user code (the intrinsics
    // layer is cleared before the user program loads).
    for name in ml8::stdlib::PRIMITIVE_NAMES {
        let src = format!("let main = fun () -> Print.string ({name} \"a\" \"b\")");
        let m = err_msg(&src);
        assert!(
            m.contains("unknown name") && m.contains(name),
            "{name}: expected an unknown-name rejection, got: {m}"
        );
    }
    // A primitive used as a bare value is equally rejected.
    let m = err_msg("let main = fun () -> Print.string __ml8_string_concat");
    assert!(m.contains("unknown name"), "bare primitive: {m}");
}

#[test]
fn internal_helpers_are_not_exported() {
    let cases = [
        ("List._rev_into", "let main = fun () -> Print.u16 (List._rev_into [1] 0)"),
        ("_map_acc", "let main = fun () -> Print.u16 (_map_acc 0)"),
        ("File._map_code", "let main = fun () -> Print.u8 (File._map_code 0)"),
        ("Print._show_u32", "let main = fun () -> Print._show_u32 0"),
        ("Sys._decode", "let main = fun () -> Print.u16 (Sys._decode 0 0 [])"),
    ];
    for (what, src) in cases {
        let m = err_msg(src);
        assert!(
            m.contains("unknown member") || m.contains("unknown name"),
            "{what}: expected a visibility rejection, got: {m}"
        );
    }
}

#[test]
fn helper_naming_convention_holds() {
    // The mangling contract emit relies on: `ns_name` for exports, `ns__name`
    // for `_`-prefixed internal helpers.
    assert_eq!(ml8::stdlib::internal_name("List", "map"), "List_map");
    assert_eq!(ml8::stdlib::internal_name("List", "_map_acc"), "List__map_acc");
    assert!(ml8::stdlib::is_internal_helper("_map_acc"));
    assert!(!ml8::stdlib::is_internal_helper("map"));
    // Every primitive name is flagged as a primitive.
    for p in ml8::stdlib::PRIMITIVE_NAMES {
        assert!(ml8::stdlib::is_primitive(p), "{p} must be a primitive");
    }
}
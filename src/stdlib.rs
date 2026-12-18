//! M5: the stdlib in ml8 (DESIGN-BRIEF §3.7/§5, IMPLEMENTATION-PLAN M5).
//!
//! The stdlib sources are **normal ml8 declarations compiled by the same
//! M2→M3→M4 pipeline** — generic members monomorphize exactly like user
//! code, instances are shared per concrete type, unused instances are not
//! emitted, and the emitter produces ordinary function labels for them
//! (no unresolved `ml8_ns_*` IMPORTs for the compiled namespaces). This
//! module owns the compiler-side integration data:
//!
//! - [`STDLIB_FILES`] — the embedded sources in **load (dependency) order**:
//!   Char/Option/Result/List (no deps) → Bytes (primitives) → String
//!   (Bytes + primitives) → Print/Debug (raw only) → Sys (String/Bytes/
//!   List + primitives) → File (String/Bytes + primitives) → Dir
//!   (String/Bytes/List + primitives). No cross-file cycles: a file may
//!   only reference members of files loaded before it (plus `raw` and the
//!   prelude).
//! - **Namespace membership is compiler-internal**: while a stdlib file is
//!   being typechecked its top-level bindings register as members of the
//!   file's namespace (qualified access only — `List.map`); internal
//!   helpers (a `_` prefix) are file-local and NOT exported. The global
//!   table carries them under [`internal_name`] (`{ns}_{name}`) so the
//!   names cannot collide across files and user code cannot redefine them.
//! - The [`PRIMITIVE_NAMES`] table — the reserved `__ml8_*` internal
//!   primitives: available ONLY while the stdlib loads (the inference
//!   environment's intrinsics layer), rejected in user code, lowered by
//!   mono to builtin targets and emitted by the backend as hand-written
//!   runtime routines (brief §3.4; each documented in `emit/runtime.rs`).
//! - **Signature verification**: [`verify_signatures`] checks the loaded
//!   member set and schemes against the expected §5 tables (the same
//!   tables the standalone builtin path installs) — a mismatch is a
//!   compile-time error.

use std::collections::HashMap;
use std::sync::Arc;

use crate::types::{Prim, Scheme, UType, ValueInfo};

/// One embedded stdlib file: its namespace and source text.
pub struct StdlibFile {
    /// The namespace this file's public members live in (`List`, …).
    pub ns: &'static str,
    /// The full ml8 source (top-level declarations only).
    pub source: &'static str,
}

/// The stdlib files in load (dependency) order (module docs above).
pub const STDLIB_FILES: &[StdlibFile] = &[
    StdlibFile { ns: "Char", source: include_str!("../stdlib/Char.ml8") },
    StdlibFile { ns: "Option", source: include_str!("../stdlib/Option.ml8") },
    StdlibFile { ns: "Result", source: include_str!("../stdlib/Result.ml8") },
    StdlibFile { ns: "List", source: include_str!("../stdlib/List.ml8") },
    StdlibFile { ns: "Bytes", source: include_str!("../stdlib/Bytes.ml8") },
    StdlibFile { ns: "String", source: include_str!("../stdlib/String.ml8") },
    StdlibFile { ns: "Print", source: include_str!("../stdlib/Print.ml8") },
    StdlibFile { ns: "Debug", source: include_str!("../stdlib/Debug.ml8") },
    StdlibFile { ns: "Sys", source: include_str!("../stdlib/Sys.ml8") },
    StdlibFile { ns: "File", source: include_str!("../stdlib/File.ml8") },
    StdlibFile { ns: "Dir", source: include_str!("../stdlib/Dir.ml8") },
];

/// The internal global name of a stdlib top-level binding: `{ns}_{name}`.
/// Injective across files (the namespace prefix) and unreferenceable from
/// user code except through the qualified member name; the underscores
/// escape injectively in the mangler (`_` → `__`).
pub fn internal_name(ns: &str, name: &str) -> String {
    format!("{ns}_{name}")
}

/// Is this stdlib top-level name an internal helper (not exported)?
pub fn is_internal_helper(name: &str) -> bool {
    name.starts_with('_')
}

// ---------------------------------------------------------------------------
// The `__ml8_*` internal primitives (brief §3.4 — M5 additions)
// ---------------------------------------------------------------------------

/// The reserved primitive names (resolution order = emission-relevant
/// order is irrelevant; the table is exhaustive).
pub const PRIMITIVE_NAMES: [&str; 10] = [
    "__ml8_bytes_create",
    "__ml8_bytes_length",
    "__ml8_string_length",
    "__ml8_string_get_byte",
    "__ml8_string_from_bytes",
    "__ml8_string_concat",
    "__ml8_file_alloc",
    "__ml8_file_ptr",
    "__ml8_cmdline_buffer",
    "__ml8_sys_exit",
];

/// The monomorphic signature of a primitive, or `None` for any other name.
/// All signatures are closed over primitives only (no type variables), so
/// they build without a Typer.
pub fn primitive_sig(name: &str) -> Option<UType> {
    let p = |x| UType::Prim(x);
    let u8_ = p(Prim::U8);
    let u16_ = p(Prim::U16);
    Some(match name {
        // Allocate a zero-filled `bytes` block: payload = 2 + n. n above
        // the overflow-safe allocation ceiling takes the OOM trap before
        // the 16-bit length field could wrap (§3.1/§3.3 ceilings).
        "__ml8_bytes_create" => UType::fun(u16_, p(Prim::Bytes)),
        // The `bytes` content length (the u16 length field at payload+0).
        "__ml8_bytes_length" => UType::fun(p(Prim::Bytes), u16_),
        // The `string` content length (same block shape).
        "__ml8_string_length" => UType::fun(p(Prim::String), u16_),
        // The byte at string index i — UNCHECKED (stdlib bounds-checks).
        "__ml8_string_get_byte" => UType::fun(p(Prim::String), UType::fun(u16_, u8_)),
        // Copy a `bytes` block into a fresh immutable `string` block.
        "__ml8_string_from_bytes" => UType::fun(p(Prim::Bytes), p(Prim::String)),
        // Concatenate two strings into a fresh block; a total above the
        // 65,533 representable ceiling (or a 32-bit wrap) takes the OOM
        // trap — the guard needs a trap exit, which only runtime code has.
        "__ml8_string_concat" => UType::fun(
            p(Prim::String),
            UType::fun(p(Prim::String), p(Prim::String)),
        ),
        // Allocate/zero a `file` handle block: header + the 28-byte
        // kernel file struct (payload = 28; shared-memory ≥ $4000 by
        // BSS_S placement).
        "__ml8_file_alloc" => UType::fun(p(Prim::Unit), p(Prim::File)),
        // The handle's payload/struct address — the pointer syscalls take.
        "__ml8_file_ptr" => UType::fun(p(Prim::File), u16_),
        // The address of the 256-byte BSS_S command-line buffer that
        // KGetCommandLine fills (§3.4).
        "__ml8_cmdline_buffer" => UType::fun(p(Prim::Unit), u16_),
        // Restore the entry SPs then SYS KExit — non-returning.
        "__ml8_sys_exit" => UType::fun(p(Prim::Unit), p(Prim::Unit)),
        _ => return None,
    })
}

/// Is `name` one of the reserved internal primitives?
pub fn is_primitive(name: &str) -> bool {
    primitive_sig(name).is_some()
}

// ---------------------------------------------------------------------------
// Signature verification (loaded members vs the expected §5 tables)
// ---------------------------------------------------------------------------

/// Two schemes are equivalent when their bodies are isomorphic under a
/// bijection of the quantified variables and every quantified variable
/// occurs in its body (a dangling quantifier cannot be matched). ADT
/// identity is the defining `Arc` or, failing that, the name (both tables
/// are built from one prelude, so the pointers agree in practice).
pub fn schemes_equivalent(exp: &Scheme, act: &Scheme) -> bool {
    let mut map: HashMap<u32, u32> = HashMap::new();
    let mut rmap: HashMap<u32, u32> = HashMap::new();
    if !ty_equiv(&exp.ty, &act.ty, &mut map, &mut rmap) {
        return false;
    }
    // Every quantified variable must participate in the bijection.
    let mut seen_e: HashMap<u32, ()> = HashMap::new();
    for v in &exp.quantified {
        if !map.contains_key(v) || seen_e.insert(*v, ()).is_some() {
            return false;
        }
    }
    let mut seen_a: HashMap<u32, ()> = HashMap::new();
    for v in &act.quantified {
        if !rmap.contains_key(v) || seen_a.insert(*v, ()).is_some() {
            return false;
        }
    }
    map.len() == act.quantified.len() && exp.quantified.len() == act.quantified.len()
}

fn ty_equiv(
    a: &UType,
    b: &UType,
    map: &mut HashMap<u32, u32>,
    rmap: &mut HashMap<u32, u32>,
) -> bool {
    match (a, b) {
        (UType::Var(x), UType::Var(y)) => match map.get(x) {
            Some(&expect_y) => expect_y == *y,
            None => {
                if rmap.contains_key(y) {
                    return false;
                }
                map.insert(*x, *y);
                rmap.insert(*y, *x);
                true
            }
        },
        (UType::Prim(p), UType::Prim(q)) => p == q,
        (UType::Adt(d1, a1), UType::Adt(d2, a2)) => {
            (Arc::ptr_eq(d1, d2) || d1.name == d2.name)
                && a1.len() == a2.len()
                && a1.iter().zip(a2.iter()).all(|(x, y)| ty_equiv(x, y, map, rmap))
        }
        (UType::Tuple(x), UType::Tuple(y)) => {
            x.len() == y.len() && x.iter().zip(y.iter()).all(|(u, v)| ty_equiv(u, v, map, rmap))
        }
        (UType::Fun(f1), UType::Fun(f2)) => {
            ty_equiv(&f1.arg, &f2.arg, map, rmap) && ty_equiv(&f1.res, &f2.res, map, rmap)
        }
        _ => false,
    }
}

/// Verify the loaded stdlib namespace tables against the expected §5
/// signature tables: every expected namespace is present with EXACTLY the
/// expected member set, and every member's inferred scheme is equivalent
/// to its expected scheme. Returns the list of mismatch descriptions
/// (empty = verified). `render` turns a scheme body into a diagnostic
/// string (the caller owns the Typer that allocated the variables).
pub fn verify_signatures(
    loaded: &HashMap<String, HashMap<String, ValueInfo>>,
    expected: &HashMap<String, HashMap<String, ValueInfo>>,
    render: &dyn Fn(&UType) -> String,
) -> Vec<String> {
    let mut problems = vec![];
    // Deterministic order: sorted namespace names.
    let mut nss: Vec<&String> = expected.keys().collect();
    nss.sort();
    for ns in nss {
        let exp_members = match expected.get(ns) {
            Some(m) => m,
            None => continue,
        };
        let act_members = match loaded.get(ns) {
            Some(m) => m,
            None => {
                problems.push(format!("namespace `{ns}` was not provided by the stdlib sources"));
                continue;
            }
        };
        // Member-set equality (both directions).
        let mut exp_names: Vec<&String> = exp_members.keys().collect();
        exp_names.sort();
        let mut act_names: Vec<&String> = act_members.keys().collect();
        act_names.sort();
        for name in &exp_names {
            if !act_names.contains(name) {
                problems.push(format!("`{ns}.{name}`: expected member missing from the stdlib"));
            }
        }
        for name in &act_names {
            if !exp_names.contains(name) {
                problems.push(format!("`{ns}.{name}`: unexpected member — the §5 surface is exact"));
            }
        }
        // Scheme equivalence per common member (exp_names is sorted).
        for name in &exp_names {
            if !act_names.contains(name) {
                continue; // already reported as missing above
            }
            let e = &exp_members[*name];
            let a = &act_members[*name];
            if !schemes_equivalent(&e.scheme, &a.scheme) {
                problems.push(format!(
                    "`{ns}.{name}`: signature mismatch — stdlib provides {}, brief §5 expects {}",
                    render(&a.scheme.ty),
                    render(&e.scheme.ty)
                ));
            }
        }
    }
    problems
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn primitive_table_is_closed_and_typed() {
        assert_eq!(PRIMITIVE_NAMES.len(), 10);
        for name in PRIMITIVE_NAMES {
            assert!(primitive_sig(name).is_some(), "{name} must have a signature");
            assert!(is_primitive(name));
        }
        assert!(!is_primitive("i8_to_i16"));
        assert!(!is_primitive("__ml8_nope"));
        assert!(!is_primitive("map"));
    }

    #[test]
    fn internal_names_are_prefixed_and_helpers_flagged() {
        assert_eq!(internal_name("List", "map"), "List_map");
        assert_eq!(internal_name("List", "_map_acc"), "List__map_acc");
        assert!(is_internal_helper("_map_acc"));
        assert!(!is_internal_helper("map"));
    }

    #[test]
    fn stdlib_order_has_no_forward_deps() {
        // The load order is the dependency contract; pin it exactly.
        let order: Vec<&str> = STDLIB_FILES.iter().map(|f| f.ns).collect();
        assert_eq!(
            order,
            vec![
                "Char", "Option", "Result", "List", "Bytes", "String", "Print", "Debug", "Sys",
                "File", "Dir"
            ]
        );
        for f in STDLIB_FILES {
            assert!(!f.source.is_empty(), "{} must not be empty", f.ns);
        }
    }
}

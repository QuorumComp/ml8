use std::collections::HashMap;
use std::sync::Arc;

use crate::core::{
    CoreScalar, CoreType, CoreTypeEntry, IntTy, MANGLE_CAP, TypeId, esc, primitive_id,
    primitive_types, type_node_ptr,
};
use crate::types::Prim;

// ---------------------------------------------------------------------------
// Mangling helpers (pure)
// ---------------------------------------------------------------------------

/// Constructor-name fragment for static labels: the surface operators `[]`
/// and `::` mangle to `nil`/`cons`; everything else is escaped.
pub(super) fn ctor_mangle(name: &str) -> String {
    match name {
        "[]" => "nil".to_string(),
        "::" => "cons".to_string(),
        other => esc(other),
    }
}

/// Parse a flat prelude conversion name (§3.1: the 30 ordered integer pairs
/// plus `char_to_u8`/`u8_to_char`) into its concrete endpoints.
pub(super) fn parse_conversion(name: &str) -> Option<(CoreScalar, CoreScalar)> {
    let int = |s: &str| -> Option<IntTy> {
        Some(match s {
            "i8" => IntTy::I8,
            "i16" => IntTy::I16,
            "i32" => IntTy::I32,
            "u8" => IntTy::U8,
            "u16" => IntTy::U16,
            "u32" => IntTy::U32,
            _ => return None,
        })
    };
    if name == "char_to_u8" {
        return Some((CoreScalar::Char, CoreScalar::Int(IntTy::U8)));
    }
    if name == "u8_to_char" {
        return Some((CoreScalar::Int(IntTy::U8), CoreScalar::Char));
    }
    let (s, d) = name.split_once("_to_")?;
    let src = int(s)?;
    let dst = int(d)?;
    Some((CoreScalar::Int(src), CoreScalar::Int(dst)))
}

/// Deterministic FNV-1a (64-bit) — the fingerprint source for bounded mangles.
struct Fnv(u64);

impl Fnv {
    fn new() -> Fnv {
        Fnv(0xcbf2_9ce4_8422_2325)
    }
    fn byte(&mut self, b: u8) {
        self.0 ^= b as u64;
        self.0 = self.0.wrapping_mul(0x100_0000_01b3);
    }
    fn u64le(&mut self, v: u64) {
        for i in 0..8 {
            self.byte(((v >> (i * 8)) & 0xff) as u8);
        }
    }
    fn finish(self) -> u64 {
        self.0
    }
}

// ---------------------------------------------------------------------------
// The type interner
// ---------------------------------------------------------------------------

// Primitive TypeIds (0..=11) are owned by `crate::core::primitive_types`;
// this module only converts frontend primitives into their Core shapes.
pub(super) fn prim_core(p: Prim) -> CoreType {
    match p {
        Prim::I8 => CoreType::Int(IntTy::I8),
        Prim::I16 => CoreType::Int(IntTy::I16),
        Prim::I32 => CoreType::Int(IntTy::I32),
        Prim::U8 => CoreType::Int(IntTy::U8),
        Prim::U16 => CoreType::Int(IntTy::U16),
        Prim::U32 => CoreType::Int(IntTy::U32),
        Prim::Char => CoreType::Char,
        Prim::Bool => CoreType::Bool,
        Prim::Unit => CoreType::Unit,
        Prim::String => CoreType::String,
        Prim::Bytes => CoreType::Bytes,
        Prim::File => CoreType::File,
    }
}

/// Structural interner: pointer identity = structural identity. Children are
/// interned bottom-up, so a node's key is `(kind, adt def ptr, child type
/// ids)` — two structurally equal nodes always collide on the key and share
/// one canonical entry (the M2 closed-node-cache discipline, one level down:
/// deep chain DAGs are interned in O(distinct nodes), never O(expanded)).
pub(super) struct Interner {
    pub(super) entries: Vec<CoreTypeEntry>,
    by_key: HashMap<(u8, usize, Vec<TypeId>), TypeId>,
    ptr_id: HashMap<usize, TypeId>,
}

impl Interner {
    pub(super) fn new() -> Interner {
        let mut entries = Vec::with_capacity(12);
        for (id, ty) in primitive_types().into_iter().enumerate() {
            // The seed byte is the fixed primitive id itself: deterministic
            // across runs and identical to the previous per-primitive match.
            let mut h = Fnv::new();
            h.byte(id as u8);
            let fp = h.finish();
            let mangle = ty.simple_name();
            entries.push(CoreTypeEntry {
                id: entries.len() as TypeId,
                ty,
                mangle,
                fingerprint: fp,
            });
        }
        debug_assert_eq!(entries.len(), primitive_types().len());
        Interner { entries, by_key: HashMap::new(), ptr_id: HashMap::new() }
    }

    /// Intern one concrete type. Children MUST already be interned (the
    /// conversion walks bottom-up). Returns the canonical type (children
    /// Arc-shared — never a deep clone).
    pub(super) fn intern(&mut self, ty: CoreType) -> CoreType {
        if primitive_id(&ty).is_some() {
            return ty;
        }
        let (kind, adt_ptr, child_ids, head, child_fps) = match &ty {
            CoreType::Adt(def, args) => {
                let ids: Vec<TypeId> = args.iter().map(|a| self.id_of(a)).collect();
                let fps: Vec<u64> = ids.iter().map(|&i| self.entries[i as usize].fingerprint).collect();
                let head = if def.builtin {
                    def.name.clone()
                } else {
                    format!("u_{}", esc(&def.name))
                };
                (0u8, Arc::as_ptr(def) as *const u8 as usize, ids, head, fps)
            }
            CoreType::Tuple(items) => {
                let ids: Vec<TypeId> = items.iter().map(|a| self.id_of(a)).collect();
                let fps: Vec<u64> = ids.iter().map(|&i| self.entries[i as usize].fingerprint).collect();
                (1u8, 0usize, ids, "tuple".to_string(), fps)
            }
            CoreType::Fun(f) => {
                let a = self.id_of(&f.arg);
                let r = self.id_of(&f.res);
                (2u8, 0usize, vec![a, r], "fun".to_string(),
                 vec![self.entries[a as usize].fingerprint, self.entries[r as usize].fingerprint])
            }
            _ => unreachable!("primitives returned above"),
        };
        let key = (kind, adt_ptr, child_ids.clone());
        if let Some(&id) = self.by_key.get(&key) {
            return self.entries[id as usize].ty.clone();
        }
        // Fingerprint (DAG-memoised: children's fingerprints are O(1)
        // lookups). Seeded DETERMINISTICALLY — never by pointer addresses
        // (which vary across runs): an ADT contributes its head fragment,
        // derived from its globally-unique name.
        let mut h = Fnv::new();
        h.byte(kind);
        for b in head.as_bytes() {
            h.byte(*b);
        }
        h.byte(0xff);
        for &fp in &child_fps {
            h.u64le(fp);
        }
        let fp = h.finish();
        // Mangle: full structural fragment when it fits the cap, else a
        // bounded prefix + fingerprint digest (child fragments are already
        // bounded, so building the candidate is O(children × cap) — never
        // exponential, even on chain DAGs).
        let candidate = if child_ids.is_empty() {
            head.clone()
        } else {
            let mut s = head.clone();
            for &cid in &child_ids {
                s.push('_');
                s.push_str(&self.entries[cid as usize].mangle);
            }
            s
        };
        let mangle = if candidate.len() <= MANGLE_CAP {
            candidate
        } else {
            let cut = candidate.char_indices().nth(48).map(|(i, _)| i).unwrap_or(candidate.len());
            format!("{}_d{:016x}", &candidate[..cut], fp)
        };
        let id = self.entries.len() as TypeId;
        if let Some(ptr) = type_node_ptr(&ty) {
            self.ptr_id.insert(ptr, id);
        }
        self.entries.push(CoreTypeEntry { id, ty: ty.clone(), mangle, fingerprint: fp });
        self.by_key.insert(key, id);
        ty
    }

    /// The interned id of a type (must have passed through [`Interner::intern`]).
    pub(super) fn id_of(&self, ty: &CoreType) -> TypeId {
        if let Some(id) = primitive_id(ty) {
            return id;
        }
        let ptr = type_node_ptr(ty).expect("structural type has a node pointer");
        *self.ptr_id.get(&ptr).expect("type not interned")
    }

    /// The mangled fragment of a type.
    pub(super) fn mangle_of(&self, ty: &CoreType) -> String {
        self.entries[self.id_of(ty) as usize].mangle.clone()
    }
}

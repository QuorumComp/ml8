//! Value-layout helpers for the emitter (DESIGN-BRIEF §3.3).
//!
//! Every heap block: `{rc : u16, size : u16}` header, payload at +4 (the
//! layouts themselves are pinned by [`crate::core`]'s descriptors — ADT tags,
//! packed fields, tuples, string/bytes length prefixes, closure records with
//! `code : u16` + captures, file handles, unit = zero). This module answers
//! the emitter's recurring layout questions:
//!
//! - [`ValueClass`] — how a value travels in registers (the §3.6 destination
//!   contract: 16-bit in FT/BC, 8-bit in the low byte T/C, 32-bit as the
//!   `FT:FT'` ladder),
//! - [`cells`] — how many DE frame slots a value occupies (32-bit = two;
//!   MSW at the lower slot index, mirroring `FT:FT'`),
//! - storage sizes for globals and inline fields,
//! - [`family_of`] — which RC release/destructor family handles a block.

use std::sync::Arc;

use crate::core::{CoreProgram, CoreType, IntTy, TypeIndex};

/// How a value of this type travels in registers (brief §3.6).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ValueClass {
    /// Zero-size (unit): no bits, no register, no slot traffic.
    Unit,
    /// One byte in the low byte of the destination pair (T with FT, C with BC).
    Byte,
    /// One 16-bit word (integers, pointers, block addresses).
    Word,
    /// Two words: the `FT:FT'` ladder — MSW in FT, LSW in the next FT-stack
    /// cell; parked as two DE slots (MSW at the lower index).
    Double,
}

/// The value class of a concrete type (ADT-aware: an all-nullary instance is
/// a one-byte immediate).
pub fn value_class(ty: &CoreType, prog: &CoreProgram, idx: &TypeIndex<'_>) -> ValueClass {
    match ty {
        CoreType::Unit => ValueClass::Unit,
        CoreType::Int(IntTy::I8 | IntTy::U8) => ValueClass::Byte,
        CoreType::Int(IntTy::I16 | IntTy::U16) => ValueClass::Word,
        CoreType::Int(IntTy::I32 | IntTy::U32) => ValueClass::Double,
        CoreType::Char | CoreType::Bool => ValueClass::Byte,
        CoreType::String | CoreType::Bytes | CoreType::File | CoreType::Fun(_) | CoreType::Tuple(_) => {
            ValueClass::Word
        }
        CoreType::Adt(_, _) => {
            if let Some(inst) = idx.adt_inst(ty) {
                if prog.adts[inst as usize].immediate {
                    ValueClass::Byte
                } else {
                    ValueClass::Word
                }
            } else {
                ValueClass::Word
            }
        }
    }
}

/// DE frame slots a value of this type occupies (32-bit = two: MSW slot, then
/// LSW slot).
pub fn cells(ty: &CoreType, prog: &CoreProgram, idx: &TypeIndex<'_>) -> u16 {
    match value_class(ty, prog, idx) {
        ValueClass::Double => 2,
        _ => 1,
    }
}

/// Storage size in bytes of a global cell or an inline field (the natural
/// layout: scalars inline little-endian, pointers one 2-byte cell, unit zero,
/// immediate ADT one byte, tuple = packed fields).
pub fn storage_size(ty: &CoreType, prog: &CoreProgram, idx: &TypeIndex<'_>) -> u16 {
    match ty {
        CoreType::Unit => 0,
        CoreType::Int(IntTy::I8 | IntTy::U8) => 1,
        CoreType::Int(IntTy::I16 | IntTy::U16) => 2,
        CoreType::Int(IntTy::I32 | IntTy::U32) => 4,
        CoreType::Char | CoreType::Bool => 1,
        CoreType::String | CoreType::Bytes | CoreType::File | CoreType::Fun(_) => 2,
        CoreType::Tuple(items) => {
            let mut total: u32 = 0;
            for it in items.iter() {
                total += storage_size(it, prog, idx) as u32;
            }
            debug_assert!(total <= u16::MAX as u32, "tuple ceiling checked upstream (F9)");
            total as u16
        }
        CoreType::Adt(_, _) => match value_class(ty, prog, idx) {
            ValueClass::Byte => 1,
            _ => 2,
        },
    }
}

/// The RC family of a type: which release/destructor routine pair handles a
/// block of this type. `None` = no RC (scalars, unit, immediate ADTs).
///
/// `CoreType` implements no equality/hash (cycle-safe shapes), but the mono
/// interner guarantees pointer identity = structural identity for shaped
/// nodes (core.rs, "A fully concrete Core type") — so tuple families compare
/// and hash by their interned `Arc` pointer, mirroring `type_node_ptr` there.
#[derive(Clone, Debug)]
pub enum Family {
    /// An ADT instance (destructor plan from `RcTables::adt_dtors`).
    Adt(u32),
    /// `string` / `bytes` (leaf: header + length + bytes).
    Seq,
    /// `file` (leaf: the kernel struct handle).
    File,
    /// Function values: closure records — ONE universal family whose drain
    /// dispatches on the record's `code` field (the static type does not
    /// identify the record shape).
    Cl,
    /// A tuple: derived from the packed field layouts (M3 ships no tuple dtor
    /// plans; the field shapes are pure statics).
    Tuple(Arc<[CoreType]>),
}

impl PartialEq for Family {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Family::Adt(a), Family::Adt(b)) => a == b,
            (Family::Seq, Family::Seq) => true,
            (Family::File, Family::File) => true,
            (Family::Cl, Family::Cl) => true,
            (Family::Tuple(x), Family::Tuple(y)) => Arc::ptr_eq(x, y),
            _ => false,
        }
    }
}

impl Eq for Family {}

impl std::hash::Hash for Family {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        std::mem::discriminant(self).hash(state);
        match self {
            Family::Adt(i) => i.hash(state),
            Family::Tuple(items) => (Arc::as_ptr(items) as *const u8 as usize).hash(state),
            _ => {}
        }
    }
}

/// Resolve the RC family shape of a concrete type (immediates not yet
/// resolved — [`rc_family`] is the entry point callers use).
pub fn family_of(ty: &CoreType, idx: &TypeIndex<'_>) -> Option<Family> {
    match ty {
        CoreType::String | CoreType::Bytes => Some(Family::Seq),
        CoreType::File => Some(Family::File),
        CoreType::Fun(_) => Some(Family::Cl),
        CoreType::Tuple(items) => Some(Family::Tuple(items.clone())),
        CoreType::Adt(_, _) => idx.adt_inst(ty).map(Family::Adt),
        _ => None,
    }
}

/// Is an ADT type an immediate (all-nullary) instance?
pub fn adt_immediate(ty: &CoreType, prog: &CoreProgram, idx: &TypeIndex<'_>) -> bool {
    match idx.adt_inst(ty) {
        Some(inst) => prog.adts[inst as usize].immediate,
        None => false,
    }
}

/// Family of a type with immediates resolved: `None` for types that carry no
/// block (scalars, unit, immediate ADTs).
pub fn rc_family(ty: &CoreType, prog: &CoreProgram, idx: &TypeIndex<'_>) -> Option<Family> {
    if let CoreType::Adt(_, _) = ty {
        if adt_immediate(ty, prog, idx) {
            return None;
        }
    }
    match ty {
        CoreType::Int(_) | CoreType::Char | CoreType::Bool | CoreType::Unit => None,
        _ => family_of(ty, idx),
    }
}

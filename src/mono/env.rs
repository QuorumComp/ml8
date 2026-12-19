use std::collections::HashMap;

use crate::core::{CoreError, CoreExpr, CoreType, FnId, GlobalId, LocalId, TypeId};
use crate::infer::TypedBinding;
use crate::span::Span;
use crate::types::{RefKind, Scheme};

// ---------------------------------------------------------------------------
// Lowering context
// ---------------------------------------------------------------------------

/// A pending let-temp (operand evaluation made explicit).
pub(super) struct PendingLet {
    pub(super) local: LocalId,
    pub(super) name: String,
    pub(super) value: CoreExpr,
    pub(super) span: Span,
}

/// Fold pending lets around a body: the FIRST pending let is outermost, so
/// evaluation proceeds in collection (source left-to-right) order. Every Let
/// in the chain carries the body's type (a let evaluates to its body's value).
pub(super) fn wrap_lets(lets: Vec<PendingLet>, body: CoreExpr, ty: CoreType) -> CoreExpr {
    let mut acc = body;
    for p in lets.into_iter().rev() {
        acc = CoreExpr::Let {
            local: p.local,
            name: p.name,
            value: Box::new(p.value),
            body: Box::new(acc),
            ty: ty.clone(),
            span: p.span,
        };
    }
    acc
}

/// Where a monomorphized instance landed.
#[derive(Clone, Copy, Debug)]
pub(super) enum InstRef {
    /// A top-level function instance.
    TopFn(FnId),
    /// A top-level value instance (global cell).
    TopValue(GlobalId),
    /// A local function instance (named record).
    LocFn(FnId),
    /// A local value instance (hoisted temp local).
    LocValue(LocalId),
}

/// Per-top-binding facts collected in the declaration walk.
#[derive(Clone)]
pub(super) struct TopInfo<'p> {
    pub(super) id: u32,
    pub(super) name: String,
    pub(super) kind: RefKind,
    pub(super) decl_idx: usize,
    /// Function-form: parameters or a syntactic `fun` RHS (let-rec members
    /// always are — M2 enforces). Function-form bindings emit code when
    /// reached; every other binding is a value.
    pub(super) form_is_function: bool,
    pub(super) scheme: Scheme,
    pub(super) binding: Option<&'p TypedBinding>,
    pub(super) span: Span,
}

/// What a local slot resolves to while lowering a body.
#[derive(Clone)]
pub(super) enum SlotInfo {
    /// A monomorphic binding (or a parameter/binder): one local.
    Mono { local: LocalId, name: String },
    /// A polymorphic local `let`: instances keyed by concrete arg ids.
    /// `binding` is the owning binding (`Rc` — cheap to carry through the
    /// cloned-slot reads): instance creation needs the RHS/parameter shape,
    /// and the re-entrant prescan registration (F2) creates late-concretised
    /// instances for enclosing poly slots while an instance initializer
    /// lowers under an extended sigma.
    Poly {
        scheme: Scheme,
        instances: HashMap<Vec<TypeId>, InstRef>,
        name: String,
        binding: std::rc::Rc<TypedBinding>,
    },
}

pub(super) struct LowerEnv {
    pub(super) slots: HashMap<u32, SlotInfo>,
    undo: Vec<(u32, Option<SlotInfo>)>,
}

impl LowerEnv {
    pub(super) fn new() -> LowerEnv {
        LowerEnv { slots: HashMap::new(), undo: vec![] }
    }
    pub(super) fn mark(&self) -> usize {
        self.undo.len()
    }
    pub(super) fn bind(&mut self, slot: u32, info: SlotInfo) {
        let old = self.slots.insert(slot, info);
        self.undo.push((slot, old));
    }
    pub(super) fn rollback(&mut self, mark: usize) {
        while self.undo.len() > mark {
            let (slot, old) = self.undo.pop().expect("undo log balanced");
            match old {
                Some(o) => {
                    self.slots.insert(slot, o);
                }
                None => {
                    self.slots.remove(&slot);
                }
            }
        }
    }
    pub(super) fn get(&self, slot: u32) -> Result<SlotInfo, CoreError> {
        self.slots.get(&slot).cloned().ok_or_else(|| {
            CoreError::internal(format!("internal: local slot {slot} referenced unbound"))
        })
    }
    /// Every bound polymorphic slot except `skip`, in deterministic slot-id
    /// order (HashMap iteration must never leak into output order).
    pub(super) fn poly_slots(&self, skip: u32) -> Vec<(u32, Scheme, String, std::rc::Rc<TypedBinding>)> {
        let mut out: Vec<(u32, Scheme, String, std::rc::Rc<TypedBinding>)> = self
            .slots
            .iter()
            .filter(|(k, _)| **k != skip)
            .filter_map(|(k, v)| match v {
                SlotInfo::Poly { scheme, name, binding, .. } => {
                    Some((*k, scheme.clone(), name.clone(), binding.clone()))
                }
                _ => None,
            })
            .collect();
        out.sort_by_key(|(k, _, _, _)| *k);
        out
    }
    /// Remove a poly slot's instance map (so `env` can be passed to the
    /// recursive instance creation without a borrow conflict); put it back
    /// with [`LowerEnv::put_poly_instances`].
    pub(super) fn take_poly_instances(&mut self, slot: u32) -> Option<HashMap<Vec<TypeId>, InstRef>> {
        match self.slots.get_mut(&slot) {
            Some(SlotInfo::Poly { instances, .. }) => Some(std::mem::take(instances)),
            _ => None,
        }
    }
    pub(super) fn put_poly_instances(&mut self, slot: u32, map: HashMap<Vec<TypeId>, InstRef>) {
        if let Some(SlotInfo::Poly { instances, .. }) = self.slots.get_mut(&slot) {
            *instances = map;
        }
    }
}

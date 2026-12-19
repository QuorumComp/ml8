use std::collections::HashMap;

use crate::core::{CoreError, CoreExpr, CoreProgram, CoreType, EqPlan, LocalId};
use crate::span::Span;

use super::walk::{count_uses, walk};
use super::needs_rc;

// ---------------------------------------------------------------------------
// The transformation context
// ---------------------------------------------------------------------------

/// A tracked local binder.
pub(super) struct Binder {
    /// Whether this binder OWNS a reference (let-bound values and parameters
    /// do; pattern-extraction outputs borrow the scrutinee block's fields).
    pub(super) owned: bool,
    pub(super) name: String,
    pub(super) ty: CoreType,
}

/// M5.2 — the fresh-argument spine shape at a let binding's value, found BY
/// REFERENCE (nothing is cloned while detecting): the spine's temp lets in
/// source order plus the innermost non-consuming call that reads one of
/// them. See [`RcCtx::detect_fresh_spine`] / [`RcCtx::tx_let_fresh_spine`].
pub(super) struct FreshSpine<'a> {
    /// The spine's temp lets in source order: (local, name, value, span).
    pub(super) temps: Vec<(&'a LocalId, &'a str, &'a CoreExpr, &'a Span)>,
    /// The innermost node — the non-consuming call reading a spine temp.
    pub(super) app: &'a CoreExpr,
}

pub(super) struct RcCtx {
    pub(super) prog: CoreProgram,
    /// Remaining textual read occurrences per local (move-on-last-use).
    pub(super) uses: HashMap<LocalId, u32>,
    /// Binder state, keyed by local (ids are unique — no shadowing).
    pub(super) binders: HashMap<LocalId, Binder>,
    /// Binders dying at the current region tail (carried through structural
    /// descent; consulted at exit points). At any region tail the in-scope
    /// heap binders are exactly those whose scopes end there.
    pub(super) exits: Vec<LocalId>,
    /// Universality flag: false inside `if`/`match` branches and a
    /// short-circuit's RHS (moves require universal evaluation).
    pub(super) uni: bool,
    /// Fresh-temp seed (above every local id in the program).
    pub(super) next_temp: LocalId,
    /// Equality plans, transform visit order (fills [`RcTables::eq_plans`]).
    pub(super) eq_plans: Vec<EqPlan>,
}

impl RcCtx {
    pub(super) fn fresh_temp(&mut self) -> LocalId {
        let t = self.next_temp;
        self.next_temp += 1;
        t
    }

    pub(super) fn push_binder(&mut self, local: LocalId, owned: bool, name: &str, ty: &CoreType) {
        self.binders.insert(local, Binder { owned, name: name.to_string(), ty: ty.clone() });
    }

    pub(super) fn is_owned(&self, local: LocalId) -> bool {
        self.binders.get(&local).map(|b| b.owned).unwrap_or(false)
    }

    pub(super) fn set_owned(&mut self, local: LocalId, owned: bool) {
        if let Some(b) = self.binders.get_mut(&local) {
            b.owned = owned;
        }
    }

    /// Snapshot of the exits binders' owned flags (exclusive-branch
    /// bookkeeping: each branch tail emits its own releases).
    pub(super) fn snapshot(&self) -> Vec<(LocalId, bool)> {
        self.exits.iter().map(|&l| (l, self.is_owned(l))).collect()
    }
    pub(super) fn restore(&mut self, snap: &[(LocalId, bool)]) {
        for (l, o) in snap {
            self.set_owned(*l, *o);
        }
    }

    /// Mark the exits binders consumed (an exit-position branch node fired
    /// every path's releases inside its branches).
    pub(super) fn consume_exits(&mut self) {
        for l in self.exits.clone() {
            self.set_owned(l, false);
        }
    }

    /// Take the releases owed by `locals`: mark them released and build the
    /// unit-typed `Release` chain (left to right), or `None` when nothing is
    /// owed.
    pub(super) fn take_releases(&mut self, locals: &[LocalId]) -> Option<CoreExpr> {
        let owed: Vec<LocalId> = locals.iter().copied().filter(|l| self.is_owned(*l)).collect();
        if owed.is_empty() {
            return None;
        }
        let mut chain: Option<CoreExpr> = None;
        for l in &owed {
            let (name, ty) = match self.binders.get(l) {
                Some(b) => (b.name.clone(), b.ty.clone()),
                None => (format!("_l{l}"), CoreType::Unit),
            };
            self.set_owned(*l, false);
            let rel = CoreExpr::Release {
                value: Box::new(CoreExpr::Var { local: *l, name, ty, span: Span::default() }),
                ty: CoreType::Unit,
                span: Span::default(),
            };
            chain = Some(match chain {
                None => rel,
                Some(prev) => CoreExpr::Sequence {
                    lhs: Box::new(prev),
                    rhs: Box::new(rel),
                    ty: CoreType::Unit,
                    span: Span::default(),
                },
            });
        }
        // The fold's rightmost element is the last release (unit-typed), so
        // the whole chain is unit-typed; used as a Sequence lhs or folded
        // into an exit continuation.
        chain
    }
}

impl RcCtx {
    pub(super) fn run(&mut self) -> Result<(), CoreError> {
        // Function bodies, id order (the closure pass's order).
        let count = self.prog.functions.len();
        for fid in 0..count {
            let (span, body) = {
                let f = &mut self.prog.functions[fid];
                (f.span, std::mem::take(&mut f.body))
            };
            let Some(body) = body else {
                return Err(CoreError::new(span, format!("internal: function {} has no body at the RC pass", fid)));
            };
            self.uses.clear();
            self.binders.clear();
            self.exits.clear();
            self.uni = true;
            // Parameters are owned binders dying at the body tail.
            for p in self.prog.functions[fid].params.clone() {
                if needs_rc(&p.ty) {
                    self.push_binder(p.local, true, &p.name, &p.ty);
                    self.exits.push(p.local);
                }
            }
            count_uses(&body, &mut self.uses);
            let b = self.tx(&body, true, true)?;
            self.prog.functions[fid].body = Some(Box::new(b));
        }
        // Global initialisers, `inits` order (never tail — their result is
        // stored; the closure pass already marked their calls NonTail).
        let inits = self.prog.inits.clone();
        for gid in inits {
            let init = std::mem::take(&mut self.prog.globals[gid as usize].init);
            let Some(init) = init else {
                return Err(CoreError::new(
                    self.prog.globals[gid as usize].span,
                    format!("internal: global {} has no initialiser at the RC pass", gid),
                ));
            };
            self.uses.clear();
            self.binders.clear();
            self.exits.clear();
            self.uni = true;
            count_uses(&init, &mut self.uses);
            let i = self.tx(&init, true, true)?;
            self.prog.globals[gid as usize].init = Some(Box::new(i));
        }
        Ok(())
    }

    /// Post-transform check: no un-lifted lambda / raw function reference
    /// survives into the final IR.
    pub(super) fn validate(&self) -> Result<(), CoreError> {
        let mut err: Option<CoreError> = None;
        let mut check = |e: &CoreExpr| {
            if err.is_some() {
                return;
            }
            match e {
                CoreExpr::Lambda { span, .. }
                | CoreExpr::FuncRef { span, .. }
                | CoreExpr::BuiltinRef { span, .. }
                | CoreExpr::ExternRef { span, .. } => {
                    err = Some(CoreError::new(
                        *span,
                        "internal: a frontend node survived into the final IR (closure conversion must eliminate it)",
                    ));
                }
                _ => {}
            }
        };
        for f in &self.prog.functions {
            if let Some(b) = &f.body {
                walk(b, &mut check);
            }
        }
        for g in &self.prog.globals {
            if let Some(i) = &g.init {
                walk(i, &mut check);
            }
        }
        match err {
            Some(e) => Err(e),
            None => Ok(()),
        }
    }
}

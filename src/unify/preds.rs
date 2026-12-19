use std::collections::HashSet;

use crate::span::Span;
use crate::types::{ConstraintKind, Prim, UType};

use super::{ConstraintState, IntObligation, PendingConstraint, TypeError, Typer, VarState};

impl Typer {
    // -- constraints ---------------------------------------------------------------------

    /// Record a constraint obligation on `var` (called when a structural
    /// equality / ordering comparison touches the operand type).
    pub fn record_constraint(&mut self, var: u32, kind: ConstraintKind, span: Span) {
        self.constraints.push(PendingConstraint { var, kind, span });
    }

    /// Resolve one constraint against the current state:
    /// - free integer-kind variable → defaulted to `i8` → satisfied;
    /// - concrete type → verified now (a violation is an M2 error);
    /// - still-polymorphic (free ordinary variable, or a structure with free
    ///   variables) → [`ConstraintState::Deferred`] (leftover — M3 interface).
    pub fn check_constraint(
        &mut self,
        var: u32,
        kind: ConstraintKind,
        span: Span,
    ) -> Result<ConstraintState, TypeError> {
        self.default_var_if_int(var);
        let r = self.find(var);
        match &self.vars[r as usize].state {
            VarState::Free => Ok(ConstraintState::Deferred),
            VarState::Bound(t) => {
                let t = t.clone();
                // A concrete violation is detected even when the structure
                // still carries free variables elsewhere (the violating
                // marker — a function or `file` for EqSafe, a non-ordered
                // shape for Ordered — is itself concrete).
                let violated = match kind {
                    ConstraintKind::EqSafe => self.contains_fun_or_file(&t),
                    ConstraintKind::Ordered => !self.is_ordered_type(&t),
                };
                if violated {
                    let got = self.render(&t);
                    let extra = match kind {
                        ConstraintKind::EqSafe => "",
                        ConstraintKind::Ordered => " — only integers, `char` and `string` are ordered",
                    };
                    Err(TypeError::new(
                        span,
                        format!(
                            "this comparison requires an {} type, but `{got}` is not{extra}",
                            kind.name()
                        ),
                    ))
                } else if self.has_free_var(&t) {
                    Ok(ConstraintState::Deferred)
                } else {
                    Ok(ConstraintState::Satisfied)
                }
            }
            // `find` never returns a Linked representative.
            VarState::Linked(_) => unreachable!("find returns a representative"),
        }
    }

    /// Concrete equality-safety check: a function value or `file` anywhere
    /// inside the compared type is a static error — even when other parts
    /// of the type are still free variables (share-aware walk).
    pub fn check_eq_safe_concrete(&self, ty: &UType, span: Span) -> Result<(), TypeError> {
        if self.contains_fun_or_file(ty) {
            let got = self.render(ty);
            return Err(TypeError::new(
                span,
                format!(
                    "this comparison requires an equality-safe type, but `{got}` contains a function value or the opaque `file` handle"
                ),
            ));
        }
        Ok(())
    }

    /// Concrete ordered-domain check: only integers, `char` and `string` are
    /// ordered. The caller must have established the type carries no free
    /// variables (a free variable makes the verdict undecidable here — that
    /// case goes through [`Typer::check_constraint`] as leftover).
    pub fn check_ordered_concrete(&self, ty: &UType, span: Span) -> Result<(), TypeError> {
        if !self.is_ordered_type(ty) {
            let got = self.render(ty);
            return Err(TypeError::new(
                span,
                format!(
                    "this comparison requires an ordered type (integer, `char` or `string`), but `{got}` is not"
                ),
            ));
        }
        Ok(())
    }

    /// Does any free variable occur in `ty`? (share-aware; `ty` need not be
    /// pre-resolved — bindings are followed.)
    pub fn has_free_var(&self, ty: &UType) -> bool {
        let mut seen = HashSet::new();
        self.has_free_var_walk(ty, &mut seen)
    }

    fn has_free_var_walk(&self, ty: &UType, seen: &mut HashSet<usize>) -> bool {
        if let Some(ptr) = UType::node_ptr(ty) {
            if !seen.insert(ptr) {
                return false;
            }
        }
        match ty {
            UType::Var(id) => {
                let r = self.find_ro(*id);
                match &self.vars[r as usize].state {
                    VarState::Free => true,
                    VarState::Bound(t) => {
                        let t = t.clone();
                        self.has_free_var_walk(&t, seen)
                    }
                    VarState::Linked(n) => {
                        let n = *n;
                        self.has_free_var_walk(&UType::Var(n), seen)
                    }
                }
            }
            UType::Prim(_) => false,
            UType::Adt(_, args) | UType::Tuple(args) => {
                args.iter().any(|a| self.has_free_var_walk(a, seen))
            }
            UType::Fun(f) => self.has_free_var_walk(&f.arg, seen) || self.has_free_var_walk(&f.res, seen),
        }
    }

    /// Structural equality-safety violation: a function value or `file`
    /// anywhere inside (brief §3.1). Share-aware: revisit = already checked
    /// with no violation found (violations short-circuit the whole walk).
    pub fn contains_fun_or_file(&self, ty: &UType) -> bool {
        let mut seen = HashSet::new();
        self.contains_fun_or_file_walk(ty, &mut seen)
    }

    fn contains_fun_or_file_walk(&self, ty: &UType, seen: &mut HashSet<usize>) -> bool {
        if let Some(ptr) = UType::node_ptr(ty) {
            if !seen.insert(ptr) {
                return false;
            }
        }
        match ty {
            UType::Var(id) => {
                let r = self.find_ro(*id);
                match &self.vars[r as usize].state {
                    VarState::Bound(t) => {
                        let t = t.clone();
                        self.contains_fun_or_file_walk(&t, seen)
                    }
                    _ => false,
                }
            }
            UType::Prim(Prim::File) => true,
            UType::Prim(_) => false,
            // A function value anywhere inside is the violation itself.
            UType::Fun(_) => true,
            UType::Adt(_, args) | UType::Tuple(args) => {
                args.iter().any(|a| self.contains_fun_or_file_walk(a, seen))
            }
        }
    }

    /// Ordered-domain check: only integer types, `char` and `string` are
    /// ordered (brief §3.1). Share-aware; free variables read as "not
    /// ordered" — callers deciding leftover-ness use [`Typer::has_free_var`]
    /// separately.
    pub fn is_ordered_type(&self, ty: &UType) -> bool {
        let mut seen = HashSet::new();
        self.is_ordered_walk(ty, &mut seen)
    }

    fn is_ordered_walk(&self, ty: &UType, seen: &mut HashSet<usize>) -> bool {
        if let Some(ptr) = UType::node_ptr(ty) {
            if !seen.insert(ptr) {
                // Revisit: the first visit completed without a violation
                // (violations short-circuit), so treat as ordered-ok here.
                return true;
            }
        }
        match ty {
            UType::Var(id) => {
                let r = self.find_ro(*id);
                match &self.vars[r as usize].state {
                    VarState::Bound(t) => {
                        let t = t.clone();
                        self.is_ordered_walk(&t, seen)
                    }
                    _ => false,
                }
            }
            UType::Prim(p) => p.is_integer() || *p == Prim::Char || *p == Prim::String,
            UType::Fun(_) | UType::Adt(..) | UType::Tuple(_) => false,
        }
    }

    // -- integer-literal range obligations ------------------------------------------------

    /// Range-check one integer-literal obligation after defaulting: the
    /// variable's resolved type must be a concrete integer whose range
    /// contains the literal value (signed/unsigned ranges; negatives, min,
    /// max and the huge-literal sentinel included).
    pub fn check_int_obligation(&mut self, obl: &IntObligation) -> Result<(), TypeError> {
        self.default_var_if_int(obl.var);
        let r = self.find(obl.var);
        let ty = match &self.vars[r as usize].state {
            VarState::Bound(t) => {
                let t = t.clone();
                self.resolve(&t)
            }
            VarState::Free => {
                // A free integer-kind variable was just defaulted above, so
                // this arm is an ordinary variable carrying a literal — it
                // cannot arise for well-formed obligations; treat as i8.
                UType::Prim(Prim::I8)
            }
            VarState::Linked(n) => {
                let n = *n;
                UType::Var(n)
            }
        };
        match &ty {
            UType::Prim(p) => {
                let (lo, hi) = p.int_range().unwrap_or((0, 0));
                if obl.value < lo || obl.value > hi {
                    let shown = if obl.value == i128::MAX {
                        "too large to represent".to_string()
                    } else {
                        obl.value.to_string()
                    };
                    return Err(TypeError::new(
                        obl.span,
                        format!(
                            "integer literal {shown} is out of range for `{}` ({}..{})",
                            p.name(),
                            lo,
                            hi
                        ),
                    ));
                }
                Ok(())
            }
            other => {
                let got = self.render(other);
                let shown = if obl.value == i128::MAX {
                    "too large to represent".to_string()
                } else {
                    obl.value.to_string()
                };
                Err(TypeError::new(
                    obl.span,
                    format!("integer literal {shown} was typed `{got}`, not an integer type"),
                ))
            }
        }
    }
}

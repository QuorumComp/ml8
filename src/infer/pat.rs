use std::collections::HashSet;

use crate::ast::{Pattern as APat, Type as AType};
use crate::span::Span;
use crate::types::{instantiate_fields, Env, Prim, RefKind, Scheme, UType, ValueInfo, VarKind};
use crate::unify::{IntObligation, TypeError};

use super::typed::*;
use super::Infer;

impl Infer {
    // -- patterns ------------------------------------------------------------------

    /// Type a pattern against `expected`, binding its variables into `env`
    /// and rejecting duplicate binders within the pattern.
    ///
    /// F1 (stack safety): each pattern form is its own small method — the
    /// recursion `type_pattern → form → children` carries one form's locals
    /// per frame (same discipline as [`Self::infer_expr`]).
    pub(super) fn type_pattern(&mut self, pat: &APat, expected: &UType, env: &mut Env, binders: &mut HashSet<String>) -> Result<TypedPat, TypeError> {
        let span = pat.span();
        let (node, ty): (TPat, UType) = match pat {
            APat::Wild(_) => (TPat::Wild(span), expected.clone()),
            APat::Var { name, .. } => {
                let slot = self.bind_binder(name, expected.clone(), env, binders, span)?;
                (TPat::Var { name: name.clone(), slot, span }, expected.clone())
            }
            APat::Int { text, .. } => self.tp_int(text, expected, span)?,
            APat::Char { value, .. } => {
                self.typer.unify(expected, &UType::Prim(Prim::Char), span, "char literal pattern")?;
                (TPat::Char { value: *value, span }, UType::Prim(Prim::Char))
            }
            APat::Str { value, .. } => self.tp_str(value, expected, span)?,
            APat::Bool { value, .. } => {
                self.typer.unify(expected, &UType::Prim(Prim::Bool), span, "bool literal pattern")?;
                (TPat::Bool { value: *value, span }, UType::Prim(Prim::Bool))
            }
            APat::Unit(_) => {
                self.typer.unify(expected, &UType::Prim(Prim::Unit), span, "unit pattern")?;
                (TPat::Unit(span), UType::Prim(Prim::Unit))
            }
            APat::Ctor { name, args, .. } => self.tp_ctor(name, args, expected, env, binders, span)?,
            APat::Tuple { items, .. } => self.tp_tuple(items, expected, env, binders, span)?,
            APat::List { items, .. } => self.tp_list(items, expected, env, binders, span)?,
            APat::Cons { head, tail, .. } => self.tp_cons(head, tail, expected, env, binders, span)?,
            APat::As { pat: inner, name, .. } => self.tp_as(inner, name, expected, env, binders, span)?,
            APat::Annotated { pat: inner, ty, .. } => self.tp_annotated(inner, ty, expected, env, binders, span)?,
        };
        Ok(TypedPat { node, ty })
    }

    fn tp_int(&mut self, text: &str, expected: &UType, span: Span) -> Result<(TPat, UType), TypeError> {
        let value = parse_int_literal(text);
        let kappa = self.typer.new_var(VarKind::Int);
        self.typer.int_obligations.push(IntObligation { value, var: kappa, span });
        self.typer.unify(&UType::Var(kappa), expected, span, "integer literal pattern")?;
        Ok((TPat::LitInt { text: text.to_string(), value, span }, UType::Var(kappa)))
    }

    fn tp_str(&mut self, value: &[u8], expected: &UType, span: Span) -> Result<(TPat, UType), TypeError> {
        if value.len() > MAX_CONTENT_LEN {
            return Err(TypeError::new(span, format!("string literal exceeds the {}-byte representable content ceiling", MAX_CONTENT_LEN)));
        }
        self.typer.unify(expected, &UType::Prim(Prim::String), span, "string literal pattern")?;
        Ok((TPat::Str { value: value.to_vec(), span }, UType::Prim(Prim::String)))
    }

    fn tp_ctor(&mut self, name: &str, args: &[APat], expected: &UType, env: &mut Env, binders: &mut HashSet<String>, span: Span) -> Result<(TPat, UType), TypeError> {
        let info = self.resolve_ctor(name, span)?;
        let k = info.arity();
        // Same surface validation as `exhaust::normalize` (defensive
        // duplication kept in sync by tests).
        let field_pats: Vec<&APat> = match (k, args.len()) {
            (0, 0) => vec![],
            (1, 1) => vec![&args[0]],
            (n, 1) if n >= 2 => match &args[0] {
                APat::Tuple { items, .. } if items.len() == n => items.iter().collect(),
                _ => return Err(TypeError::new(span, format!("constructor `{name}` takes {n} fields — apply it as `{name} (p1, …)`"))),
            },
            (n, 0) if n >= 1 => {
                return Err(TypeError::new(
                    span,
                    format!(
                        "constructor `{name}` takes {n} field(s) — a bare constructor with fields is rejected in this position; apply it in parentheses: `({name} …)`"
                    ),
                ))
            }
            (0, n) => return Err(TypeError::new(span, format!("nullary constructor `{name}` applied to {n} argument(s)"))),
            (n, m) => return Err(TypeError::new(span, format!("constructor `{name}` takes {n} field(s), got {m} argument group(s)"))),
        };
        let mut aargs: Vec<UType> = Vec::with_capacity(info.adt.tyvar_names.len());
        for _ in 0..info.adt.tyvar_names.len() {
            aargs.push(UType::Var(self.typer.new_var(VarKind::Ordinary)));
        }
        let pat_ty = UType::adt(info.adt.clone(), aargs.clone());
        self.typer.unify(&pat_ty, expected, span, &format!("constructor pattern `{name}`"))?;
        let field_tys = instantiate_fields(&aargs, &info.fields);
        let mut typed_args = vec![];
        for (i, fp) in field_pats.iter().enumerate() {
            let fty = field_tys.get(i).cloned().unwrap_or(UType::Prim(Prim::Unit));
            typed_args.push(self.type_pattern(fp, &fty, env, binders)?);
        }
        Ok((TPat::Ctor { ctor: info, args: typed_args, span }, pat_ty))
    }

    fn tp_tuple(&mut self, items: &[APat], expected: &UType, env: &mut Env, binders: &mut HashSet<String>, span: Span) -> Result<(TPat, UType), TypeError> {
        let mut fresh: Vec<UType> = Vec::with_capacity(items.len());
        for _ in items.iter() {
            fresh.push(UType::Var(self.typer.new_var(VarKind::Ordinary)));
        }
        self.typer.unify(expected, &UType::tuple(fresh.clone()), span, "tuple pattern")?;
        let mut typed = vec![];
        for (it, fty) in items.iter().zip(fresh.iter()) {
            typed.push(self.type_pattern(it, fty, env, binders)?);
        }
        Ok((TPat::Tuple { items: typed, span }, UType::tuple(fresh)))
    }

    fn tp_list(&mut self, items: &[APat], expected: &UType, env: &mut Env, binders: &mut HashSet<String>, span: Span) -> Result<(TPat, UType), TypeError> {
        let elem = self.typer.new_var(VarKind::Ordinary);
        let list_ty = self.list_type(UType::Var(elem));
        self.typer.unify(expected, &list_ty, span, "list pattern")?;
        let mut typed = vec![];
        for it in items {
            typed.push(self.type_pattern(it, &UType::Var(elem), env, binders)?);
        }
        Ok((TPat::List { items: typed, span }, list_ty))
    }

    fn tp_cons(&mut self, head: &APat, tail: &APat, expected: &UType, env: &mut Env, binders: &mut HashSet<String>, span: Span) -> Result<(TPat, UType), TypeError> {
        let elem = self.typer.new_var(VarKind::Ordinary);
        let list_ty = self.list_type(UType::Var(elem));
        self.typer.unify(expected, &list_ty, span, "cons pattern")?;
        let h = self.type_pattern(head, &UType::Var(elem), env, binders)?;
        let t = self.type_pattern(tail, &list_ty, env, binders)?;
        Ok((TPat::Cons { head: Box::new(h), tail: Box::new(t), span }, list_ty))
    }

    fn tp_as(&mut self, inner: &APat, name: &str, expected: &UType, env: &mut Env, binders: &mut HashSet<String>, span: Span) -> Result<(TPat, UType), TypeError> {
        let tp = self.type_pattern(inner, expected, env, binders)?;
        let slot = self.bind_binder(name, tp.ty.clone(), env, binders, span)?;
        let as_ty = tp.ty.clone();
        Ok((TPat::As { pat: Box::new(tp), name: name.to_string(), slot, span }, as_ty))
    }

    fn tp_annotated(&mut self, inner: &APat, ty: &AType, expected: &UType, env: &mut Env, binders: &mut HashSet<String>, span: Span) -> Result<(TPat, UType), TypeError> {
        let ann = self.conv_type(ty)?;
        let tp = self.type_pattern(inner, expected, env, binders)?;
        self.typer.unify(&tp.ty, &ann, span, "pattern annotation")?;
        Ok((TPat::Annotated { pat: Box::new(tp), ann: ann.clone(), span }, ann))
    }



    /// Bind a pattern variable, returning the inference-assigned local slot
    /// id (M3 handoff: the id is retained on [`TPat::Var`] / [`TPat::As`] so
    /// monomorphization can map [`RefTarget::Local`] references to binders).
    fn bind_binder(&mut self, name: &str, ty: UType, env: &mut Env, binders: &mut HashSet<String>, span: Span) -> Result<u32, TypeError> {
        if !binders.insert(name.to_string()) {
            return Err(TypeError::new(span, format!("duplicate binder `{name}` in pattern")));
        }
        let slot = self.next_slot;
        self.next_slot += 1;
        env.insert_local(
            name.to_string(),
            ValueInfo { scheme: Scheme::mono(ty), kind: RefKind::Local, span, slot },
        );
        Ok(slot)
    }
}

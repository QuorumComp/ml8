use std::collections::HashMap;

use crate::ast::Type as AType;
use crate::types::{Prim, UType, VarKind};
use crate::unify::TypeError;

use super::Infer;

impl Infer {
    // -- type conversion ---------------------------------------------------------------

    /// Convert an annotation/declaration type to a [`UType`]. Annotation type
    /// variables are ordinary variables scoped to this annotation (fresh per
    /// annotation, named per declaration for diagnostics) — no rigid skolems,
    /// no higher-rank (brief §3.1).
    pub(super) fn conv_type(&mut self, t: &AType) -> Result<UType, TypeError> {
        let mut tvmap: HashMap<String, u32> = HashMap::new();
        self.conv_type_inner(t, &mut tvmap)
    }

    fn conv_type_inner(&mut self, t: &AType, tvmap: &mut HashMap<String, u32>) -> Result<UType, TypeError> {
        match t {
            AType::Var { name, span } => {
                if let Some(&id) = tvmap.get(name) {
                    return Ok(UType::Var(id));
                }
                let id = self.typer.new_var_named(VarKind::Ordinary, name);
                tvmap.insert(name.clone(), id);
                let _ = span;
                Ok(UType::Var(id))
            }
            AType::Con { name, args, span } => {
                if let Some(p) = Prim::from_name(name) {
                    if !args.is_empty() {
                        return Err(TypeError::new(*span, format!("primitive type `{name}` takes no type arguments")));
                    }
                    return Ok(UType::Prim(p));
                }
                let tc = match self.env.get_type_ctor(name) {
                    Some(c) => c,
                    None => {
                        return Err(TypeError::new(*span, format!("unknown type `{name}`")))
                    }
                };
                if args.len() != tc.arity {
                    return Err(TypeError::new(
                        *span,
                        format!("type `{name}` takes {} type argument(s), got {}", tc.arity, args.len()),
                    ));
                }
                let mut uargs = vec![];
                for a in args {
                    uargs.push(self.conv_type_inner(a, tvmap)?);
                }
                Ok(UType::adt(tc.def.clone(), uargs))
            }
            AType::Tuple { items, .. } => {
                let mut out = vec![];
                for it in items {
                    out.push(self.conv_type_inner(it, tvmap)?);
                }
                Ok(UType::tuple(out))
            }
            AType::Fun { arg, res, .. } => {
                let a = self.conv_type_inner(arg, tvmap)?;
                let r = self.conv_type_inner(res, tvmap)?;
                Ok(UType::fun(a, r))
            }
        }
    }

    /// Convert a type-declaration field type to a schematic [`crate::types::SchField`].
    pub(super) fn conv_field(&mut self, t: &AType, tvmap: &HashMap<String, u32>, decl_name: &str) -> Result<crate::types::SchField, TypeError> {
        use crate::types::SchField;
        match t {
            AType::Var { name, span } => match tvmap.get(name) {
                Some(&i) => Ok(SchField::Slot(i)),
                None => Err(TypeError::new(*span, format!("unbound type variable `'{name}` in `type {decl_name}`"))),
            },
            AType::Con { name, args, span } => {
                if let Some(p) = Prim::from_name(name) {
                    if !args.is_empty() {
                        return Err(TypeError::new(*span, format!("primitive type `{name}` takes no type arguments")));
                    }
                    return Ok(SchField::Prim(p));
                }
                let tc = match self.env.get_type_ctor(name) {
                    Some(c) => c,
                    None => return Err(TypeError::new(*span, format!("unknown type `{name}` in `type {decl_name}` — a forward reference to a later type declaration is not allowed"))),
                };
                if args.len() != tc.arity {
                    return Err(TypeError::new(*span, format!("type `{name}` takes {} type argument(s), got {}", tc.arity, args.len())));
                }
                let mut subs = vec![];
                for a in args {
                    subs.push(self.conv_field(a, tvmap, decl_name)?);
                }
                Ok(SchField::Adt(tc.def.clone(), subs))
            }
            AType::Tuple { items, .. } => {
                let mut out = vec![];
                for it in items {
                    out.push(self.conv_field(it, tvmap, decl_name)?);
                }
                Ok(SchField::Tuple(out))
            }
            AType::Fun { arg, res, .. } => {
                let a = self.conv_field(arg, tvmap, decl_name)?;
                let r = self.conv_field(res, tvmap, decl_name)?;
                Ok(SchField::Fun(Box::new(a), Box::new(r)))
            }
        }
    }

    /// Extern signatures: scalar-only (i8 u8 i16 u16 i32 u32 char bool unit),
    /// curried arrow chains of scalars allowed; anything else (arrow-as-parameter,
    /// tuple/ADT/string/bytes/list/file/type-variable) is an error. Monomorphic.
    pub(super) fn conv_extern_type(&mut self, t: &AType) -> Result<UType, TypeError> {
        let span = t.span();
        match t {
            AType::Fun { arg, res, .. } => {
                // Parameters must be scalars; the result may continue the
                // curried arrow chain (brief §3.4: arrow-as-parameter is an
                // error).
                let a = self.conv_extern_scalar(arg)?;
                let r = self.conv_extern_type(res)?;
                Ok(UType::fun(a, r))
            }
            AType::Var { .. } => Err(TypeError::new(span, "extern types are monomorphic — type variables are not allowed")),
            AType::Tuple { .. } => Err(TypeError::new(span, "tuple types are not allowed in extern signatures — extern types are scalar only")),
            AType::Con { name, args, .. } => {
                if !args.is_empty() {
                    return Err(TypeError::new(span, format!("type `{name}` takes type arguments — extern types are scalar only")));
                }
                match Prim::from_name(name) {
                    Some(p @ (Prim::I8 | Prim::I16 | Prim::I32 | Prim::U8 | Prim::U16 | Prim::U32 | Prim::Char | Prim::Bool | Prim::Unit)) => Ok(UType::Prim(p)),
                    Some(other) => Err(TypeError::new(span, format!("`{}` is not a scalar type — extern signatures accept i8 u8 i16 u16 i32 u32 char bool unit only", other.name()))),
                    None => Err(TypeError::new(span, format!("`{name}` is not a scalar type — extern signatures accept i8 u8 i16 u16 i32 u32 char bool unit only"))),
                }
            }
        }
    }

    /// An extern parameter position: scalar only (an arrow there is the
    /// rejected "arrow-as-parameter" shape).
    fn conv_extern_scalar(&mut self, t: &AType) -> Result<UType, TypeError> {
        match t {
            AType::Fun { .. } => Err(TypeError::new(
                t.span(),
                "arrow types are not allowed as extern parameters — extern signatures are curried chains of scalars (e.g. `u8 -> u16 -> unit`)",
            )),
            other => self.conv_extern_type(other),
        }
    }
}

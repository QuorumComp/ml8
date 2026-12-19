//! Exhaustiveness, parameter-pattern irrefutability and redundant-pattern
//! detection (M2 — IMPLEMENTATION-PLAN tasks 4–5, DESIGN-BRIEF §3.2/§4).
//!
//! One machinery, three uses:
//! - **match exhaustiveness** — the arm patterns must cover every value of
//!   the scrutinee type; ADT/tuple/list/cons/nested/`as`/annotated patterns
//!   included; `bool` is enumerable (`true`/`false` arms suffice), `unit` is
//!   single (`()` exhaustive); integer/char/string literal domains are not
//!   enumerable, so those matches require a wildcard/variable catch-all arm;
//! - **parameter irrefutability** — a `let`/`fun` parameter pattern must
//!   match *every* value of its type (`let f -1 = …`, a cons pattern,
//!   `let f (Some x) = …` are errors; the check is `covers` with a single
//!   row, so a single-constructor ADT pattern `A x` is irrefutable);
//! - **redundant-pattern warnings** — structural subsumption against the
//!   preceding arms (non-fatal; a warning carries the arm's span).
//!
//! The coverage decision is a specialization procedure on a pattern matrix:
//! the first column is discriminated by the shape of its type (ADT
//! constructors / `bool` / `unit` / tuple expansion / infinite literal
//! domains), rows that cannot match a branch are dropped, constructor
//! fields become new columns, and the sub-matrices are checked recursively.
//! A row that is `CatchAll` in every remaining column covers its branch.
//! For an infinite-domain column (integers, `char`, `string`) coverage
//! requires the catch-all rows alone to cover the remaining columns —
//! finitely many literal arms can never cover such a domain (brief §3.2:
//! literal matches require a wildcard). Termination: every recursive call
//! works on strict subtrees of the (finite, depth-bounded) source patterns.

use std::collections::HashMap;
use std::slice::from_ref;
use std::sync::Arc;

use crate::ast::Pattern as APat;
use crate::span::Span;
use crate::types::{instantiate_fields, CtorInfo, Prim, UType, VarKind};
use crate::unify::{TypeError, Typer};

// ---------------------------------------------------------------------------
// Normalized patterns
// ---------------------------------------------------------------------------

/// A normalized (post-typing) pattern: constructors resolved to their
/// [`CtorInfo`], list literals/cons expanded to `[]`/`::` constructor
/// chains, `as`/annotations transparent (unwrapped), literals kept as
/// atoms. This is the input of the coverage and subsumption checks.
#[derive(Clone, Debug)]
pub enum NP {
    /// `_` or a variable binder (matches everything of the pattern's type).
    CatchAll,
    LitInt(i128),
    LitChar(u8),
    LitStr(Arc<Vec<u8>>),
    LitBool(bool),
    UnitPat,
    /// Resolved constructor application with its (normalized) field patterns.
    Ctor(Arc<CtorInfo>, Vec<NP>),
    Tuple(Vec<NP>),
}

/// Normalize a typed pattern. `ctors` is the global constructor table.
/// Constructor resolution/arity was already validated by the pattern typer;
/// the `Err` arms are defensive.
pub fn normalize(pat: &APat, ctors: &HashMap<String, Arc<CtorInfo>>) -> Result<NP, TypeError> {
    match pat {
        APat::Wild(_) | APat::Var { .. } => Ok(NP::CatchAll),
        APat::Int { text, .. } => Ok(NP::LitInt(crate::infer::parse_int_literal(text))),
        APat::Char { value, .. } => Ok(NP::LitChar(*value)),
        APat::Str { value, .. } => Ok(NP::LitStr(Arc::new(value.clone()))),
        APat::Bool { value, .. } => Ok(NP::LitBool(*value)),
        APat::Unit(_) => Ok(NP::UnitPat),
        APat::As { pat, .. } => normalize(pat, ctors),
        APat::Annotated { pat, .. } => normalize(pat, ctors),
        APat::Tuple { items, .. } => {
            let mut out = Vec::with_capacity(items.len());
            for it in items {
                out.push(normalize(it, ctors)?);
            }
            Ok(NP::Tuple(out))
        }
        APat::Ctor { name, args, span } => {
            let info = ctors
                .get(name)
                .cloned()
                .ok_or_else(|| TypeError::new(*span, format!("unknown constructor `{name}`")))?;
            let k = info.arity();
            // Surface forms: nullary `C`; single-field `C p` or `C (p1, …)`
            // (tuple literal for multi-field ctors — brief §4).
            let fields: Vec<&APat> = match (k, args.len()) {
                (0, 0) => vec![],
                (1, 1) => vec![&args[0]],
                (n, 1) if n >= 2 => match &args[0] {
                    APat::Tuple { items, .. } if items.len() == n => items.iter().collect(),
                    _ => {
                        return Err(TypeError::new(
                            *span,
                            format!(
                                "constructor `{name}` takes {n} fields — apply it as `{} ({})`",
                                name,
                                (0..n).map(|i| format!("p{i}")).collect::<Vec<_>>().join(", ")
                            ),
                        ))
                    }
                },
                (0, n) => {
                    return Err(TypeError::new(
                        *span,
                        format!("nullary constructor `{name}` applied to {n} argument(s)"),
                    ))
                }
                (n, m) => {
                    return Err(TypeError::new(
                        *span,
                        format!("constructor `{name}` takes {n} field(s), got {m} argument group(s)"),
                    ))
                }
            };
            let mut nfs = Vec::with_capacity(fields.len());
            for f in fields {
                nfs.push(normalize(f, ctors)?);
            }
            Ok(NP::Ctor(info, nfs))
        }
        APat::List { items, span } => {
            // `[p1; …; pn]` ≡ `p1 :: … :: pn :: []`.
            let nil = ctors
                .get("[]")
                .cloned()
                .ok_or_else(|| TypeError::new(*span, "internal: prelude constructor `[]` missing"))?;
            let mut acc = NP::Ctor(nil, vec![]);
            for it in items.iter().rev() {
                acc = NP::Ctor(cons_info(ctors, *span)?, vec![normalize(it, ctors)?, acc]);
            }
            Ok(acc)
        }
        APat::Cons { head, tail, span } => {
            let cons = cons_info(ctors, *span)?;
            Ok(NP::Ctor(cons, vec![normalize(head, ctors)?, normalize(tail, ctors)?]))
        }
    }
}

fn cons_info(ctors: &HashMap<String, Arc<CtorInfo>>, span: Span) -> Result<Arc<CtorInfo>, TypeError> {
    ctors.get("::").cloned().ok_or_else(|| {
        TypeError::new(span, "internal: prelude constructor `::` missing".to_string())
    })
}

// ---------------------------------------------------------------------------
// Coverage (exhaustiveness / irrefutability)
// ---------------------------------------------------------------------------

/// Is `pat` exhaustive for `ty` — i.e. irrefutable (matches every value of
/// `ty`)? Used for `let`/`fun` parameter positions (brief §3.2: a refutable
/// parameter pattern is an error).
pub fn is_irrefutable(typer: &mut Typer, ty: &UType, pat: &NP) -> bool {
    first_gap(typer, from_ref(ty), vec![vec![pat.clone()]]).is_none()
}

/// Check that `arms` cover every value of `ty`. On failure returns a
/// positioned non-exhaustiveness error (`match_span` witnesses the match).
pub fn check_exhaustive(
    typer: &mut Typer,
    ty: &UType,
    arms: &[NP],
    match_span: Span,
) -> Result<(), TypeError> {
    let rows: Vec<Vec<NP>> = arms.iter().cloned().map(|a| vec![a]).collect();
    match first_gap(typer, from_ref(ty), rows) {
        None => Ok(()),
        Some(gap) => Err(TypeError::new(match_span, format!("non-exhaustive match: {gap}"))),
    }
}

/// The first coverage gap, described; `None` = the rows cover the space.
/// `cols` are the column types; each row holds one pattern per column.
fn first_gap(typer: &mut Typer, cols: &[UType], rows: Vec<Vec<NP>>) -> Option<String> {
    if rows.is_empty() {
        return Some(describe_open_column(typer, cols));
    }
    // A row that is CatchAll in every column covers the whole space.
    if rows
        .iter()
        .any(|r| r.len() == cols.len() && r.iter().all(|p| matches!(p, NP::CatchAll)))
    {
        return None;
    }
    if cols.is_empty() {
        return None; // vacuous (caught above) — defensive
    }
    let t0 = typer.resolve(&cols[0]);
    let rest = &cols[1..];
    match &t0 {
        UType::Prim(Prim::Bool) => {
            for (val, name) in [(true, "true"), (false, "false")] {
                let mut sub: Vec<Vec<NP>> = vec![];
                for r in &rows {
                    match &r[0] {
                        // CatchAll rows consume the column; LitBool(val) rows too.
                        NP::CatchAll => sub.push(r[1..].to_vec()),
                        NP::LitBool(b) if *b == val => sub.push(r[1..].to_vec()),
                        _ => {}
                    }
                }
                if sub.is_empty() {
                    return Some(format!("the `{name}` case"));
                }
                if let Some(g) = first_gap(typer, rest, sub) {
                    return Some(format!("the `{name}` case: {g}"));
                }
            }
            None
        }
        UType::Prim(Prim::Unit) => {
            let sub: Vec<Vec<NP>> = rows
                .iter()
                .filter(|r| matches!(&r[0], NP::CatchAll | NP::UnitPat))
                .map(|r| r[1..].to_vec())
                .collect();
            if sub.is_empty() {
                return Some("the `()` case".to_string());
            }
            first_gap(typer, rest, sub)
        }
        // Infinite literal domains: integers, char, string — and unresolved
        // variables. An integer-kind variable IS the integer domain (the
        // literals typed it); an ordinary free variable means an undetermined
        // type (defensive: after typing the scrutinee is resolved in every
        // well-formed program).
        UType::Prim(p) if p.is_integer() || *p == Prim::Char || *p == Prim::String => {
            infinite_gap(typer, rest, &rows)
        }
        UType::Var(v) => {
            // Intentional `if_same_then_else` shape: an integer-kind variable
            // and an ordinary variable covered by a catch-all arm both route to
            // the same infinite-domain handler, but the two guards express
            // different coverage rules — keep them separate for readability
            // (Batch 0 record; the allowance keeps the F2 lint gate honest).
            #[allow(clippy::if_same_then_else)]
            if typer.kind_of(*v) == VarKind::Int {
                infinite_gap(typer, rest, &rows)
            } else if rows.iter().any(|r| matches!(r[0], NP::CatchAll)) {
                infinite_gap(typer, rest, &rows)
            } else {
                Some("the scrutinee type is not determined".to_string())
            }
        }
        UType::Tuple(items) => {
            let mut newcols: Vec<UType> = items.to_vec();
            newcols.extend_from_slice(rest);
            let mut sub = vec![];
            for r in &rows {
                match &r[0] {
                    NP::CatchAll => sub.push(r[1..].to_vec()),
                    NP::Tuple(ps) if ps.len() == items.len() => {
                        let mut row = ps.clone();
                        row.extend_from_slice(&r[1..]);
                        sub.push(row);
                    }
                    _ => {}
                }
            }
            if sub.is_empty() {
                return Some("the pattern shapes do not line up with the tuple".to_string());
            }
            first_gap(typer, &newcols, sub)
        }
        UType::Adt(def, args) => {
            let ctors = def.ctor_list();
            for ctor in &ctors {
                let field_tys = instantiate_fields(args, &ctor.fields);
                let nfields = field_tys.len();
                let mut newcols: Vec<UType> = field_tys;
                newcols.extend_from_slice(rest);
                let mut sub = vec![];
                for r in &rows {
                    match &r[0] {
                        NP::CatchAll => sub.push(r[1..].to_vec()),
                        NP::Ctor(c, ps) if Arc::ptr_eq(c, ctor) && ps.len() == nfields => {
                            let mut row = ps.clone();
                            row.extend_from_slice(&r[1..]);
                            sub.push(row);
                        }
                        _ => {}
                    }
                }
                if sub.is_empty() {
                    return Some(format!("the `{}` case", ctor.name));
                }
                if let Some(g) = first_gap(typer, &newcols, sub) {
                    return Some(format!("the `{}` case: {g}", ctor.name));
                }
            }
            None
        }
        UType::Fun(..) => Some("a function value cannot be matched".to_string()),
        // `bytes` / `file` and any other shape with no enumerable structure:
        // literal matching cannot cover them.
        other => Some(format!(
            "values of `{}` cannot be covered by these patterns",
            typer.render(other)
        )),
    }
}

/// Infinite-domain column: coverage requires the CatchAll rows alone to
/// cover the remaining columns (finitely many literals never cover an
/// integer/char/string domain — brief §3.2).
fn infinite_gap(typer: &mut Typer, rest: &[UType], rows: &[Vec<NP>]) -> Option<String> {
    let catch: Vec<Vec<NP>> = rows
        .iter()
        .filter(|r| matches!(r[0], NP::CatchAll))
        .map(|r| r[1..].to_vec())
        .collect();
    if catch.is_empty() {
        return Some(
            "literal arms leave values unmatched — a match on an integer, \
             `char` or `string` domain requires a wildcard or variable arm"
                .to_string(),
        );
    }
    first_gap(typer, rest, catch)
}

fn describe_open_column(typer: &mut Typer, cols: &[UType]) -> String {
    if let Some(c0) = cols.first() {
        let t = typer.resolve(c0);
        format!("every value of `{}` is unmatched", typer.render(&t))
    } else {
        "no arm matches".to_string()
    }
}

// ---------------------------------------------------------------------------
// Redundant-pattern detection (structural subsumption; warnings only)
// ---------------------------------------------------------------------------

/// Does pattern `p` subsume pattern `t` (every value matching `t` also
/// matches `p`)? Structural, conservative — it only answers `true` when
/// certain, so a warning is never spurious.
fn subsumes(p: &NP, t: &NP) -> bool {
    match (p, t) {
        (NP::CatchAll, _) => true,
        (_, NP::CatchAll) => false,
        (NP::LitInt(a), NP::LitInt(b)) => a == b,
        (NP::LitChar(a), NP::LitChar(b)) => a == b,
        (NP::LitStr(a), NP::LitStr(b)) => Arc::ptr_eq(a, b) || **a == **b,
        (NP::LitBool(a), NP::LitBool(b)) => a == b,
        (NP::UnitPat, NP::UnitPat) => true,
        (NP::Ctor(c1, f1), NP::Ctor(c2, f2)) => {
            Arc::ptr_eq(c1, c2)
                && f1.len() == f2.len()
                && f1.iter().zip(f2).all(|(x, y)| subsumes(x, y))
        }
        (NP::Tuple(a), NP::Tuple(b)) => {
            a.len() == b.len() && a.iter().zip(b).all(|(x, y)| subsumes(x, y))
        }
        _ => false,
    }
}

/// Is arm `target` redundant given the preceding arms `prev` (all at the
/// same type)? Redundant = some earlier arm subsumes it.
pub fn is_redundant(target: &NP, prev: &[NP]) -> bool {
    prev.iter().any(|p| subsumes(p, target))
}
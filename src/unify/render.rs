use crate::types::{UType, VarKind};

use super::{Typer, VarState};

/// Rendering budget (characters) for any diagnostic/summary type string.
pub const RENDER_CAP: i64 = 512;

impl Typer {
    // -- rendering (capped, read-only) ------------------------------------------------

    /// Render a type for diagnostics, CAPPED at [`RENDER_CAP`] characters
    /// (every emitted character spends budget; on exhaustion rendering stops
    /// and the caller-visible result is marked `…`). A diagnostic never
    /// builds an unbounded string, however large the type DAG (F2).
    pub fn render(&self, ty: &UType) -> String {
        let mut left: i64 = RENDER_CAP;
        let s = self.render_b(ty, &mut left);
        if left <= 0 {
            format!("{s}…")
        } else {
            s
        }
    }

    fn render_b(&self, ty: &UType, b: &mut i64) -> String {
        if *b <= 0 {
            return String::new();
        }
        // Entry cost: every node visit spends budget even before emitting,
        // so pure structural descent into a deep spine is bounded too
        // (without this, rendering a depth-K chain costs O(K) even when the
        // output cap stops emission early — F2).
        *b -= 1;
        match ty {
            UType::Var(id) => {
                let r = self.find_ro(*id);
                let st = self.vars[r as usize].state.clone();
                match st {
                    VarState::Free => {
                        let s = if self.vars[r as usize].kind == VarKind::Int {
                            "integer".to_string()
                        } else {
                            let n = self.vars[r as usize].name.clone();
                            if n.is_empty() { "'_".to_string() } else { format!("'{n}") }
                        };
                        *b -= s.chars().count() as i64;
                        s
                    }
                    VarState::Bound(t) => {
                        let t = t.clone();
                        self.render_b(&t, b)
                    }
                    VarState::Linked(n) => self.render_b(&UType::Var(n), b),
                }
            }
            UType::Prim(p) => {
                let s = p.name().to_string();
                *b -= s.len() as i64;
                s
            }
            UType::Adt(def, args) => {
                if args.is_empty() {
                    let s = def.name.clone();
                    *b -= s.len() as i64;
                    return s;
                }
                let mut out = String::new();
                out.push_str(&def.name);
                *b -= def.name.len() as i64;
                out.push(' ');
                *b -= 1;
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        if *b <= 0 {
                            return out;
                        }
                        out.push(' ');
                        *b -= 1;
                    }
                    out.push_str(&self.render_atom_b(a, b));
                }
                out
            }
            UType::Tuple(items) => {
                let mut out = String::new();
                for (i, a) in items.iter().enumerate() {
                    if i > 0 {
                        if *b <= 0 {
                            return out;
                        }
                        out.push_str(" * ");
                        *b -= 3;
                    }
                    out.push_str(&self.render_atom_b(a, b));
                }
                out
            }
            UType::Fun(f) => {
                let mut out = self.render_atom_b(&f.arg, b);
                if *b <= 0 {
                    return out;
                }
                out.push_str(" -> ");
                *b -= 4;
                out.push_str(&self.render_b(&f.res, b));
                out
            }
        }
    }

    /// Render a type operand (parenthesising function/tuple/applied-ADT
    /// shapes so nested signatures stay readable).
    fn render_atom_b(&self, ty: &UType, b: &mut i64) -> String {
        let shaped = self.head_is_shaped(ty);
        let r = self.render_b(ty, b);
        if shaped && *b > 0 {
            *b -= 2; // the parentheses themselves spend budget
            format!("({r})")
        } else {
            r
        }
    }

    /// Does the head of `ty` (after following bindings) need parenthesisation
    /// as an operand? Read-only.
    fn head_is_shaped(&self, ty: &UType) -> bool {
        match ty {
            UType::Var(id) => {
                let r = self.find_ro(*id);
                match &self.vars[r as usize].state {
                    VarState::Bound(t) => {
                        let t = t.clone();
                        self.head_is_shaped(&t)
                    }
                    _ => false,
                }
            }
            UType::Fun(_) | UType::Tuple(_) => true,
            UType::Adt(_, args) => !args.is_empty(),
            UType::Prim(_) => false,
        }
    }
}

//! ASMotor text buffer with label table and jump-range fixup.
//!
//! `motorrc8` resolves `J`/`J/CC` displacements itself (labels are assembler
//! symbols), but the native displacement is a signed 8-bit offset: a target
//! farther than ±127 bytes is an assembler error (`F0109 Operand out of
//! range`). The emitter therefore predicts every line's byte size (the
//! expansion sizes are documented in `ai-docs/REFERENCE.md`; the catalog used
//! by the emit helpers takes the documented maxima, so a prediction is never
//! below the real size for the forms the emitter emits), computes label
//! addresses from the prefix sums, and replaces any jump whose predicted
//! distance exceeds the safe range with an absolute trampoline:
//!
//! - unconditional far: `ld bc,<label>` / `j (bc)` (2 lines)
//! - conditional far: `j/!cc .Lnear` / `ld bc,<label>` / `j (bc)` / `.Lnear:`
//!
//! The trampoline clobbers BC — legal at every emitted branch site by the
//! emitter's invariant that BC/DE/FT hold no live value across a branch (live
//! values live in DE frame cells; see the `emit` module docs).
//!
//! Fixup is a fixpoint: replacing a line shifts every later address, which can
//! turn a near jump far; the pass repeats until stable (each iteration
//! trampolines at least one site, so it terminates). A prediction that was too
//! small would surface as an `F0109` assembler error in the acceptance tests —
//! never as silent corruption (the assembler rejects out-of-range jumps).

use std::collections::{HashMap, HashSet};

use super::EmitError;

/// One emitted line of text plus its predicted byte size in the output image.
#[derive(Clone, Debug)]
struct Line {
    text: String,
    pred: usize,
}

/// A jump recorded before the final layout is known.
#[derive(Clone, Debug)]
pub enum Jump {
    /// `J label`
    J(String),
    /// `J/CC label`
    Jcc(String, String),
}

impl Jump {
    pub fn label(&self) -> &str {
        match self {
            Jump::J(l) => l,
            Jump::Jcc(_, l) => l,
        }
    }
}

/// A line of buffer content: either plain text or a pending jump site.
#[derive(Clone, Debug)]
enum Item {
    Text(Line),
    Jump { pending: Jump },
}

/// Predicted size of a native near jump (opcode + displacement).
const JUMP_PRED: usize = 2;

/// Maximum `J s8` displacement the emitter accepts for a direct (near) jump.
/// The native displacement is signed 8-bit (−128..+127); a small margin keeps
/// prediction jitter away from the boundary.
pub const MAX_NEAR_DISP: i64 = 120;

pub struct AsmBuf {
    items: Vec<Item>,
    /// Label name → item index (address = prefix sum of sizes before it).
    labels: HashMap<String, usize>,
    /// Symbols defined outside this file (`IMPORT`): jumps to them cannot be
    /// measured, so the fixup always trampolines them (the linker relocates
    /// the absolute `ld bc,<sym>` form).
    externals: HashSet<String>,
    /// Counter for generated trampoline labels (deterministic order).
    trampoline_ctr: u32,
}

impl Item {
    fn pred(&self) -> usize {
        match self {
            Item::Text(l) => l.pred,
            Item::Jump { .. } => JUMP_PRED,
        }
    }
}

impl AsmBuf {
    // Deliberate: `AsmBuf` is the emitter's assembly buffer, constructed
    // through `new()` inside the emitter; a `Default` impl would grow the
    // public surface without a consumer (REFACTOR-PLAN public-surface rule).
    #[allow(clippy::new_without_default)]
    pub fn new() -> AsmBuf {
        AsmBuf {
            items: vec![],
            labels: HashMap::new(),
            externals: HashSet::new(),
            trampoline_ctr: 0,
        }
    }

    /// Emit a plain line (tab-indented instruction or directive text).
    pub fn line(&mut self, pred: usize, text: impl Into<String>) {
        self.items.push(Item::Text(Line { text: text.into(), pred }));
    }

    /// Emit a comment line (zero bytes).
    pub fn comment(&mut self, text: impl Into<String>) {
        let text = text.into();
        self.items.push(Item::Text(Line { text: format!(";{text}"), pred: 0 }));
    }

    /// Emit a blank separator line (zero bytes).
    pub fn blank(&mut self) {
        self.items.push(Item::Text(Line { text: String::new(), pred: 0 }));
    }

    /// Emit a label definition (zero bytes).
    pub fn label(&mut self, name: impl Into<String>) {
        let name = name.into();
        debug_assert!(!self.labels.contains_key(&name), "duplicate label {name}");
        self.labels.insert(name, self.items.len());
    }

    /// Record a jump to `label` (near/far decided at finalize).
    pub fn jump(&mut self, pending: Jump) {
        self.items.push(Item::Jump { pending });
    }

    /// Mark `name` as externally defined (an `IMPORT`ed symbol): every jump
    /// to it becomes an absolute trampoline at finalize.
    pub fn mark_external(&mut self, name: impl Into<String>) {
        self.externals.insert(name.into());
    }

    /// Predicted byte address of `label` given the current contents.
    fn addr_of(&self, label: &str) -> Option<usize> {
        let idx = *self.labels.get(label)?;
        let mut addr = 0usize;
        for it in &self.items[..idx] {
            addr += it.pred();
        }
        Some(addr)
    }

    /// Resolve every pending jump: keep near jumps as-is (the assembler
    /// computes the displacement), replace far ones with absolute
    /// trampolines. Iterates to a fixpoint (trampolines shift later
    /// addresses). An undefined jump target is an emitter-internal
    /// invariant break — reported as an `EmitError`, never an abort (the
    /// `emit` module docs' depth-strategy rule).
    pub fn finalize(&mut self) -> Result<(), EmitError> {
        loop {
            let mut far: Option<(usize, Jump)> = None;
            let mut addr = 0usize;
            for (idx, it) in self.items.iter().enumerate() {
                if let Item::Jump { pending } = it {
                    // Native PC semantics: the displacement is relative to the
                    // byte after the 2-byte jump instruction.
                    let from = addr as i64 + 2;
                    match self.addr_of(pending.label()) {
                        Some(t) => {
                            let d = t as i64 - from;
                            if !(-MAX_NEAR_DISP..=MAX_NEAR_DISP).contains(&d) {
                                far = Some((idx, pending.clone()));
                                break;
                            }
                        }
                        None if self.externals.contains(pending.label()) => {
                            // External symbol: unmeasurable — trampoline.
                            far = Some((idx, pending.clone()));
                            break;
                        }
                        None => {
                            let lo = idx.saturating_sub(8);
                            let mut ctx = String::new();
                            for (k, it2) in self.items[lo..=idx.min(self.items.len() - 1)].iter().enumerate() {
                                let t = match it2 {
                                    Item::Text(l) => l.text.clone(),
                                    Item::Jump { pending } => format!("<JUMP to {}>", pending.label()),
                                };
                                ctx.push_str(&format!("  [{}+{}] {}\n", lo, k, t));
                            }
                            return Err(EmitError::internal(format!(
                                "internal: undefined jump target {}\ncontext:\n{}",
                                pending.label(),
                                ctx
                            )));
                        }
                    }
                }
                addr += it.pred();
            }
            match far {
                Some((idx, pending)) => self.trampoline_at(idx, &pending)?,
                None => return Ok(()),
            }
        }
    }

    fn trampoline_at(&mut self, idx: usize, pending: &Jump) -> Result<(), EmitError> {
        let target = pending.label().to_string();
        let mut repl: Vec<Item> = vec![];
        match pending {
            Jump::J(_) => {
                // ld bc,<target>  (4)  /  j (bc)  (1)
                repl.push(Item::Text(Line { text: format!("\tld\tbc,{target}"), pred: 4 }));
                repl.push(Item::Text(Line { text: "\tj\t(bc)".into(), pred: 1 }));
            }
            Jump::Jcc(cc, _) => {
                let inv = invert_cc(cc)?;
                let near = format!(".Ltr{}", self.trampoline_ctr);
                self.trampoline_ctr += 1;
                // j/!cc .Lnear (2) — skips the trampoline when cc fails
                repl.push(Item::Text(Line { text: format!("\tj/{inv}\t{near}"), pred: 2 }));
                repl.push(Item::Text(Line { text: format!("\tld\tbc,{target}"), pred: 4 }));
                repl.push(Item::Text(Line { text: "\tj\t(bc)".into(), pred: 1 }));
                repl.push(Item::Text(Line { text: format!("{near}:"), pred: 0 }));
            }
        }
        // The splice shifts every later item: keep the label table in step
        // (a stale index would mis-measure the next fixpoint pass and render
        // labels at the wrong positions). A label recorded AT the spliced
        // index stays put — it renders before the replacement's first line.
        let delta = repl.len() as i64 - 1;
        for li in self.labels.values_mut() {
            if *li > idx {
                *li = (*li as i64 + delta) as usize;
            }
        }
        self.items.splice(idx..idx + 1, repl);
        Ok(())
    }

    /// Render the buffer as text (label definitions rendered as `name:` lines
    /// at their positions; near jumps rendered as native `j`/`j/cc` forms).
    pub fn render(&self) -> String {
        let mut at: HashMap<usize, Vec<&String>> = HashMap::new();
        for (name, &idx) in &self.labels {
            at.entry(idx).or_default().push(name);
        }
        let mut out = String::new();
        for (idx, it) in self.items.iter().enumerate() {
            if let Some(names) = at.get(&idx) {
                let mut names = names.clone();
                names.sort();
                for n in names {
                    out.push_str(n);
                    // A name carrying its own suffix (the `Entry::` global
                    // marker the firmware convention uses) renders as-is.
                    if !n.ends_with(':') {
                        out.push(':');
                    }
                    out.push('\n');
                }
            }
            match it {
                Item::Text(l) => out.push_str(&l.text),
                Item::Jump { pending } => match pending {
                    // The common `push('\n')` below terminates the line — no
                    // trailing newline here (it would render a blank line).
                    Jump::J(label) => out.push_str(&format!("\tj\t{label}")),
                    Jump::Jcc(cc, label) => out.push_str(&format!("\tj/{cc}\t{label}")),
                },
            }
            out.push('\n');
        }
        out
    }
}

fn invert_cc(cc: &str) -> Result<String, EmitError> {
    match cc.to_ascii_uppercase().as_str() {
        "LE" => Ok("GT".into()),
        "GT" => Ok("LE".into()),
        "LT" => Ok("GE".into()),
        "GE" => Ok("LT".into()),
        "LEU" => Ok("GTU".into()),
        "GTU" => Ok("LEU".into()),
        "LTU" | "CS" => Ok("GEU".into()),
        "GEU" | "CC" => Ok("LTU".into()),
        "EQ" | "Z" => Ok("NE".into()),
        "NE" | "NZ" => Ok("EQ".into()),
        other => Err(EmitError::internal(format!(
            "internal: unknown condition code {other}"
        ))),
    }
}

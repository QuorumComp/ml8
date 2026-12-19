//! M4 backend: monomorphic Core → readable, self-contained ASMotor source.
//!
//! # What this module is
//!
//! [`emit_program`] takes the final M3 [`CoreProgram`] (after
//! [`crate::compile_to_core`]) and emits one `.rc8` file: startup, the
//! program's reachable function instances, the full runtime (allocator, RC
//! machinery, traps, `raw` stubs, syscall dispatch, extern wrappers,
//! destructor/equality routines), static data (`DATA_S`) and globals + heap
//! (`BSS_S`). [`compile_source`] runs the whole pipeline from source text.
//! The emitted file defines every EQU constant it needs (no firmware
//! `INCLUDE`) and links with `xlink -c hc8s -s Entry -m map -o out … -f hc800`.
//!
//! # The internal ABI (pinned for M4 — brief §3.6)
//!
//! **The DE register stack is the frame and argument stack.** A *slot* is a
//! `PICK DE,#k`/`STOW DE,#k` index (k = 1..127; index 0 is the register
//! cache, never storage — the register IS the stack top, and a plain register
//! write does not touch any stack cell). Per function, after the prologue:
//!
//! ```text
//!   slot 1..L          local cells: binder cells (1..B, in walk order) then
//!                      the emitter scratch pool (B+1..L)
//!   slot L+1..L+A      parameter cells (caller-pushed; param j's first cell
//!                      at L+1+off_j; a 32-bit value takes two consecutive
//!                      slots, MSW at the LOWER index — mirroring FT:FT')
//! ```
//!
//! - **Caller**: evaluates arguments left-to-right into scratch slots, pushes
//!   the cells in reverse slot order (last param's cells first, a 32-bit
//!   arg's LSW cell before its MSW cell), then `JAL target`. Each push is
//!   `pick de,#(src+shift)` / `push de` (the shift accounts for the active
//!   outgoing area: pushed cells sit below the frame, so frame slots are
//!   read at `slot + pushed_so_far`).
//! - **Callee**: entry has HL = return address (`JAL` writes the register
//!   only). Prologue: `push hl` when the function saves HL, then `push de`
//!   × L (frame cells — garbage content is fine: every cell is STOWed before
//!   any read; register-stack RAM is not initialised). The callee owns and
//!   pops its frame and argument cells in the epilogue (`pop de` × k for
//!   small frames, an LCR bulk advance with the result parked on the FT
//!   stack for large ones), restoring the caller's SP.
//! - **saves_hl**: the brief's `CoreFnAbi::saves_hl` counts non-tail `App`
//!   calls only — but the emitter also jal's for RC ops (retain/release),
//!   allocations, arithmetic helpers and eq routines, and every `JAL`
//!   clobbers HL. The emitter therefore computes its own requirement:
//!   `saves_hl' = abi.saves_hl || the body emits any jal` (see
//!   `emits_a_call` in `expr.rs`). A function that jal's without saving HL
//!   would return through a clobbered link register.
//! - **Results**: 16-bit in FT, 8-bit in T (low byte; F irrelevant), unit
//!   nothing, 32-bit as the `FT:FT'` ladder (MSW in FT, LSW in the next
//!   FT-stack cell). Consuming a ladder parks both words into DE-ring slots
//!   and restores SP_ft with the matching `pop ft` (`consume_ladder` /
//!   `to_slot`'s ladder arm).
//! - **Ring discipline (pinned)**: every frame slot — locals, scratch,
//!   params — lives on the **DE ring** only (`push de` prologue, `pick de,k`
//!   / `stow de,k` access, `pop de` / LCR epilogue). Each register pair has
//!   its OWN 256-cell stack: `STOW FT,#k` and `PICK DE,#k` address different
//!   memory, so the FT ring is reserved exclusively for the return-ladder
//!   ABI (`push ft` commits an LSW, `pop ft` reads one back and restores
//!   SP). Storing an FT-cache value into a frame slot goes through the
//!   `exg ft,de / stow de,k / exg ft,de` sandwich (`store_ft_slot`) — a pure
//!   store: neither register cache nor flags survive disturbed.
//! - **Tail calls** (O(1), brief §3.6; K9 geometry): arguments are evaluated
//!   into scratch slots, then STOWed into the TOP `A'` cells of the current
//!   frame — anchored at the param-area top (the tail callee's epilogue pops
//!   them, leaving SP exactly where this function's caller left it), the
//!   frame reserves `max(0, max_out_args − A)` padding cells above the
//!   scratch pool so the STOW indices stay positive without relying on the
//!   measured scratch high-water. `pop hl` restores the link when saved, an
//!   LCR advance of `L + A − A'` moves SP to the new argument-area start
//!   (zero ring drift per iteration — a 10,000+ iteration loop fits the
//!   256-cell DE ring), then `J target` / `J (reg)` — HL untouched, no
//!   dynamic copying. The LCR SP write clobbers DE, so an indirect tail
//!   re-derives the code word AFTER the adjust from slot 1 (the record
//!   rides the tail area as arg 0; K13). A tail list wider than the whole
//!   frame is a *frame too large*-class diagnostic — never a wrapped index.
//! - **Destination classes** (§3.6 contract): binary-op operands stage as
//!   lhs→FT / rhs→BC (the alternation), 8-bit operands as T/C, 32-bit as
//!   `FT:FT'`; persistent values live in DE frame cells (reloaded with
//!   PICK/STOW). BC/DE/FT hold NO live value across a branch or jump
//!   (everything live is parked in slots) — that invariant is what makes the
//!   far-jump trampolines (`ld bc,<label>` / `j (bc)`) legal everywhere.
//! - **Frame budget**: every emitted `PICK/STOW DE,#k` index is inside
//!   `local_cells + params` (binders + scratch high-water + tail padding +
//!   params) ≤ 127, checked statically per function; over-budget functions
//!   fail with the *frame too large* diagnostic (never a wrapped index).
//! - **Heap word loads (K5)**: reading a 16-bit word through an FT pointer
//!   goes through the general-pair borrow (`load_word_ft`: `EXG FT,BC` /
//!   stepped `LD T,(BC+)` / `LD F,(BC+)`). The old `ld t,(ft)` + `ld f,(ft)`
//!   pair is BROKEN and banned: the first byte load writes T — the low half
//!   of the very pointer being read — so the second load reads through a
//!   corrupted address. Single byte-class `ld t,(ft)` stays (FT dies with
//!   it). Borrow sites must have BC dead and may not rely on flags across
//!   the load (the stepped high-byte access replaces the condition codes).
//!
//! # Emitted file structure (brief §3.5)
//!
//! `SECTION "Code",CODE` first with global `Entry::` at $0000 (xlink's
//! `image_CheckEntry`: the kernel reti's to $0000, so the entry must be the
//! first location of the first section). The entry runs `di` — the client
//! space owns $0000-$003F as interrupt vectors and the program never services
//! interrupts — then jumps over a reserved $0040-$00FF vector page
//! (`DS`, inert under the kernel: SYS switches to the kernel MMU config; the
//! page is the simulator harness's shim landing zone for headless runs),
//! then program code, then runtime code. The EMISSION order (fixed,
//! deterministic): the entry stub; the reachable function bodies (they
//! collect the needs — families, conversions, raw members, eq nodes — and
//! consume the eq-node records in fid order); `ml8_init_run` (the top-level
//! initialisers as their own routine — they jal too); the destructor-family
//! fixpoint (a family's derived destructor discovers its pointer-children's
//! families, so the queues drain until stable); the startup BODY (its
//! worklist-head zeroing needs the COMPLETE family set); then the runtime
//! (allocator, retain, traps, drain — which unrolls one pop loop per family,
//! so it also needs the final set — equality routines, raw stubs,
//! conversions, arithmetic helpers, extern wrappers). Static data (`DATA_S`): string
//! literals and nullary static blocks (`rc = 0` headers), trap messages, the
//! syscall dispatch table. `BSS_S`: global cells, the heap (`ml8_heap`,
//! `--heap`, default 32768), and every runtime control word — the kernel
//! neither zeroes nor loads BSS, so startup explicitly initialises all of it
//! (heap base/limit/bump/free-head, worklist heads, the drain flag, the four
//! entry SP snapshots via LCR on `RC8_SP_FT/BC/DE/HL` indices 0-3) BEFORE
//! any allocation or release, then calls `ml8_init_run` (the top-level
//! initialisers in source order), calls `main ()`, and falls through to the
//! exit path: restore the SPs and `SYS KExit`. Everything crossing the
//! syscall boundary lives ≥ $4000 by section placement.
//!
//! # Syscall numbering (pinned mapping)
//!
//! `raw.syscall n` takes the ABSTRACT kernel-syscall id 0..18 (the kernel's
//! vector-table order: reset, clearScreen, textSetAttributes, charOut,
//! execute, exit, debugCharOut, charIn, getBlockDevice, getVolume,
//! openDirectory, readDirectory, printError, getCommandLine, openFile,
//! closeFile, readFile, closeDirectory, getKernelVersion). The hardware
//! `SYS imm` jumps to `imm*8` and the kernel's vector table starts at $0040
//! (= SYS 8), so the runtime dispatches id n through a 19-entry table to
//! `SYS (8+n)`; n outside 0..18 takes the invalid-syscall trap. The EQU
//! block names every immediate (`ML8_SYS_*`).
//!
//! # RC worklist interpretation (recorded deviation)
//!
//! Brief §3.3 pins: dead blocks thread onto the worklist using the block's
//! `rc` field as next pointer, and the drain runs destructors iteratively.
//! A SINGLE type-erased list cannot dispatch per-block destructors (the
//! pinned block format `{rc, size}` carries no type field), so the worklist
//! is implemented as one head cell PER destructor family (ADT instance /
//! closure-universal / seq / file / derived tuple), each threaded exactly as
//! pinned (rc field = next pointer), drained by one iterative sweep routine
//! that repeats passes until every family list is empty. Children threaded
//! during a destructor are picked up by later passes — nothing ever recurses
//! over data depth (a 1000-node list frees in one `SpineLoop` iteration
//! chain). `release(ptr, dtor)` is resolved statically at every call site:
//! the family IS the dtor binding (per-family release entries).
//!
//! # Closure release dispatch
//!
//! A `Fun`-typed value's static type does not identify its record shape, so
//! closure records form ONE universal family: the drain reads the record's
//! `code` field (payload+0) and dispatches through an emitted comparison
//! chain to the per-code-function [`crate::core::DtorPlan::Closure`] destructor.
//!
//! # Depth/stack strategy (M4 entry condition (b))
//!
//! The emitter receives programs of at most [`CORE_DEPTH_LIMIT`] (12000)
//! Core depth. Strategy:
//!
//! - every scanning/collection walk is ITERATIVE (explicit stacks; the
//!   shared `crate::core::push_children_rev` discipline) — cons chains
//!   from flat list literals never recurse the Rust stack during collection;
//! - constructor chains are emitted through an iterative spine walk
//!   (levels collected first, fields parked top-down, cells built
//!   innermost-first) — emitting a 12000-deep chain costs O(1) Rust stack.
//!   The BOUND is the DE frame budget, not the stack: each level costs ~2
//!   frame slots (the parked non-chain field + the level's block-pointer
//!   temp), so a single literal chain beyond roughly 55–60 levels fails
//!   with the *frame too large* diagnostic for a leaf function (N4: the
//!   real bound — 127 minus params and the O(1) staging, over 2 slots per
//!   level; an honest compile-time bound — never a wrapped index, never a
//!   crash; the tests pin a 50-element literal emitting and a 100-element
//!   one diagnosed). Programmatically-built lists stay O(1) slots per
//!   iteration (each level's staging frees before the next);
//! - the expression emitter recurses once per Core node (≤ 12000) with
//!   small frames and runs on a scoped 32 MiB worker thread (the same
//!   pattern as the typechecker and M3 passes): worst-case recursion
//!   (12000 × ~0.5 KiB debug-build frames ≈ 6 MiB) fits with wide margin;
//! - frame-slot allocation is two-pass per function (measure scratch
//!   high-water, then emit with the final layout) — no recursive analysis;
//! - a deep shape past the limit cannot reach the emitter (M3 rejects it
//!   with a positioned diagnostic); any emitter-internal invariant break
//!   becomes an `EmitError`, never an abort.
//!
//! # CLI
//!
//! `ml8 --emit-asm <prog.ml8> [-o <out.rc8>] [--heap <n>]` compiles all the
//! way to ASMotor source: to `-o <out.rc8>` when given, otherwise to stdout
//! (the two-positional `--emit-asm <out> <in>` form also works). `--heap`
//! sets the allocator reservation (default 32768; > 65535 is rejected — the
//! limit arithmetic is 16-bit). The default mode (typecheck + dump) and
//! `--ast` are unchanged.

pub mod buf;
mod expr;
mod frame;
pub(crate) mod layout;
mod ops;
mod plans;
mod runtime;

use std::collections::{HashMap, HashSet};
use std::hash::Hash;

use crate::core::{
    AdtInstId, BuiltinId, CoreCallee, CoreEntry, CoreError, CoreExpr, CoreFnShape, CoreProgram,
    CoreScalar, CoreType, ExternId, FnId, GlobalId, StaticId, TypeIndex, CORE_DEPTH_LIMIT,
};
use crate::span::Span;

use buf::{AsmBuf, Jump};
pub use layout::Family;

/// Default heap size (brief §3.3/§3.5: 32 KiB, `--heap` configurable).
pub const DEFAULT_HEAP_SIZE: u32 = 32768;

/// A compile failure in the emit stage: a positioned message like every
/// earlier pass's diagnostics.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EmitError {
    pub span: Span,
    pub msg: String,
}

impl EmitError {
    pub fn new(span: Span, msg: impl Into<String>) -> EmitError {
        EmitError { span, msg: msg.into() }
    }
    pub(crate) fn internal(msg: impl Into<String>) -> EmitError {
        EmitError { span: Span::default(), msg: msg.into() }
    }
    /// The *frame too large* diagnostic (M4 task 2): a function's static DE
    /// frame requirement exceeds the 0..127 `PICK/STOW DE,#k` budget.
    pub(crate) fn frame_too_large(span: Span, name: &str, needed: u16) -> EmitError {
        EmitError::new(
            span,
            format!(
                "function `{name}` frame too large: needs {needed} DE frame slots \
                 (frame cells + params + outgoing area); the PICK/STOW DE,#k index \
                 budget is 0..127 — split the function or reduce its live locals"
            ),
        )
    }
}

impl std::fmt::Display for EmitError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.msg)
    }
}

impl std::error::Error for EmitError {}

impl From<CoreError> for EmitError {
    fn from(e: CoreError) -> EmitError {
        EmitError { span: e.span, msg: e.msg }
    }
}

/// Emit ASMotor source for a finished Core program. `heap_size` is the
/// `--heap` configuration (bytes reserved for `ml8_heap` in BSS_S). The
/// limit arithmetic is 16-bit, so a heap larger than the word window is a
/// compile-time diagnostic (never a silently wrapped limit).
pub fn emit_program(prog: &CoreProgram, heap_size: u32) -> Result<String, EmitError> {
    if heap_size > u16::MAX as u32 {
        return Err(EmitError::new(
            Span::default(),
            format!(
                "heap size {heap_size} exceeds the 16-bit allocator window \
                 (max {max}); the limit arithmetic is 16-bit",
                max = u16::MAX
            ),
        ));
    }
    // Run on a scoped large-stack worker (module docs: depth strategy).
    let prog = prog.clone();
    crate::on_worker("emit", move || {
        let mut em = Emitter::new(&prog, heap_size);
        em.run()?;
        em.assemble_file()
    })
}

/// The full pipeline from source text: parse → typecheck (M5 combined path:
/// the embedded stdlib loads first and its members resolve to real compiled
/// definitions — [`crate::infer::typecheck_combined`]) → Core → emit.
/// Errors carry spans for positioned diagnostics.
pub fn compile_source(src: &str, heap_size: u32) -> Result<String, EmitError> {
    let decls = crate::parse_program(src)
        .map_err(|e| EmitError::new(Span::at(e.offset()), format!("frontend error: {e:?}")))?;
    let typed = crate::infer::typecheck_combined(&decls, true)
        .map_err(|e| EmitError::new(e.span, format!("typecheck: {}", e.msg)))?;
    let core = crate::compile_to_core(&typed)?;
    emit_program(&core, heap_size)
}

// ---------------------------------------------------------------------------
// Emitter state
// ---------------------------------------------------------------------------

/// One recorded Eq node (pre-walk order = emission order): its routine
/// label, plan and compared type.
#[derive(Clone, Debug)]
pub(crate) struct EqNodeRec {
    pub label: String,
    pub plan: crate::core::EqPlan,
    pub cmp_ty: CoreType,
}

/// An insertion-ordered set: `Vec` for first-encounter output order plus a
/// `HashSet` for O(1) membership. Emission is deterministic only while both
/// views agree, so every ordered runtime collection goes through this helper
/// instead of hand-maintaining a pair that can drift. The backing views are
/// encapsulated — no `Deref` to the `Vec` — so the set cannot be mutated
/// (pushed/sorted/cleared) behind the `seen` view's back; the surface is the
/// explicit `insert`/`get`/`len`/`is_empty`/`iter` plus iteration by clone or
/// reference.
#[derive(Clone)]
pub(crate) struct OrderedSet<T> {
    items: Vec<T>,
    seen: HashSet<T>,
}

impl<T> Default for OrderedSet<T> {
    fn default() -> Self {
        OrderedSet { items: Vec::new(), seen: HashSet::new() }
    }
}

impl<T> OrderedSet<T> {
    /// Borrow the element at `index` in output order (`None` when out of
    /// bounds) — the explicit read accessor replacing the former `Deref`.
    fn get(&self, index: usize) -> Option<&T> {
        self.items.get(index)
    }
}

impl<T: Clone + Eq + Hash> OrderedSet<T> {
    /// Insert `value` if it is not already present; returns whether it was
    /// inserted (the first-encounter winner).
    fn insert(&mut self, value: T) -> bool {
        if self.seen.contains(&value) {
            return false;
        }
        self.seen.insert(value.clone());
        self.items.push(value);
        true
    }

    fn len(&self) -> usize {
        self.items.len()
    }

    fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    fn iter(&self) -> std::slice::Iter<'_, T> {
        self.items.iter()
    }
}

impl<T> IntoIterator for OrderedSet<T> {
    type Item = T;
    type IntoIter = std::vec::IntoIter<T>;
    fn into_iter(self) -> Self::IntoIter {
        self.items.into_iter()
    }
}

impl<'a, T> IntoIterator for &'a OrderedSet<T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.items.iter()
    }
}

/// Needs collected during body emission, resolved by the runtime phase.
#[derive(Default)]
pub(crate) struct Needs {
    pub alloc: bool,
    pub free: bool,
    pub retain: bool,
    pub trap_oom: bool,
    pub trap_div: bool,
    pub trap_sys: bool,
    /// Release/dtor families, in first-encounter order (deterministic).
    pub families: OrderedSet<Family>,
    /// Equality: per-node routines (pre-walk order; `eq_node_ctr_used`
    /// counts the real-pass emissions) and per-instance structural plans.
    /// `eq_nodes` is a sequence (one record per Eq node, labels unique);
    /// the instance collections are deduplicated in first-encounter order.
    pub eq_nodes: Vec<EqNodeRec>,
    pub eq_node_ctr_used: usize,
    pub eq_instances: OrderedSet<AdtInstId>,
    pub eq_instance_structural: OrderedSet<AdtInstId>,
    pub eq_instance_plan: HashMap<AdtInstId, crate::core::EqPlan>,
    /// String/bytes content equality helper (TestStrEq + Seq plans).
    pub eqseq: bool,
    /// String ordering helper (Ord on the string domain).
    pub ord_str: bool,
    /// Closure code functions whose records exist (drain dispatch chain).
    pub cl_codes: OrderedSet<FnId>,
    /// `raw` members referenced (membership only; emission order is fixed).
    pub raw: HashSet<&'static str>,
    /// M5 internal primitives referenced (`__ml8_*` — hand-written runtime
    /// routines emitted under their own names; first-encounter order).
    pub primitives: OrderedSet<String>,
    /// Conversion endpoints referenced as values (`ml8_builtin_{name}`).
    pub convs: OrderedSet<(CoreScalar, CoreScalar)>,
    /// Extern declarations referenced (wrappers emitted).
    pub externs: OrderedSet<ExternId>,
    /// Arithmetic helpers needed.
    pub mul16: bool,
    pub mul32: bool,
    pub div16: bool,
    pub div32: bool,
    pub shifts32: bool,
    /// Global cells to allocate (referenced or initialised).
    pub globals: OrderedSet<GlobalId>,
    /// Statics to emit (referenced).
    pub statics: OrderedSet<StaticId>,
    /// Labels to IMPORT (extern target symbols; a namespace member the
    /// standalone builtin path leaves to an external object — the M5
    /// combined path compiles the stdlib in-program, so its members are
    /// ordinary function instances and never import).
    pub imports: OrderedSet<String>,
}

pub(crate) struct Emitter<'p> {
    prog: &'p CoreProgram,
    idx: TypeIndex<'p>,
    code: AsmBuf,
    needs: Needs,
    /// Local-label counter (unique generated labels).
    lctr: u32,
    /// Current function context (set while emitting a body).
    ctx: Option<frame::FnCtx>,
    /// Reachable function set (computed by the driver).
    reach: Vec<bool>,
    heap_size: u32,
}

impl<'p> Emitter<'p> {
    fn new(prog: &'p CoreProgram, heap_size: u32) -> Emitter<'p> {
        let idx = TypeIndex::new(&prog.types, &prog.adts);
        Emitter {
            prog,
            idx,
            code: AsmBuf::new(),
            needs: Needs::default(),
            lctr: 0,
            ctx: None,
            reach: vec![false; prog.functions.len()],
            heap_size,
        }
    }

    /// A fresh unique local label.
    fn fresh(&mut self) -> String {
        self.lctr += 1;
        format!(".Le{}", self.lctr)
    }

    fn internal<T>(&self, msg: impl Into<String>) -> Result<T, EmitError> {
        Err(EmitError::internal(msg))
    }

    // -- small emission helpers -------------------------------------------------

    /// One instruction line with an explicit predicted size.
    fn il(&mut self, pred: usize, text: impl Into<String>) {
        self.code.line(pred, text);
    }

    fn comment(&mut self, text: impl Into<String>) {
        self.code.comment(text);
    }

    fn blank(&mut self) {
        self.code.blank();
    }

    fn label(&mut self, name: impl Into<String>) {
        self.code.label(name);
    }

    fn jump(&mut self, j: Jump) {
        self.code.jump(j);
    }

    // -- type/layout convenience ---------------------------------------------------

    fn cells_of(&self, ty: &CoreType) -> u16 {
        layout::cells(ty, self.prog, &self.idx)
    }

    fn class_of(&self, ty: &CoreType) -> layout::ValueClass {
        layout::value_class(ty, self.prog, &self.idx)
    }

    fn storage_of(&self, ty: &CoreType) -> u16 {
        layout::storage_size(ty, self.prog, &self.idx)
    }

    fn adt(&self, inst: AdtInstId) -> &'p crate::core::CoreAdt {
        &self.prog.adts[inst as usize]
    }

    fn fn_at(&self, id: FnId) -> &'p crate::core::CoreFn {
        &self.prog.functions[id as usize]
    }

    fn global_at(&self, id: GlobalId) -> &'p crate::core::CoreGlobal {
        &self.prog.globals[id as usize]
    }

    fn static_at(&self, id: StaticId) -> &'p crate::core::CoreStatic {
        &self.prog.statics[id as usize]
    }

    fn builtin_at(&self, id: BuiltinId) -> &'p crate::core::CoreBuiltin {
        &self.prog.builtins[id as usize]
    }

    fn extern_at(&self, id: ExternId) -> &'p crate::core::CoreExtern {
        &self.prog.externs[id as usize]
    }

    /// The RC family of a type (None = no block).
    fn rc_family(&self, ty: &CoreType) -> Option<Family> {
        layout::rc_family(ty, self.prog, &self.idx)
    }

    /// Ensure a release/dtor family is emitted (collected for the runtime
    /// phase; idempotent).
    fn ensure_family(&mut self, ty: &CoreType) -> Result<Option<Family>, EmitError> {
        let fam = match self.rc_family(ty) {
            Some(f) => f,
            None => return Ok(None),
        };
        self.needs.families.insert(fam.clone());
        Ok(Some(fam))
    }

    fn note_global(&mut self, gid: GlobalId) {
        self.needs.globals.insert(gid);
    }

    fn note_static(&mut self, sid: StaticId) {
        self.needs.statics.insert(sid);
    }

    /// Note a closure code function (drain dispatch chain member).
    fn note_cl_code(&mut self, fid: FnId) {
        if self.fn_at(fid).abi.shape == CoreFnShape::Closure {
            self.needs.cl_codes.insert(fid);
        }
    }

    /// The static-block label of a nullary constructor of a payload type, and
    /// a note to emit it.
    fn note_ctor_nullary_static(&mut self, adt: AdtInstId) {
        let a = self.adt(adt);
        for c in &a.ctors {
            if c.nullary {
                if let Some(sl) = &c.static_label {
                    for s in &self.prog.statics {
                        if &s.label == sl {
                            self.note_static(s.id);
                        }
                    }
                }
            }
        }
    }

    /// Runtime-need collection for a builtin reference (raw members,
    /// M5 primitives, conversions, standalone-path namespace imports).
    fn collect_builtin_needs(&mut self, bid: BuiltinId) {
        let b = self.builtin_at(bid);
        if b.primitive {
            // M5: a reserved `__ml8_*` primitive — the runtime phase emits
            // the hand-written routine under the label (its own name).
            self.needs.primitives.insert(b.label.clone());
            return;
        }
        match (b.ns.as_deref(), b.member.as_deref(), &b.conv) {
            (Some("raw"), Some(m), None) => match m {
                "peek8" => {
                    self.needs.raw.insert("peek8");
                }
                "poke8" => {
                    self.needs.raw.insert("poke8");
                }
                "addr_of" => {
                    self.needs.raw.insert("addr_of");
                }
                "syscall" => {
                    self.needs.raw.insert("syscall");
                    self.needs.trap_sys = true;
                }
                _ => {}
            },
            (None, None, Some((from, to))) => {
                self.needs.convs.insert((*from, *to));
            }
            (Some(_), Some(_), None) => {
                // A namespace member with no compiled definition behind it
                // (only reachable from the standalone builtin path — the M5
                // combined path compiles every member in-program, so its
                // references are ordinary function instances). The call
                // references the label; import it so the link resolves once
                // an external object provides it.
                self.needs.imports.insert(b.label.clone());
            }
            _ => {}
        }
    }

    fn collect_extern_needs(&mut self, eid: ExternId) {
        self.needs.externs.insert(eid);
        let name = self.extern_at(eid).name.clone();
        self.needs.imports.insert(name);
    }

    /// Peel a curried arrow chain into (param types, result).
    fn peel_arrow(
        &self,
        ty: &CoreType,
        what: &str,
        span: Span,
    ) -> Result<(Vec<CoreType>, CoreType), EmitError> {
        crate::core::peel_arrow(ty, span, what).map_err(EmitError::from)
    }
}

// ---------------------------------------------------------------------------
// Driver
// ---------------------------------------------------------------------------

impl<'p> Emitter<'p> {
    /// The whole emission driver.
    fn run(&mut self) -> Result<(), EmitError> {
        // (a) Reachability (entry condition (a)): only instances reachable
        // from the entry point, the global initialisers, ClosureConstruct
        // codes and App callees are emitted.
        self.compute_reach();
        // Equality pre-walk (its order must match the emission order:
        // functions by id, then the initialisers).
        self.collect_eq_nodes()?;
        // The Entry stub goes FIRST: it must be the first location of the
        // first section ($0000 — xlink's image_CheckEntry; the kernel reti's
        // there). The startup BODY is emitted late: it zeroes every worklist
        // head, and the family set is only complete after the bodies and the
        // initialisers have been emitted.
        self.emit_entry_stub();
        // Function bodies (two-pass each: measure then emit). Needs are
        // collected here; the eq-node counter consumes its records in this
        // order (functions by id, then the initialisers) — matching the
        // pre-walk.
        for fid in 0..self.prog.functions.len() {
            if !self.reach[fid] {
                continue;
            }
            self.emit_function(fid as FnId)?;
        }
        // Top-level initialisers as their own routine (they may jal, and they
        // register the families their expressions release).
        self.emit_init_run()?;
        // Destructor families + closure-code destructors to a fixpoint —
        // before the drain (which unrolls one pop loop per family) and before
        // the startup body (which zeroes every worklist head).
        self.emit_family_fixpoint()?;
        // The startup body: control words, jal ml8_init_run, the main call,
        // the exit + SP-restore paths.
        self.emit_startup_body()?;
        // Runtime blocks (allocator, traps, drain, equality, raw stubs,
        // conversions, arithmetic helpers, extern wrappers) in a fixed
        // deterministic order.
        self.emit_runtime()?;
        // Imported symbols are defined outside this file: register them so
        // the jump fixup trampolines every reference instead of failing.
        for name in self.needs.imports.clone() {
            self.code.mark_external(name);
        }
        // Jump fixup for the Code section.
        self.code.finalize()?;
        Ok(())
    }

    /// Mark the reachable function set: roots = the entry instance and every
    /// global initialiser, transitively through bodies (`App` callees,
    /// `ClosureConstruct` codes). Iterative (chain-depth discipline).
    fn compute_reach(&mut self) {
        let mut stack: Vec<Root> = vec![];
        if let Some(CoreEntry::Func(fid)) = self.prog.entry {
            stack.push(Root::Fn(fid));
        }
        for &gid in &self.prog.inits {
            stack.push(Root::Global(gid));
        }
        if let Some(CoreEntry::Global(gid)) = self.prog.entry {
            stack.push(Root::Global(gid));
        }
        while let Some(root) = stack.pop() {
            match root {
                Root::Fn(fid) => {
                    if self.reach[fid as usize] {
                        continue;
                    }
                    self.reach[fid as usize] = true;
                    let body = self.fn_at(fid).body.clone();
                    if let Some(body) = body {
                        self.scan_fn_refs(&body, &mut stack);
                    }
                }
                Root::Global(gid) => {
                    let init = self.global_at(gid).init.clone();
                    if let Some(init) = init {
                        self.scan_fn_refs(&init, &mut stack);
                    }
                }
            }
        }
    }

    /// Iteratively collect the function references inside one expression
    /// tree (App callees + ClosureConstruct codes). No needs collection here
    /// — the real emission collects those over exactly the reachable code.
    fn scan_fn_refs(&mut self, e: &CoreExpr, stack: &mut Vec<Root>) {
        let mut work: Vec<&CoreExpr> = vec![e];
        while let Some(node) = work.pop() {
            match node {
                CoreExpr::App { callee: CoreCallee::Func { func }, .. } => {
                    stack.push(Root::Fn(*func));
                }
                CoreExpr::ClosureConstruct { code, .. } => {
                    stack.push(Root::Fn(*code));
                }
                _ => {}
            }
            crate::core::push_children_rev(node, &mut work);
        }
    }

    /// Assemble the final file text: header comment, EQU block, IMPORT
    /// block, then the Code/Data/Bss sections.
    fn assemble_file(&self) -> Result<String, EmitError> {
        let mut out = String::new();
        out.push_str("; ml8 emitted program — generated ASMotor source (M4 backend).\n");
        out.push_str("; Self-contained: every constant is defined below; no firmware INCLUDE.\n");
        out.push_str("; Assemble: motorrc8 -o <file>.obj <file.asm>\n");
        out.push_str("; Link:     xlink -c hc8s -s Entry -m <file>.map -o <file> <file>.obj -f hc800\n");
        out.push('\n');
        out.push_str(&self.equ_block());
        out.push('\n');
        if !self.needs.imports.is_empty() {
            // Sorted output order (the set's encounter order is not it); the
            // collect goes through the explicit `iter` — OrderedSet has no
            // mutating `Deref` (Low-1: the `seen` view stays authoritative).
            let mut imports: Vec<String> = self.needs.imports.iter().cloned().collect();
            imports.sort();
            imports.dedup();
            for name in imports {
                out.push_str(&format!("\tIMPORT\t{name}\n"));
            }
            out.push('\n');
        }
        out.push_str("\tSECTION\t\"Code\",CODE\n");
        out.push_str(&self.code.render());
        out.push('\n');
        out.push_str(&self.data_section());
        out.push('\n');
        out.push_str(&self.bss_section());
        Ok(out)
    }
}

/// Reachability worklist roots.
enum Root {
    Fn(FnId),
    Global(GlobalId),
}

/// The depth limit this module inherits (re-exported for docs/tests).
pub const INHERITED_CORE_DEPTH_LIMIT: u32 = CORE_DEPTH_LIMIT;


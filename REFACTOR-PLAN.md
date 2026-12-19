# REFACTOR PLAN — ml8 structural/code-health campaign

**Status:** Campaign complete through Batch F2. Stage A (plan + F1 pin/policy + Batch 0 + Batch 1), Batch 2 (emit/runtime split, commit `d83f8a6`), Batch 3 (mono split, commit `d5861f7`), Batch 4 (infer split), Batch 5 (closure + rc splits) and Batch 6 (unify + types splits) are implemented, accepted by the independent Reviewer on 2026-12-19, and committed inside `ml8`. Batch F2 (Clippy cleanup + lint gate + Stage A carry-overs + rustdoc hygiene) is implemented and **Reviewer-accepted 2026-12-19** — targeted re-verification, conditional on the record-only corrections applied in this file — and is committed inside `ml8` with this record; the campaign (stages A–G) is done. The gate summary and the final refactor report are the last sections of this file.
**Baseline:** ml8 `90fac6a` (tree clean at assignment); v1 acceptance record remains in `IMPLEMENTATION-PLAN.md`.

| Stage | Batch | State (2026-12-19) |
|---|---|---|
| A | Plan + F1 + Batch 0 + Batch 1 | done — Reviewer-accepted, committed |
| B | Batch 2 — emit/runtime split | done — Reviewer-accepted, committed |
| C | Batch 3 — mono split | done — Reviewer-accepted 2026-12-19, committed |
| D | Batch 4 — infer split | done — Reviewer-accepted 2026-12-19, committed |
| E | Batch 5 — closure + rc splits | done — Reviewer-accepted 2026-12-19, committed |
| F | Batch 6 — unify + types splits | done — Reviewer-accepted 2026-12-19, committed |
| G | Batch F2 — Clippy cleanup + lint gate | done — Reviewer-accepted 2026-12-19, committed |
**Authority:** this file stages the refactor campaign only. `DESIGN-BRIEF.md` remains the language/ABI contract and `IMPLEMENTATION-PLAN.md` remains the milestone record.

## Goal and non-negotiables

This campaign improves structure and code health only. It does not change language
semantics, the internal or standard ABI, public behaviour, diagnostics policy,
runtime behaviour, emitted Core, emitted ASMotor, goldens, or acceptance evidence.

Every batch must clear the same gates before Reviewer sign-off:

1. `cargo test` — the 358-test baseline suite stays green.
2. Fresh-target LALRPOP regeneration — zero conflicts and exactly the one known
   generated `parser.rs` warning; hand-written sources remain warning-free.
3. `python3 tools/smoke.py` — 33/33 real kernel/emulator witnesses.
4. `python3 tools/acceptance.py` — 15/15 acceptance witnesses with exact output.
5. Determinism and byte-identical emitted asm/goldens: motion and helper changes
   must not alter Core or emitted output.
6. Independent Reviewer sign-off before the next batch starts.
7. Commit only after acceptance, inside `ml8`; never bump or commit meta
   submodule pointers without an explicit request, and never push unless asked.

Interim Clippy warnings are expected until Batch F2. This stage adds no source-level
Clippy cleanup and installs no Clippy gate; the final batch performs the cleanup
and then enforces `cargo clippy --all-targets -- -D warnings`.

## Batch order

| Stage | Batch | Scope | Exit condition |
|---|---|---|---|
| A | Plan + F1 + Batch 0 + Batch 1 | Record this plan; pin toolchain/format/lint policy; small hygiene; shared helpers and primitive-id/worker/OrderedSet cleanup | Reviewer sign-off, then commit |
| B | Batch 2 | Split `src/emit/runtime.rs` into child modules | Reviewer sign-off, then commit |
| C | Batch 3 | Split `src/mono.rs` into child modules | Reviewer sign-off, then commit |
| D | Batch 4 | Split `src/infer.rs` into child modules while preserving `ml8::infer::*` paths | Reviewer sign-off, then commit |
| E | Batch 5 | Split `src/closure.rs` and `src/rc.rs` while preserving contract docs | Reviewer sign-off, then commit |
| F | Batch 6 | Split `src/unify.rs` and `src/types.rs` while preserving paths | Reviewer sign-off, then commit |
| G | Batch F2 | Hand-written Clippy cleanup and lint gate | Reviewer sign-off, then final report |

The module splits land before any V2-1 modules. A split is motion only: do not
reorder logic, rename semantic symbols, change visibility beyond what the split
requires, or merge contract documentation into code comments.

## Batch 0 — small hygiene

- Remove the three stale `#[allow(dead_code)]` attributes in `src/emit/mod.rs`
  after verifying their items: `Emitter::heap_size` and `Emitter::storage_of`
  are used by the runtime sections; `INHERITED_CORE_DEPTH_LIMIT` stays as the
  documented public re-export without the stale allowance.
- Collapse the identical-branch conditional in `src/exhaust.rs` around the
  empty-constructor-submatrix message, keeping the exact message text. The
  nearby `UType::Var` branch intentionally has two guards that call the same
  helper; retain it and note the intentional `if_same_then_else` shape rather
  than merging unrelated semantic guards during hygiene.
- Merge the identical `spend`/`spend_name` helpers in `src/core.rs`; rendering
  budget accounting and output stay byte-identical.
- Make `emit_sign_bit32` delegate to `emit_sign_bit`; remove the unused `dl`
  parameter from `emit_cond_negate` and update its 16-bit callers. Emitted
  instructions and labels stay identical.
- Replace four bare production `unwrap` calls with invariant-naming `expect`:
  `infer.rs` match-body type, `lexer.rs` bump/scanner character reads, and
  `main.rs` build-artifact file name. Test-only unwraps are out of scope.
- Add `CoreError::internal` parallel to `EmitError::internal` and use it at the
  hand-written default-span internal-error sites. Positioned internal errors
  keep their spans and message text.
- Narrow `MonoCtx` to `pub(crate)`; no external consumer exists.

## Batch 1 — shared helpers and primitive identity

- **D1:** share the mono/closure identifier escape helper (`esc`) so both
  mangling consumers use one implementation and one documented rule.
- **D2:** add `core::peel_arrow` and replace the closure and emit copies. The
  error constructor, span and message remain the same through the existing
  `CoreError`/`EmitError` conversion.
- **D3:** share `core::type_node_ptr` in mono and delete mono's duplicate.
  Keep the cross-document note that this mirrors the `UType` analogue.
- **D4:** make primitive TypeIds `0..=11` single-source in `core`. Remove the
  triple hardcoding across the mono interner seed, `mono::prim_id` and
  `core::TypeIndex::id_of` while keeping entry order, fingerprints, mangles,
  IDs and all emitted output identical.
- **D7:** share the `finish_program` tail used by `typecheck_program` and
  `typecheck_combined` (resolve typed AST, retain the typer, assemble
  `TypedProgram`). Declaration checking and verification order do not change.
- **D8:** add one shared `on_worker` helper and one `WORKER_STACK_SIZE`
  constant. Use them from infer (two entry points), mono, closure, rc, emit
  and main. Preserve scoped 32 MiB stacks, return-value propagation and panic
  `resume_unwind` semantics. Place the shared definitions where frontend,
  middle-end, backend and CLI can use them without a back-end-imports-infer
  dependency.
- **D9:** add an insertion-ordered set helper for the `Vec + HashSet`
  collection pairs in `src/emit/mod.rs` `Needs` and update their collection
  sites. Preserve first-encounter order and deduplication exactly; keep the
  helper crate-private and avoid public-surface growth.
- Clippy carry-over (Reviewer Info-5): D8's `on_worker` keeps its
  `.expect(&format!(…))` spawn-failure message; the resulting
  `clippy::expect_fun_call` finding is a known interim warning deferred to
  Batch F2 — this stage adds no source-level Clippy cleanup.

## Batch 2 — emit/runtime split map

Split `src/emit/runtime.rs` into:

- `src/emit/runtime/mod.rs`
- `sections.rs`
- `startup.rs`
- `alloc.rs`
- `rcrt.rs`
- `syscalls.rs`
- `primitives.rs`
- `conv.rs`
- `eqord.rs`
- `arith.rs`
- `extern_wrapper.rs`

Use the reviewed section map from the code review. Child modules keep
`impl Emitter` privacy as needed. Move module headers and documentation with
their code. Re-export nothing unless an existing consumer requires it.

## Batch 3 — mono split map

Split `src/mono.rs` into `src/mono/{mod,mangle,env,instances,expr,pat,conv}.rs`.
Re-export public items only where existing consumers or tests require them.
Keep the module documentation, especially the monomorphization decisions and
stack-discipline contract, with the motion.

## Batch 4 — infer split map

Split `src/infer.rs` into
`src/infer/{mod,typed,decls,expr,pat,conv,generalize}.rs`. Use
`pub use typed::*` and the required re-exports so existing `ml8::infer::*`
test and consumer paths stay valid. The inference algorithm and diagnostic
order do not change.

## Batch 5 — closure + rc split maps

Split `src/closure.rs` into `closure/{mod,scan,stage,tx}.rs` and `src/rc.rs`
into `rc/{mod,walk,ctx,tx}.rs`. This is motion only. Preserve the pinned
closure/arity/tail-mark contracts and the RC ownership/destructor/equality
contracts, including their module-header documentation.

Batch 5 review notes (2026-12-19): accepted with one condition — the moved
module doc link is qualified as `crate::core::CoreProject::ClosureField`
(applied before commit; `cargo doc --no-deps` is back to the 13 pre-existing
warnings). The EOF trailing-newline normalization during the split is
harmless; the 13 pre-existing doc-link warnings are carried to Batch F2.

## Batch 6 — unify + types split maps

Split `src/unify.rs` into `unify/{mod,resolve,preds,render}.rs`. Split
`src/types.rs` into `types/mod.rs` plus `types/prelude.rs`, moving the
transcribed DESIGN-BRIEF §5 signature tables and environment/namespace setup
into the prelude module. Re-export the current paths so consumers and tests
remain unchanged.

Batch 6 review notes (2026-12-19): accepted. Seam map as delivered:
`unify/mod.rs` (Typer, union-find, constraints, `pub use render::RENDER_CAP`),
`unify/resolve.rs` (resolution + defaulting), `unify/preds.rs`
(equality-safe/ordered predicates), `unify/render.rs` (capped rendering);
`types/mod.rs` (UType/scheme/env representation) plus `types/prelude.rs`.
INFO-1: the transcribed DESIGN-BRIEF §5 signature tables and the
environment/namespace setup moved with the prelude section into
`types/prelude.rs` (`mod prelude` + `pub use prelude::*`, so the old
`types::*` paths stay valid); INFO-2: the defaulting walk (`Typer::default_walk`)
lives in `unify/resolve.rs` with the rest of the defaulting logic, not in
`mod.rs`. The 13 pre-existing doc-link warnings are carried to Batch F2.

## Batch F2 — Clippy cleanup and lint gate

Fix mechanical hand-written Clippy warnings individually; do not run
`clippy --fix`. Keep documented deliberate allowances only where the alternative
would hurt the pinned contract or readability. Suppress generated-parser
warnings at the module boundary or through exclusion, never by editing generated
`parser.rs`. Then gate `cargo clippy --all-targets -- -D warnings` and update
the toolchain/format/lint policy docs with the final state.

Known carry-overs from Stage A (Reviewer records): `on_worker` (`src/lib.rs`)
uses `.expect(&format!(…))` and trips `clippy::expect_fun_call`; the generated
parser emits Clippy warnings beyond the `#[allow]` blocks LALRPOP embeds
(measured: `type_complexity`, `vec_box`), so the suppression/exclusion must
cover those regions; and the Stage A low findings Low-1 (Deref) and Low-2
(visibility) remain open for this batch. Fix or suppress each individually.

Carry-overs from the Batch 4 review (optional cosmetics, deferred to this
batch): the triple blank line in `src/infer/pat.rs` and the module-seam
normalization (already recorded in the Reviewer record); the doc-link hygiene
scope also includes the 13 pre-existing rustdoc warnings (`cargo doc
--no-deps` on the lib measures 13).

### Batch F2 implementation record (2026-12-19, Reviewer-accepted)

**Clippy inventory and cleanup.** `cargo clippy --all-targets` measured 107
unique findings before this batch: 45 inside the generated `parser.rs`
(37 `vec_box`, 7 `type_complexity`, 1 rustc `unreachable_code`) and 62
hand-written/test findings (52 in `src/`, 10 in `tests/`; 27 distinct lint
codes — counting basis: distinct codes per finding group, 23 occurring among
the `src/` findings and 6 among the `tests/` findings, with overlap; the full
107-finding inventory including the generated parser spans 29 distinct
codes). Every hand-written finding was fixed individually — no
`clippy --fix`. The fixes are behavior-preserving by construction (mechanical
forms: `comment(&format!(…))` → `comment(format!(…))` ×15, range-contains
rewrites, guard-collapse into match arms with the `_ => {}` fallthrough
preserving the no-op, enumerate/manual-map/lifetime-elision/cast-removal
forms, doc rewraps that keep the rendered text identical).

**Generated-parser exclusion (module boundary, not editing).** `src/lib.rs`
now wraps `lalrpop_mod!` in a private `mod generated` carrying
`#[allow(clippy::all)]` (LALRPOP's embedded allow blocks do not cover
`vec_box`/`type_complexity`) and `#[cfg_attr(clippy, allow(unreachable_code))]`
— so the one known rustc warning stays visible in plain builds (the fresh-build
witness) while `cargo clippy --all-targets -- -D warnings` exits 0. The parser
module is re-exported at the crate root (`pub use generated::parser;`), so
every consumer path is unchanged; the grammar and generated file are untouched.

**Surviving allowances (narrow, each with an inline rationale):**
`frame.rs` `to_slot`/`to_ft`/`to_t` (`wrong_self_convention` ×3 — the `to_*`
names are the emitter's destination vocabulary and emission mutates state, so
`&mut self` is required); `buf.rs` `AsmBuf::new` (`new_without_default` —
public surface frozen, no `Default` consumer); `exhaust.rs` `UType::Var`
guard chain (`if_same_then_else` — the Batch 0 documented intentional shape:
two distinct coverage rules routing to one handler); `span.rs` `Lines::len`
(`len_without_is_empty` — `line_starts` always holds 0, so an `is_empty` would
be a constant false). Two pre-existing documented allowances were left
untouched (`rc/tx.rs` `too_many_arguments`, `frame.rs` `TailTarget::Record`
`dead_code`). The task's example `identity_op` finding does not exist anywhere
in the tree (grep-verified) — nothing to allow.

**Stage A carry-overs.** Low-1: `OrderedSet`'s `Deref`/`DerefMut` to the
backing `Vec` are REMOVED (they exposed `push`/`sort`/`dedup`, which would
desynchronise the `seen` view); an explicit `get` replaces the read path and
the type doc now states the encapsulation invariant. The three Deref-dependent
call sites were adapted: the two fixpoint worklist reads (`runtime/mod.rs`)
use `get(..).expect(loop bound)` under their existing `while fi < len`
conditions, and the IMPORT block (`emit/mod.rs`) collects through `iter()`
before `sort`/`dedup` on a local `Vec` (output identical). Low-2: the Stage A
core helpers `peel_arrow`, `primitive_types`, `primitive_id`, `type_node_ptr`
are narrowed to `pub(crate)` — zero consumers in `tests/`, `main.rs` or any
other external target (grep-verified; `esc` was already `pub(crate)`).
Optional Info: `MSG_OOM`/`MSG_DIV`/`MSG_SYS` and `SYS_NAMES` narrowed
`pub(crate)` → `pub(super)` (all consumers are inside `emit::runtime`); the
syscall-stub loop now iterates `SYS_NAMES` (the same table the EQU block is
generated from — 19 entries, identical output). The `pat.rs` triple blank line
is collapsed. The Batch 4 module-seam normalization needed no further change.

**rustdoc hygiene.** All 13 pre-existing `cargo doc --no-deps` warnings are
fixed: moved items qualified (`crate::core::DtorPlan[::Closure|::SpineLoop]`,
`crate::core::RcTables[::eq_plans]`, `crate::core::CoreFnAbi`,
`crate::core::TailMark::NonTail`), `CoreStatic::Str` corrected to its real
home `CoreStaticData::Str`, the `Assign` shorthand linked as
`[`Assign`](crate::core::CoreExpr::Assign)`, the pseudo-syntax `[Tuple]` in
`ast.rs` escaped, and the two public-doc→private-item links
(`push_children_rev`, `check_layout_ceilings`) de-linked to inline code (the
items stay crate-private; no public-surface growth). `cargo doc --no-deps`
now measures 0 warnings. One dead text fragment removed: the truncated
orphan doc line above `emit_tail` in `frame.rs` (present, cut mid-sentence,
since the M4 commit `6030389`; the live indirect-call docs at `frame.rs:118`
and `expr.rs:1000` cover the subject).

**Docs.** `docs/IMPLEMENTATION.md`: the lint policy now records the active
gate command, the module-boundary exclusion mechanism and the allowance
policy; the repository layout lists the current module directories.

## Do not refactor

Do not change, even while moving code:

- pinned contracts and module-header invariants;
- `tx` ownership logic;
- the six `UType` walks;
- the `namespace_signatures` body;
- existing walkers and their iterative/depth discipline;
- error enums beyond the explicitly authorized internal constructors;
- parser grammar or generated-parser policy;
- the public core/types/infer surface.

If a split or helper exposes a real defect or requires a contract change, stop
and report it to the Director/Reviewer rather than folding the fix into motion.

## Final report — structural/code-health campaign (2026-12-19)

The campaign delivered the planned structure with zero behavior change: the
seven single-file stages (`emit/runtime`, `mono`, `infer`, `closure`, `rc`,
`unify`, `types`) are module directories with their contract docs at the
module headers; the Stage A shared helpers (`esc`, `peel_arrow`,
`type_node_ptr`, primitive-id single-sourcing, `finish_program`, `on_worker` +
`WORKER_STACK_SIZE`, `OrderedSet`) are in place and now tightened; Batch F2
cleaned every Clippy finding, installed the lint gate and the rustdoc
standard, and closed the Stage A carry-overs. The v1 acceptance record in
`IMPLEMENTATION-PLAN.md` and the V2 roadmap in `V2-PLAN.md` are untouched.

**Structure.** `src/`: 55 `.rs` files / 26,214 LOC — 9 top-level files
(6,273 LOC: `lib`, `main`, `ast`, `core`, `exhaust`, `layout`, `lexer`,
`span`, `stdlib`) plus 8 module directories: `infer/` 7 files/2,588,
`types/` 2/1,097, `unify/` 4/1,179, `mono/` 7/3,075, `closure/` 4/1,812,
`rc/` 4/1,719, `emit/` 7/5,341, `emit/runtime/` 11/3,130. `tests/`: 9,905
LOC. The Batch F2 diff (committed with this record): 32 files, +344/−141.

**Gate summary (all re-witnessed on a fresh target after `rm -rf target`).**

| Gate | Result |
|---|---|
| `cargo test` | 358 passed / 0 failed (9 suites) |
| `cargo clippy --all-targets -- -D warnings` | exit 0 — ACTIVE gate |
| `cargo doc --no-deps` | 0 warnings (was 13 pre-existing) |
| Fresh-target LALRPOP regeneration | zero conflicts; exactly the one known generated rustc warning (`unreachable_code` in `parser.rs`); hand-written sources warning-free |
| Byte-identical output vs pre-F2 baseline | 131 programs (77 fixtures + 11 accept + 32 smoke + 11 stdlib) × 3 modes (typecheck/dump, `--ast`, `--emit-asm`) = 393 runs; stdout/stderr/exit codes identical, 0 diffs (baseline = `44d2fb1`, the pre-F2 tree; Batch 6 was motion-only and Reviewer-accepted) |
| Determinism | 40 representative programs × 2 emit runs — identical |
| `python3 tools/smoke.py` | 33/33 SMOKE PASS |
| `python3 tools/acceptance.py` | 15/15 ACCEPTANCE PASS |
| Stale emulators | 0 before and after the batteries |
| `git status` | intended files only (30 source/test + the two records) |

**Clippy/rustdoc disposition.** Pre-F2 inventory: 107 unique findings — 45
in the generated `parser.rs` (37 `vec_box`, 7 `type_complexity`, 1 rustc
`unreachable_code`) and 62 hand-written/test findings (52 `src/`, 10
`tests/`; 27 distinct lint codes — 23 among the `src/` findings plus 6 among
the `tests/` findings, with overlap; 29 across all 107 including the
generated parser). All 62 were resolved: 56 fixed individually
(behavior-preserving mechanical forms) and 6 kept as narrow justified
allowances (3× `wrong_self_convention` on the emitter's `to_*` destination
vocabulary, `AsmBuf::new` `new_without_default`, the Batch 0 documented
`if_same_then_else` coverage guards in `exhaust.rs`, `Lines::len`
`len_without_is_empty`). The generated file is excluded at the module
boundary (`mod generated`: `#[allow(clippy::all)]` +
`#[cfg_attr(clippy, allow(unreachable_code))]`), never by editing it; the
plain-build witness keeps its one known warning by design. The task-listed
example `identity_op` finding does not exist in the tree (grep-verified).
All 13 rustdoc warnings were fixed (qualified moved-item links, one corrected
variant path `CoreStaticData::Str`, escaped pseudo-syntax brackets, two
private-item links de-linked to inline code); one dead truncated doc fragment
from M4 was removed.

**Remaining out-of-scope items (deliberately not done).** Renaming the
`to_*` emitter vocabulary (allowance chosen and recorded instead); adding
`Lines::is_empty` (constant false) or `AsmBuf: Default` (public-surface
freeze); anything inside the generated parser or the grammar; the v1/V2
roadmap items; the meta-repo submodule pointer (untouched per house rule).
Batch F2 is Reviewer-accepted 2026-12-19 via targeted re-verification (conditional on
these record-only corrections) and is committed inside `ml8` with this record.

## Amendments

- **D8 public-surface removal (authorized; Reviewer-accepted, Stage A):** the
  public `infer::TYPECHECK_STACK_SIZE` and `emit::EMIT_STACK_SIZE` constants
  were removed and consolidated into `WORKER_STACK_SIZE` (shared `on_worker`,
  `src/lib.rs`); zero in-tree consumers remained at removal. This is the only
  authorized public-surface *removal*. The authorized public-surface changes are otherwise
  the recorded visibility tightenings, each shrinking the surface: Batch 0's `MonoCtx` →
  `pub(crate)` (planned in the Batch 0 list; no external consumer), F2 Stage A Low-2
  tightening of `peel_arrow`, `primitive_types`, `primitive_id` and `type_node_ptr` to
  `pub(crate)`, and the F2 narrowing of `MSG_OOM`/`MSG_DIV`/`MSG_SYS` + `SYS_NAMES` from
  `pub(crate)` → `pub(super)` (all recorded in the Batch F2 implementation record). The
  public core/types/infer surface stays protected as listed under "Do not refactor".

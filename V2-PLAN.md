# V2 PLAN — ml8

**Status:** planning document — not implementation authorisation. No code work starts from this file alone; per-milestone Director adoption and
independent Reviewer sign-off govern, exactly as in v1.

**Authority.** `DESIGN-BRIEF.md` remains the design authority: where this plan and the brief disagree on design, the brief wins and the Director
arbitrates (the v1 rule, carried). Once the Director adopts this plan it is the staging authority for v2, in the sense `IMPLEMENTATION-PLAN.md` staged
v1.

**Basis — the accepted v1 PoC.** M0–M7 are done and accepted at emulator scope (records: `IMPLEMENTATION-PLAN.md`; durable emulator evidence:
`tests/EVIDENCE.md`; live acceptance map: `tests/README.md` — 358 cargo tests, 33 smoke runs, 15 acceptance runs at M7; historical figures,
re-verified at V2-0, never assumed). The v1 manual board spot-check (`tests/BOARD.md`) is **PENDING user/hardware execution**: its filled checklist
must return with no P0 divergence before or at v2 start (V2-0); any emulator↔board divergence is P0 and there is no emulator substitute. The M7 §F "v2
leftovers" list is the raw material for §3 below; its "exceptions stance" and "floats" items are **superseded** by the confirmed decisions in §1.

## 1. Confirmed decisions (user-confirmed 2026-12-19 — authoritative)

-  **Exceptions: never.** ml8 will never have exceptions. This is a permanent stance, not a revisit-later item: error handling remains
  `option`/`result` (and `sys_error` at the syscall boundary). The former "return to the user if the exceptions stance changes" escalation trigger is
  removed from `DESIGN-BRIEF.md` §10; its §2 non-goals and §8 now state the permanent stance.
-  **Floats: deferred beyond v2.** Floating point is not a v2 goal and no work is scheduled; it may be reconsidered later as a separate owner
  decision. `DESIGN-BRIEF.md` §2 non-goal wording is reconciled to "deferred beyond v2".

## 2. Goal and non-goals

**v2 theme — a usable application language on HC800.** v1 proved the pipeline end-to-end; v2 makes the language practical for real applications
without touching what made v1 correct. Preserved throughout: correctness-first priority over performance (D-9 — correctness, then performance; compile
time is not a criterion); explicit integer widths, no implicit conversions; unboxed monomorphization; the RC memory model (cycle-free until the V2-3
gate rules otherwise); canonical, readable, self-contained ASMotor output; emulator verification with board spot-checks at milestones.

**Non-goals (v2).**

- Exceptions — **never** (§1). Not a candidate, not scheduled, not revisitable.
- Floats — **deferred beyond v2** (§1). No work scheduled.
- Unchanged v1 exclusions that stay out: inline assembly; user-defined operators or precedence; implicit conversions; higher-rank polymorphism.
-  Not committed here (owner scheduling decisions): functor/signature machinery — the brief calls modules/functors/signatures "essential in v2"; this
  plan commits the modules half only; bare top-level `open` (initially: qualified access and expression-scoped local open only).
-  **Unscheduled ideas — separated, not promised, no design work implied:** ISR entry into client code (allocator/worklist protection first — brief
  §3.3/§7); library packaging/tooling beyond what exists; addressing beyond the small model; anything float-related.

## 3. Work streams (design notes and dependencies)

### 3.1 Modules and namespace evolution — committed (explicit v1→v2 commitment)

The brief already records the v2 convention (§4): capitalised module names (`I8`, `U8`, `List`); qualified access `Module.name`; local open
`Module.(expr)` exposing names only within that expression; no bare top-level `open` initially; per-width conversion modules (`I8.to_i16 : i8 -> i16`,
`I8.of_i16 : i16 -> i8`; likewise every width pair and `Char`).

Design notes:

-  The conversion modules replace or sit alongside the 30 flat v1 pairs plus `char_to_u8`/`u8_to_char` — the migration/compat policy (deprecated
  aliases vs removal) is an **owner decision** (language surface).
- Private helpers/exports: generalise the stdlib's existing convention (`_`-prefixed, file-local, not exported — M5 record) to user modules.
-  Namespacing of types/constructors: v1 constructor/type names are globally unique with prelude constructors in initial scope; qualification rules
  under user modules are an open question (§5) — fixture-first, Reviewer-arbitrated against the brief (the v1 precedent).
-  The 12 compiler-provided namespaces (`List`…`Sys`, lowercase `raw`): rebuilt as user modules or kept builtin targets is an open question; `raw`
  stays the unchecked boundary either way (brief §3.4).
-  Diagnostic/layout interactions: the grammar must stay LALRPOP-conflict-free (fresh-build zero conflicts is the standing gate; the one known warning
  is in generated `parser.rs`); the layout pass, arm-column rules and the ≤ 256 nesting budget are unchanged; `Module.(expr)` composes with the
  existing parenthesis-suspension rule.
- Dependency: none hard — first stream, because name resolution and mangling touch everything downstream (emit labels, stdlib loading).

### 3.2 Local ergonomics and declarations — committed (candidates gated separately)

-  **Local `let rec … and …`** (v1: top-level only — brief §3.2/§4): function-only groups, monomorphic within the group and mutually in scope,
  polymorphic recursion still rejected; frame accounting must respect the `PICK`/`STOW` 0..127 DE-ring budget (the *frame too large* diagnostic
  carries — never a wrapped index).
- **Type aliases** (`type alias = t`) — v1 has none (§4).
- **Multi-line type declarations** (v1: single-line — §4): continuation rules settled by the normative layout discipline first (spike-gate precedent).
-  **Stdlib source style cleanup:** the `let … in` → F# layout-block rewrite (Director-deferred since M5/M6; recorded in `docs/IMPLEMENTATION.md`
  limitations) plus internal housekeeping. Behaviour-preserving: signature verification, full batteries and audited golden diffs gate it.
-  **Candidates — NOT committed; each needs its own design note and owner go before any schedule:** records; or-patterns; guards. They ride V2-6 only
  if promoted.

### 3.3 Local mutability and `ref` — committed feature, MANDATORY design gate first

v1 mutability is top-level `let mutable g` globals plus `bytes`; locals are immutable and the heap is immutable, so **cycles are impossible** (brief
§3.3). Local mutable variables / `ref` make RC cycles possible: a cyclic graph's blocks never reach rc = 0, so pure refcounting leaks them (it does
not corrupt — the worklist drain stays non-recursive); brief §7 already says "future `ref` can create RC cycles; revisit before it lands".

**Gate — no code work until an accepted ADR.** Strategy options to analyse, with correctness and memory-budget arguments: (1) cycle collection / trial
deletion (cost: runtime complexity, determinism, interaction with the per-family worklist protocol); (2) static acyclicity / ownership restrictions
(e.g. refs may not capture or store values that could reach the cell — decidability and usability cost); (3) documented leak policy (cycles leak by
construction; program discipline, optionally a leak-detection debug hook).

The analysis must cover the destructor worklist, the M5.2 borrow discipline for non-consuming callees, and the unchanged non-reentrant allocator
posture. The v1 "immutable heap / no cycles" contract (brief §3.3/§7; a §10 preserved invariant) is revisited with tests and changes only through the
accepted ADR.

### 3.4 Data structures and stdlib — committed

Generic indexed arrays; non-`u8` buffers; sorting; hashing/`Map`/`Set`; printf-style formatting (M7 §F leftovers; brief §2/§5 v1 exclusions). Design
around the HC800 realities, not around a big machine:

-  64 KiB small-model address space: the 16 KiB CODE home pool (the v1 systems criterion ships as TWO programs because a combined image exceeds it at
  every heap — `tests/README.md`; a Harvard `-c hc8sh` link would admit one but is a Director decision, not assumed), the 48 KiB shared DATA_S/BSS_S
  pool for globals/statics/heap, default 32 KiB heap (`--heap` ≤ 65,535).
- Content ceilings: 65,533 representable / 65,531 allocatable payload; u16 lengths/indices; deterministic OOM trap.
-  Monomorphization bloat control is the existing mechanism (instance sharing + emit-time reachability); every new generic family gets a CODE-window
  growth check against the 16 KiB pool.
-  Typed API first: `option`/`result` at every fallible edge, `sys_error` mapping unchanged. Stdlib stays ml8 source; the closed `__ml8_*` primitive
  set (10 today, signature-verified) is extended only as needed, each extension carrying the M5.2 borrow/consume discipline.
-  Tests: boundary sizes under configured heaps keeping the format-ceiling vs allocatable discipline (M5 task 3), churn probes on the recorded
  fragmentation families, exact-output harness runs.

### 3.5 Codegen and runtime performance — committed, correctness-gated

-  **Allocator adjacency coalescing** — retires the no-coalescing fragmentation-growth family quantified in `tests/README.md`: the reversed-order
  mixed-size family OOMs within ~10 iterations, Dir-shaped churn grows gradually (20 listings @ 8192 OOM'd at count-46 where 10 pass), while the
  periodic and decreasing-order families are first-fit fixed points. Byte-granular free list and overflow-safe arithmetic stay; the phase-2b free-list
  length/integrity walk (`heap_reuse.ml8`) extends as the witness; the growth families become acceptance targets (they must complete where they
  previously OOM'd).
-  **Peephole optimisation beyond effect-table-driven selection** — every rule uses the true clobber/flag effect table (`MACHINE-v2.md`,
  `ai-docs/REFERENCE.md`), never prototype assumptions (brief §9.2 prior art: push/pop elimination, `jal (hl)` folding — a starting point, not a
  licence); the `lint_ft_clobbers` class lint stays the standing guard; each pass behind a kill switch with byte-exact-or-audited diffs and
  golden/determinism gates.
-  **Direct `SYS n` specialisation** for constant syscall numbers (brief §3.4 already notes it) — removes the 19-entry dispatch hop where `n` is a
  compile-time constant; invalid-syscall trap semantics stay for non-constant paths.
-  **Measurement gates:** benchmarks recorded on the emulator and, where milestone-relevant, the board; D-9 ordering per unit — nothing ships that
  trades correctness or unmeasured precision for speed.

### 3.6 Firmware/tooling/environment follow-ups — outside ml8 core (scheduling is the owner's)

-  Kernel-side directory anomalies (SUBDIR skipped / attr `$10`, path components ignored, empty-dir quirk untestable) — hc800 firmware repo; ml8
  behaviour unchanged until then (M5 record).
- The 8-char NP-stem staging anomaly (kernel `Error 03`) — firmware/staging side; the ≤ 7-char stem rule stands meanwhile.
-  ASMotor reserved-word extern names — the rule is already documented (`docs/IMPLEMENTATION.md` limitations); a compiler-side diagnostic or mangling
  is a language-surface change = Director decision; an asmotor-side doc touch is optional.
-  Client-bank debugger tooling gap (no client-bank breakpoints; `mem` reads of client banks return FF) — emulator repo; would retire the
  asm-patched-walker workaround for future bring-up and P0-class investigations.
-  Board spot-check / hardware timing — closes the v1 manual gate (V2-0) and continues per milestone; SD timing is only meaningful on hardware (the
  emulator never-busy caveat; `SDCARD.md` Resolution facts). No emulator substitute.

## 4. Staged milestones

Governance carried from v1: Director owns decisions, scope and reporting; the Builder implements exactly what a milestone says; the Reviewer
independently reviews before acceptance; Builder work is never self-approved. **Accepted state is committed inside the ml8 submodule per the standing
rule** (meta pointers untouched; no push unless instructed). Shared verification template for every milestone: M1-style unit/integration tests; golden
emitted-asm where output shape matters; the exact-output emulator harness (`tools/smoke.py` / `tools/acceptance.py` pattern — exact console lines,
exact UART bytes for traps, fresh `Ready.`); board spot-check where milestone-relevant (language and runtime changes qualify); determinism sweep;
independent Reviewer sign-off; commit-after-acceptance.

| ID | Milestone | Depends on |
|----|-----------|------------|
| V2-0 | Prerequisites: board close + baseline + owner confirmations | — |
| V2-1 | Modules + conversion modules (+ migration policy) | V2-0 |
| V2-2 | Local recursion + ergonomics + stdlib style cleanup | V2-1 |
| V2-3 | `ref`/local mutability — ADR gate, then implementation | ADR analysis may run during V2-1/V2-2; code only after the gate |
| V2-4 | Data structures + stdlib growth | V2-1 (API shape); content may start earlier |
| V2-5 | Codegen/runtime performance (coalescing, peepholes, SYS) | independent of V2-1..V2-4 except the V2-3 runtime overlap |
| V2-6 | Gated candidates (records / or-patterns / guards) — only if promoted | owner promotion + design note |
| V2-7 | Integration, docs, board package, final report | all landed milestones |

Windows are ordering/overlap guidance, not a calendar (v1 shipped M0–M7 across 2026-12-17..19 with hotfix rounds — F-1/F-2/F-3/MAJOR-1 precedent:
defects ride as witnessed hotfix milestones, never silently folded).

-  **V2-0 — prerequisites and board close.** Deliverables: the filled `tests/BOARD.md` checklist recorded with no P0 divergence (the M7 closure
  condition); baseline re-verification on the v2 starting tree (cargo test, smoke, acceptance green — M7 figures are the reference); owner
  confirmations recorded: flat-conversion migration direction, V2-3 gate staffing, candidate posture. Gate: board evidence returned to the Director;
  batteries green. Risk/fallback: hardware unavailable → emulator-verifiable v2 work may proceed under an explicit Director waiver, the board gate
  stays open, and no hardware-dependent claim is made.
-  **V2-1 — modules + conversions.** Deliverables: user-defined modules (capital names, qualified access, local `Module.(expr)` open, no bare
  top-level open); per-width conversion modules for every width pair + `Char`; private/export rules; the migration policy from V2-0 implemented;
  positioned diagnostics for scoping/qualification errors. Gates: template + resolution/qualification negatives (shadowing, local-open leakage outside
  the expression, unknown module members), fresh-build zero-conflict grammar, golden emits, one module-using program on the board (language change ⇒
  board-relevant). Risk/fallback: constructor-qualification ambiguity → fixture-first + Reviewer arbitration against the brief; grammar conflicts →
  M1-style timeboxed spike, escalate — never a silent parser switch.
-  **V2-2 — local recursion + ergonomics.** Deliverables: local `let rec … and …`; type aliases; multi-line type declarations; stdlib `let … in` →
  layout-block cleanup + internal housekeeping. Gates: template + frame-budget witnesses for local rec (DE-ring interaction; *frame too large*
  carries), stdlib cleanup gated by signature verification + full batteries + audited golden diffs (behaviour-preserving). Risk/fallback: multi-line
  layout ambiguity → normative rules first, spike gate; the local-rec polymorphism envelope stays "monomorphic within group" unless the owner decides
  otherwise.
-  **V2-3 — `ref` / local mutability.** Gate first: the §3.3 ADR (cycle strategy + correctness/memory-budget analysis) accepted by Director/owner with
  independent Reviewer review — that acceptance is itself a milestone gate. Then: local mutable variables / `ref` per the ADR; RC-pass,
  destructor/worklist and raw-discipline interactions; cycle-shape witnesses (leak or collection per ADR); memory-budget probes on the recorded churn
  families; the brief's cycle-free contract updated only through the ADR. Hard stop: no implementation code before the accepted ADR. Risk/fallback:
  trial deletion proving too complex under the determinism/readability goals → static-restriction or documented-leak outcomes are legitimate, recorded
  dispositions.
-  **V2-4 — data structures + stdlib.** Deliverables: generic indexed arrays; non-`u8` buffers; sorting; hash/`Map`/`Set`; printf-style formatting —
  API shape settled in a design note first (element-width coverage, index type, the formatting-surface question in §5). Gates: template + typed-API
  review; boundary/ceiling tests keeping the format-vs-allocatable discipline; churn probes; CODE-window growth check per generic family; one board
  spot-check. Risk/fallback: bloat past the 16 KiB CODE window → API narrowing / instance-discipline review before any link-model change (the
  `-c hc8sh` question stays a Director decision); ceilings → documented limits, OOM trap preserved.
-  **V2-5 — codegen/runtime performance.** Three independent units, each kill-switched and individually certified: (a) allocator adjacency coalescing
  (growth families become pass targets; the free-list integrity walk extends); (b) peephole rules under the effect-table discipline (lint stays green;
  byte-exact-or-audited diffs); (c) direct `SYS n` specialisation for constant syscall numbers. Gates: template + benchmark measurements recorded
  (emulator; board where relevant) + a D-9 statement per unit + the house acceptance-policy shape (no unexplained grower ships default-on).
  Risk/fallback: an unsound peephole → structural witnesses of the M5/M6.1 class (reload-before-compare discipline); allocator regressions → the
  length/integrity walk catches them; any unit may be demoted to opt-in rather than block the stream.
-  **V2-6 — gated candidates.** Records / or-patterns / guards — and only those the owner promoted after a design note. No default work; each
  promotion gets its own brief delta and milestone-shaped gates. If nothing is promoted, V2-6 collapses and V2-7 follows the last landed stream.
-  **V2-7 — integration, docs, board, final.** Full battery re-run on the v2 tree; docs reconciled for whatever surface actually landed (README stays
  free of design detail; `docs/IMPLEMENTATION.md`, the brief's revision lines and this plan's status updated accordingly); the board package extended
  with v2-feature programs under the same `tests/BOARD.md` discipline (same NPs, hashes, exact expected lines, P0 divergence rule); final report to
  Director → Reviewer sign-off; commit-after-acceptance.

## 5. Risks and open questions

**Owner decisions needed (not engineering-owned):**

- Flat-conversion migration policy (deprecated aliases vs removal) — language surface; rides V2-0.
-  Constructor/type qualification rules under user modules, and whether the initial-scope prelude changes — proposal from engineering, ratification
  owner.
- The V2-3 cycle strategy (choice among the ADR options) — a memory-model contract change.
-  Candidate promotions (records / or-patterns / guards); functor/signature scheduling; the Harvard-link (`-c hc8sh`) question if a combined image is
  ever required.
- Cross-repo follow-up scheduling (kernel directory anomalies, emulator debugger gap, asmotor doc touch) — different repos; owner/Director call.

**Engineering-owned (propose, build, Reviewer-review — no owner pre-approval):**

-  Name-resolution mechanics, local-open scoping, grammar/layout encoding (zero-conflict discipline), diagnostic wording; alias and multi-line-type
  parsing rules; local-rec frame accounting; the coalescing algorithm; the peephole rule set under the effect table; SYS-specialisation emission;
  array/buffer representations within the ceilings; primitive-set extensions (each signature-verified, borrow-disciplined).

**Open questions recorded here, resolved in-milestone:**

- Do user-module constructors qualify (`M.Ctor`)? Does anything about the initial-scope prelude change?
- Compiler-provided namespaces: rebuilt as user modules or kept builtin?
- Local `let rec` polymorphism envelope beyond "monomorphic within group"?
- Array element-width coverage and index type (u16 per the v1 convention).
-  Formatting surface: printf-style format strings vs typed printer combinators (brief §5 excludes a "formatting DSL"; the M7 leftover names
  printf-style — settle in the V2-4 design note).
-  Scope/effort realism: each committed stream here is comparable to a full v1 milestone or more; staging plus Reviewer-gated iteration is the
  commitment device, and the hotfix-milestone precedent covers defects found mid-stream.

## 6. Out of scope / never / deferred (consolidated)

- **Never:** exceptions (§1). Not deferred, not a candidate, not revisitable — a permanent stance recorded in `DESIGN-BRIEF.md` §2/§8/§10.
- **Deferred beyond v2:** floats (§1). No work scheduled; reconsideration is a future owner decision.
-  **Remain out, unchanged from v1:** inline assembly; user-defined operators or precedence; implicit conversions; higher-rank polymorphism; bare
  top-level `open` (initially); functors/signatures (not committed by this plan); replacing RC with a tracing GC (RC stays the model unless the V2-3
  ADR rules otherwise).
-  **Unscheduled ideas (§2 list):** ISR entry into client code; library packaging/tooling; addressing beyond the small model; anything float-related.
  None carries design work or a schedule.

---

*References: `DESIGN-BRIEF.md` (design authority; §2 non-goals, §4 module convention, §7 ref/cycles), `IMPLEMENTATION-PLAN.md` (v1 records; M7 §F
leftovers), `tests/README.md` (acceptance map; fragmentation quantification; the 16 KiB CODE window), `tests/EVIDENCE.md` (M7 emulator evidence),
`tests/BOARD.md` (the pending board gate), `docs/IMPLEMENTATION.md` (implementation record; v1 limitations).*
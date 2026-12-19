# Implementation details

This document collects everything below the ml8 surface — the compiler
architecture, internal ABI and emitted runtime, CLI reference, developer
prerequisites, test harnesses and verification records, repository layout,
v1 limitations, the design/plan records and the development workflow. The
project introduction and language overview live in the top-level
[README.md](../README.md).

## Compiler architecture

The compiler is a single Rust binary (`cargo build` → `target/debug/ml8`;
Rust edition 2021). Pipeline: hand-written lexer + F#-style layout pass →
LALRPOP-generated parser → name resolution + HM type checking with
exhaustiveness → typed Core → monomorphization (to unboxed per-type layouts)
→ closure conversion/arity analysis → RC ownership pass → destination-class
emitter → readable self-contained ASMotor source (runtime included).

The parser generator LALRPOP 0.23.2 is pinned in `Cargo.lock`; the grammar
must stay conflict-free — a fresh build that regenerates `parser.rs` must
report zero conflicts, and the one known build warning lives inside the
generated `parser.rs` (hand-written sources build warning-free).

## Internal ABI and emitted runtime

Calling convention: ml8's own internal ABI (DE register-stack frames, O(1)
tail calls); the standard RC800 ABI appears only at extern wrappers and
hand-written syscall/runtime stubs.

The emitted `.rc8` is self-contained: it defines its own EQU constants, no
firmware `INCLUDE`, and carries the whole runtime (startup, allocator, RC
primitives, trap handler, syscall stubs).

## CLI reference

```
ml8 <file.ml8>                          parse + typecheck; print the AST dump and inferred types
ml8 --ast <file.ml8>                    parse only; print the AST dump (golden regeneration)
ml8 --emit-asm <file.ml8> [-o <out.rc8>] [--heap <n>]
                                        full compile to monomorphic ASMotor source
ml8 build <file.ml8> [-o <out.np>] [--heap <n>] [--map <file>] [--keep-asm]
        [extra.asm|extra.obj ...]       full chain to a linked program image (motorrc8 + xlink)
```

- Exit codes: 0 success; 1 a positioned compile diagnostic
  (`path:line:col:` on stderr); 2 usage/IO/external-tool failure.
- `ml8 build` compiles (stdlib automatic), assembles with `motorrc8` and
  links with `xlink -chc8s -fhc800 -sEntry -m <map>`; default output
  `<stem>.np` in the current directory, default heap 32768 bytes (`--heap`
  above 65,535 is a compile diagnostic). Extra hand-written `.asm`/`.obj`
  files are assembled and linked alongside — the extern boundary. Tool paths
  override with `ML8_MOTOR` / `ML8_XLINK`.

## Prerequisites

- Rust/Cargo to build the compiler.
- ASMotor installed so `motorrc8` and `xlink` are on `PATH`
  (`cd asmotor && just install`) — needed by `ml8 build` and the harnesses'
  assemble/link checks.
- For the emulator batteries (`tools/smoke.py`, `tools/acceptance.py`): the
  built HC800 emulator (`emulator/_build/default/hc800emulator.exe`),
  firmware `_image_/{boot,kernel}.bin`, `hc800/data/font.bin`, the disk
  template `sdcc/support/regression/ports/rc8/disk-base.img.xz`, and
  `mcopy`/`mdir` (mtools). Env overrides: `HC800_EMULATOR`, `HC800_FW`,
  `HC800_FONT`, `HC800_DISK`, `ML8_BIN`.

## Toolchain, formatting and lint policy

The tested toolchain is `rustc`/`cargo` 1.100.1, `rustfmt` 1.11.0 and Clippy
0.1.100. `rust-toolchain.toml` pins channel 1.100.1 with the `rustfmt` and
`clippy` components; on a local Arch system without rustup the system rustc
honored by Cargo is the pinned version.

Formatting is hand-maintained in this repository. Do not run `cargo fmt` over
existing files: measured with `cargo fmt --all -- --check`, the compact enum
and pipeline style would be rewritten across 28 files (22 under `src/`, 6 test
files), producing a review-hostile diff with no semantic benefit. Match the
surrounding compact style instead.

Clippy policy (gate **active** since Batch F2, 2026-12-19): the project
enforces `cargo clippy --all-targets -- -D warnings` (exit 0). Hand-written
sources and tests are the gate surface; the mechanical findings were cleaned
individually (never `clippy --fix`), and the surviving `#[allow]` attributes
are narrow and each carries an inline rationale. The complete surviving
inventory (8 item-level allows): `wrong_self_convention` ×3 in `emit/frame.rs`
(`to_slot`/`to_ft`/`to_t` — the emitter's destination vocabulary; emission
mutates state, so `&mut self` is required); `new_without_default` on
`AsmBuf::new` (`emit/buf.rs` — public surface frozen, no `Default` consumer);
`if_same_then_else` on the `UType::Var` coverage guards (`exhaust.rs` — the
Batch 0 documented intentional shape); `len_without_is_empty` on `Lines::len`
(`span.rs` — `line_starts` always holds 0, so an `is_empty` would be a
constant false); and the two pre-existing allowances, left untouched:
`too_many_arguments` on `tx_let_fresh_spine` (`rc/tx.rs` — the fire path
rebuilds the Let node from its transformed pieces; every parameter is one
distinct piece of that node or of the recursion context) and `dead_code` on
`TailTarget::Record` (`emit/frame.rs` — the payload is documentation-only and
never read). The LALRPOP-generated `parser.rs` is excluded at the
module boundary — never by editing generated code: `src/lib.rs` wraps
`lalrpop_mod!` in a private module allowing `clippy::all` (LALRPOP's embedded
allow blocks do not cover every generated shape; measured: `vec_box`,
`type_complexity`), and the one known rustc warning in the generated file
(`unreachable_code` — LALRPOP's `map_err` shape) stays visible in plain rustc
builds and is silenced only under Clippy
(`#[cfg_attr(clippy, allow(unreachable_code))]`). Rustdoc is held to the same
standard: `cargo doc --no-deps` is warning-free. The staging and disposition
record is [REFACTOR-PLAN.md](../REFACTOR-PLAN.md).

## Tests and evidence

```sh
cd ml8
cargo test                  # 358 tests — unit + golden + negative + CLI suites
python3 tools/smoke.py      # 33-run M2–M5 witness battery (real kernel/emulator)
python3 tools/acceptance.py # 15-run §6 acceptance battery
```

Every battery run asserts exact expected console output (and exact UART bytes
for traps) plus a fresh `Ready.` prompt after `SYS KExit`. The durable record
— commands, provenance, exact outputs, artifact hashes — is
[tests/EVIDENCE.md](../tests/EVIDENCE.md); the live acceptance map (every
DESIGN-BRIEF §6 criterion → witnesses) is
[tests/README.md](../tests/README.md); the board spot-check package and
checklist are [tests/BOARD.md](../tests/BOARD.md). Every milestone was
independently reviewed before acceptance (Reviewer sign-off); the records are
in [IMPLEMENTATION-PLAN.md](../IMPLEMENTATION-PLAN.md).

## Repository layout

- `src/` — compiler pipeline; since the structural refactor every multi-file
  stage is a module directory keeping its contract docs at the module header:
  frontend `lexer.rs`/`layout.rs`/`parser.lalrpop` (generated by `build.rs`)/
  `ast.rs`/`span.rs`; checking `exhaust.rs` + `infer/` (`mod`, `typed`,
  `decls`, `expr`, `pat`, `conv`, `generalize`) with `types/` (`mod`,
  `prelude`) and `unify/` (`mod`, `resolve`, `preds`, `render`); middle end
  `core.rs`, `mono/` (`mod`, `mangle`, `env`, `instances`, `expr`, `pat`,
  `conv`), `closure/` (`mod`, `scan`, `stage`, `tx`), `rc/` (`mod`, `walk`,
  `ctx`, `tx`); backend `emit/` (`mod`, `buf`, `expr`, `frame`, `layout`,
  `ops`, `plans`) with `emit/runtime/` (11 child modules: `sections`,
  `startup`, `alloc`, `rcrt`, `syscalls`, `primitives`, `conv`, `eqord`,
  `arith`, `extern_wrapper`, `mod`); plus `stdlib.rs` (stdlib loading and
  signature verification) and the `lib.rs`/`main.rs` root and CLI.
- `stdlib/` — the standard library, written in ml8 (`Char`, `Option`,
  `Result`, `List`, `Bytes`, `String`, `Print`, `Debug`, `Sys`, `File`,
  `Dir`).
- `tests/` — Rust suites (`frontend`, `typecheck`, `core`, `emit`, `stdlib`,
  `build`), `fixtures/` (positive/negative corpora), `golden/`, `accept/`
  (acceptance programs + the extern stub), and the `README.md` /
  `EVIDENCE.md` / `BOARD.md` records.
- `tools/` — `harness.py` (shared emulator harness), `smoke.py` + `smoke/`
  (witness battery sources), `acceptance.py` (acceptance battery),
  `dbg_run.py` (single-program debug companion), `probes/` (investigation
  corpus, provenance in `probes/README.md`).
- `docs/` — [LANGUAGE.md](LANGUAGE.md), the user-facing language guide
  (with the complete example in [examples/shapes.ml8](examples/shapes.ml8)),
  and this implementation record.
- At the repository root: `DESIGN-BRIEF.md` and `IMPLEMENTATION-PLAN.md` —
  the design and staging records.

## Considerations and limitations (v1)

- **Allocator/memory**: bump pointer + first-fit free list with splitting,
  no coalescing — fragmentation grows under some churn patterns (quantified
  in [tests/README.md](../tests/README.md)). Heap default 32 KiB,
  configurable with `--heap <bytes>`; the heap shares the small-model 48 KiB
  `DATA_S`/`BSS_S` pool with globals and static data, so the largest
  allocatable block depends on both. Content ceilings: 65,533 bytes
  representable (format bound), 65,531 allocatable payload.
- **Recursion depth**: the DE ring is ~255 cells deep; non-tail recursion is
  bounded by it and overflow is left to the kernel's hard error (not checked
  by the runtime). Tail calls are zero-drift, so tail loops are unbounded.
- **Optimization**: instruction selection is driven by the true
  clobber/flag effect table; there is no peephole optimizer beyond that.
- **Extern boundary**: extern types are scalar-only and wrapped onto the
  standard RC800 ABI; an extern name must be a valid, non-reserved ASMotor
  identifier matching the hand-written routine's exported symbol (the
  compiler does not diagnose or mangle names).
- **`raw`** is the unchecked systems boundary: `raw.addr_of` returns a borrow
  — the caller must keep the buffer alive while using the address.
- **Surface limits**: `let rec … and …` is top-level only; type declarations
  are single-line. The stdlib sources are written in the explicit `let … in`
  style although layout blocks are the preferred surface (a rewrite is
  deferred).
- Effectful polymorphic top-level initializers are not a guaranteed feature —
  instances are monomorphized per concrete type
  ([DESIGN-BRIEF.md](../DESIGN-BRIEF.md) §3.5).
- Kernel-side directory anomalies (SUBDIR entries skipped / attr `$10`, path
  components ignored) are recorded as firmware follow-ups outside ml8.
- Deferred to v2: allocator coalescing, user modules/local `open`, `ref` and
  local mutable variables, sort/formatting/hash/`Map`/`Set`, direct-`SYS`
  specialisation, peephole optimisation.

## Design and plan records

- [DESIGN-BRIEF.md](../DESIGN-BRIEF.md) — the normative design record:
  language surface (§4), semantics/ABI/memory/systems (§3), the full stdlib
  API (§5) and the acceptance criteria (§6). Where the plan and the brief
  disagree on design, the brief wins and the Director arbitrates.
- [IMPLEMENTATION-PLAN.md](../IMPLEMENTATION-PLAN.md) — staging and
  governance: the milestone table (M0–M7 plus the hotfix milestones M5.1 and
  M6.1 and the F-3 investigation), the milestone acceptance records, the
  defect history (F-1, F-2, F-3, MAJOR-1 — each recorded, fixed and
  re-reviewed) and the commit history.
- [REFACTOR-PLAN.md](../REFACTOR-PLAN.md) — the structural/code-health
  refactor campaign: batch order, per-batch scope and module-split maps,
  behavior-preserving non-negotiables, verification gates and the do-not-refactor
  list. This is staging for the refactor only; it does not replace the design
  brief or milestone record.
- [V2-PLAN.md](../V2-PLAN.md) — the v2 roadmap: staged milestones after the
  accepted v1 PoC (board-gate close, modules/conversions, local recursion,
  the `ref` cycle-strategy gate, data structures, codegen performance), the
  user-confirmed permanent decisions (exceptions never; floats deferred
  beyond v2), committed streams vs gated candidates, and the open questions.
- Test records: [tests/EVIDENCE.md](../tests/EVIDENCE.md) (durable emulator
  evidence — commands, provenance, exact outputs, artifact hashes),
  [tests/README.md](../tests/README.md) (the live acceptance map: every
  DESIGN-BRIEF §6 criterion → witnesses) and
  [tests/BOARD.md](../tests/BOARD.md) (the manual board spot-check package —
  pending user/hardware execution, no emulator substitute claimed).

## Development workflow

This project is agentic AI work. The design, implementation, tests, reviews
and documentation were produced by AI agents under a human-directed
multi-agent workflow (Director / Builder / Reviewer roles; the configuration
lives in the `opencode-setup` submodule at the repository root). The human
owner set the requirements and product decisions and authorized the commits
and pushes. Milestones M0–M7 are implemented, independently reviewed and
committed inside the `ml8` submodule. Every milestone was independently
reviewed by the Reviewer before acceptance (Reviewer sign-off), and defects
found along the way (e.g. F-1/F-2/F-3 and MAJOR-1 in
[IMPLEMENTATION-PLAN.md](../IMPLEMENTATION-PLAN.md)) were recorded, fixed and
re-reviewed. Treat this as experimental AI-authored code: review it before
any production use.

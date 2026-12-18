# DESIGN BRIEF — ml8

**Status: IMPLEMENTATION-READY** — design decisions resolved (§8); staged plan: `IMPLEMENTATION-PLAN.md`.

*Revised 2026-12-17 to record the agreed implementation decisions: compiler/toolchain (§3.7), internal ABI (§3.6), value representation & RC (§3.3), systems boundary (§3.4), emitted-output & build conventions (§3.5), full stdlib API (§5), surface/lexical/layout rules (§4). Preserves §§3–4 semantics and every user-confirmed decision in §8; the former "Outstanding" list is closed under §8 "Resolved".*
*Revised again 2026-12-17 after the M0 review: applies the dispositioned findings M-1..M-11 and the minor findings — parser policy with no fallback (§3.7/§7/§8), mutable-global assignment `<-` with typing/evaluation order (§3.2/§3.3/§4), grammar disambiguations: match-arm column rule, non-associative comparisons, application atoms (§4), 65,533-byte string/bytes content ceiling (§3.1/§3.3/§5/§6), explicit runtime control-word initialisation + dirty-RAM testing (§3.3/§3.5/§7), DE-frame depth budget (§3.6), `KGetCommandLine` buffer format (§3.4/§5), extern wrapper dual-ABI sequence (§3.4/§3.6), trap evidence channel (§3.4/§6), concrete acceptance gates (§6); minors: literal patterns, forward-reference scoping, free-list representation, `File.read f 0` short-circuit, board-verification gate, interrupt-safety assumption.*
*Revised again 2026-12-17 after M1 acceptance: records the ratified M1 dispositions — expression-level forms and greedy tails (§4), the two pattern dialects with unit and negative integer literal patterns (§3.2/§4), top-level-only `let rec` (§3.2/§4/§8) and single-line type declarations (§4), greedy `|` ownership and permissive `else`/`elif` (§4), integer-width defaulting and scheme-carried equality/ordered constraints (§3.1), annotation checking by ordinary unification and the bare-non-nullary-constructor rule (§3.1/§4), the AST nesting budget ≤ 256 (§3.7/§7), and the assignment-target restatement (§3.3/§4).*
*Revised again 2026-12-17 after M2 acceptance: records the M3 design decisions — polymorphic value bindings specialize per concrete type, so effectful polymorphic top-level initializers are not a guaranteed feature (§3.5), and compiler-provided stdlib namespace members act as builtin targets (monomorphic signatures, readable mangled names) until the ml8 stdlib sources land (§3.7).*
*Revised again 2026-12-18 after M3 acceptance: records the outcomes the later milestones consume — emit-time reachability closes "unused instances not emitted" (§3.5) for the dead defaulted-sigma local-instance backstop the monomorphizer may leave; the multi-arg closure-record call decomposition keeps strict left-to-right evaluation (§3.6); and the Core chain-depth discipline (iterative walkers, `CORE_DEPTH_LIMIT = 12000`, positioned diagnostic — M4 inherits it) joins the nesting-budget rule (§3.7).*

## 1. Overview

**Name:** ml8.
**What:** A statically typed functional language in the ML/OCaml family, with an F#-flavoured surface, for the HC800 computer's RC800 processor. Standalone programs compile to ASMotor assembly source (`.rc8`), assembled by `motorrc8` and linked with `xlink`; the per-program runtime is emitted as ASMotor source too.
**Problem:** HC800 software today is assembly, C (sdcc `rc8` port) and Millfork; there is no ML-family language with type inference targeting the machine as a real systems language.
**Outcome:** A working proof of concept (v1) with pure-functional and systems milestone programs running on the emulator and board.
**Users:** HC800 application programmers who want typed, inferred, functional code with predictable machine costs.
**Implementation:** a standalone Rust compiler in this repo (`ml8/` crate, single binary `ml8`, LALRPOP-generated parser over a hand-written lexer + layout pass) — §3.6–§3.7; staging in `IMPLEMENTATION-PLAN.md`.

## 2. Goals and Non-Goals

**Goals (v1 PoC)**
- Hindley–Milner type inference, let-polymorphism, monomorphized compilation to unboxed per-type layout.
- Algebraic data types, pattern matching, tuples, lists, first-class curried functions, closures, guaranteed tail calls.
- Reference-counting memory management, no tracing GC; immutable heap values; mutable globals; mutable `bytes` buffers.
- Systems access: a small explicit `raw` namespace and typed stdlib wrappers over kernel syscalls.
- 8-bit default integer width (`i8`), explicit widths, no implicit conversions.
- Readable generated ASMotor source, runtime included.
- Toolchain: a single-binary Rust compiler in this repo whose stdlib is itself written in ml8 and compiled by the same compiler (§3.7).

**Non-goals (v1):** user-defined modules/functors/signatures (essential in v2; must not be precluded — v1 has only the compiler-provided stdlib namespaces, §4), records, or-patterns, guards, exceptions (use `option`/`result`), floats, generic indexed arrays, non-`u8` buffers, hashing/`Map`/`Set`/`sort`/printf-style formatting, local mutable variables and `ref` (planned later; locals immutable in v1), inline assembly, user-defined operators (builtin numeric dispatch across integer widths is type-directed, not user overloading — §3.1, §8).

## 3. Product Requirements

### 3.1 Types

- Primitive: `i8 i16 i32` (signed two's complement), `u8 u16 u32` (unsigned), `char` (distinct 8-bit byte type, no arithmetic), `bool`, `unit`. No bare `int`. No floats. No records.
- Composite: tuples, ADTs (`type t = A | B of i8 * string | …`), `list 'a`, `option 'a`, `result 'a 'e` (predefined ADTs; list syntax `[a; b]`; constructors in initial scope). A **non-nullary constructor must be applied**: a bare non-nullary constructor used as a value (without an argument) is a compile error in v1; nullary constructors (`None`, `[]`) are values.
- `string`: immutable byte sequence. `bytes`: mutable flat byte buffer, no pointer fields. Lengths/indices are `u16`. **65,533 bytes is the maximum *representable* content length — a format/header ceiling, not an allocatability guarantee**: the payload is `length : u16` + data inside a block whose `size` field tops out at 65,535, so 2 + 65,533 = 65,535 is the largest representable content. The *practical* maximum allocation is smaller and depends on the configured `--heap` size and on the shared `DATA_S`/`BSS_S` RAM pool — globals, static data and the heap all carve out of one $C000-sized (48 KiB) pool under the `hc8s` small-model link (§3.3); any allocation exceeding the available heap — `Bytes.create`, a `File.read` result, a `read_all` buffer — takes the OOM trap even below 65,533 (§3.4, §6 item 6). A string literal longer than 65,533 bytes is a compile error; `Bytes.create n` with `n > 65,533` exceeds the representable format and takes the OOM trap regardless of heap size (§3.4).
- **No implicit conversions**; conversions are explicit stdlib functions: flat prelude functions for every directed pair among `{i8,i16,i32,u8,u16,u32}` (30 pairs — `i8_to_i16`, `u16_to_i32`, …) plus `char_to_u8` / `u8_to_char`. Widening extends according to the source's signedness; narrowing truncates low bits; all are total, with no checks.
- **Integer width defaulting:** unannotated integer literals, and the integer-kind type variables carried by the arithmetic/bitwise/shift operators (`+ - * / mod land lor lxor lsl lsr asr`), default to `i8` at each let-generalization boundary and at top-level binding finalisation whenever context has not determined the width. Operators are **not width-polymorphic** in v1: an operator unifies its operands and result into a single integer kind, and nothing in the operator resolves the width — annotate parameters to get other widths (`let f (x : i16) = x + 1` is `i16 -> i16`, while `let g x = x + 1` defaults to `i8 -> i8`). Literals are range-checked against the inferred type (signed/unsigned ranges).
- **Annotations** `(e : t)` are checked by ordinary unification: the type variables inside an annotation are ordinary type variables scoped to the enclosing definition — there are no rigid skolems and no higher-rank polymorphism in v1.
- Operators:
  - Arithmetic `+ - * / mod` applies to all integer types — type-directed dispatch (ad-hoc overloading across widths), not user-extensible. Inference-wise the operators are **not width-polymorphic**: operand and result kinds unify into one integer-kind variable, defaulted to `i8` at generalisation boundaries when unresolved (above). Bitwise `land lor lxor lsl lsr asr` on all integer types. `not : bool -> bool`; `&&` / `||` short-circuit on `bool`.
  - Structural `=` / `<>` on all non-function data types, including content equality on `string` / `bytes`. Comparing a type containing a function value (or the opaque `file` handle) is a **static type error**; the equality-safety constraint is carried on the type scheme and checked as soon as the concrete type is known — in M2 where the instantiation is known there, otherwise at monomorphization (M3), since it depends on the concrete instantiation.
  - Ordering `< <= > >=` on integer types, `char`, and `string` (unsigned-byte lexicographic). Ordering on `file` is a static error; ordered-domain constraints are carried on schemes like the equality-safety ones (checked when the concrete type is known, above).
- Arithmetic wraps mod 2^width. `/` and `mod` truncate toward zero (signed `mod` has the dividend's sign); `min / -1` wraps to `min` and `mod` yields 0. Division or mod by zero is a defined trap (§3.4). No overflow checks.
- **Shifts:** the count must be in `0..(width-1)`; anything outside that range is **undefined behaviour** — no runtime check, and the compiler may assume in-range. (This resolves the earlier saturating-shift proposal in favour of UB.) Hardware `LS/RS/RSA` operate on 16-bit FT and mask counts to 4 bits, so codegen is responsible for sign/zero extension of sub-word values and for assembling 32-bit shifts from both words (§3.6).
- Representation: `bool` is 1 byte (0/1); `unit` is zero-size; integers are unboxed 1/2/4 bytes little-endian.
- No user-defined operators and no precedence changes; the fixed operator table and precedence are in §4.

### 3.2 Functions and evaluation

- Curried functions at the surface, application by juxtaposition. Saturated calls to statically known functions compile to direct n-ary calls (§3.6); closures are allocated only for escaping functions or partial applications.
- Strict, left-to-right evaluation; `&&`/`||` short-circuit; sequencing in source order. Sequencing `e1; e2` requires `e1 : unit`.
- Tail calls guaranteed (self, mutual, indirect) — the loop mechanism, O(1) (§3.6).
- Patterns: variables, `_`, literal patterns (integer — including **negative integer literal patterns** such as `-1` — char, string — matched by content — and bool), the **unit literal pattern `()`**, tuples, constructor application, list/cons patterns, nested patterns, `as` (form `p as x`); no or-patterns/guards. **Two pattern dialects:** match-arm patterns allow greedy constructor application (`C p`); parameter patterns (`let`/`fun`) allow bare constructor patterns but a constructor application must be parenthesised (`let f (Some x) = …`) — a bare constructor of non-zero arity or with fields is rejected in a parameter position (§4). Matching must be exhaustive — a non-exhaustive match on an enumerable shape is a compile error; `bool` is enumerable (`true`/`false` arms suffice) but integer/char/string literal domains are not, so matches on those require a wildcard pattern; redundant patterns may be warned about (§4).
- `let rec … and …` for recursive/mutually recursive definitions is **top-level only in v1** (local recursive bindings deferred to v2): groups are functions only (each RHS a lambda / function abbreviation); definitions inside their own group are monomorphic and **mutually in scope**; polymorphic recursion is rejected with a diagnostic. Top-level names are in scope only after their declaration — a forward reference to a later top-level binding is a name-resolution error (§4).
- `main : unit -> unit` is the entry point; it must exist at top level (missing or wrong type is a compile error); returning exits to the kernel (§3.5).

### 3.3 Memory model

- Heap values (ADT/tuple/list cells, closures, `string`, `bytes`) are reference-counted; no tracing GC. Cycles are impossible in v1: heap data is immutable and `bytes` holds no pointers.
- Mutable globals are fixed cells and permanent roots: `let mutable g : t = e` — the `: t` annotation is **required** in v1. Assignment `g <- e` has type `unit` and a fixed order: the RHS is evaluated first to an owned value (which must have type `t`), then the old cell's value is released/decremented, then the new value is stored. The LHS must be a bare top-level mutable-global identifier — the type checker rejects any non-`Ident` target (a compound target such as `(g x) <- 1`, or a qualified name) as well as locals and immutable/function/extern bindings; these shapes parse, and the rejection is a static type error. Reading a heap-typed mutable global yields an owned copy. No heap object owns a global cell; closures refer to globals by address.
- Locals are immutable and participate in RC; scope exit releases them unless the value was moved out.
- Heap lives in a runtime-managed RAM region of compile-time-configured size (default 32 KiB, `--heap <bytes>`); allocator bounds are checked per allocation; exhaustion traps deterministically (§3.4). The heap (`BSS_S` symbol `ml8_heap`) shares the small-model `DATA_S`/`BSS_S` RAM pool with globals and static data — one $C000-sized (48 KiB) pool under `-c hc8s` — so the largest allocatable block is bounded by the pool layout as well as by `--heap`; the 65,533-byte representable-content ceiling (§3.1) is not an allocatability guarantee.
- String literals may be shared static data; immutability is the observable contract.

**Block header.** Every heap block starts with `rc : u16`, `size : u16` (payload bytes); the payload starts at +4. `rc == 0` means immortal/static (string literals, static nullary ADT blocks): `retain`/`release` are no-ops when `rc == 0`. Normal blocks start at `rc = 1`. `size` is the payload byte count; the maximum *representable* payload is 65,535 bytes, so `string`/`bytes` content tops out at 65,533 bytes after the 2-byte length field — a format ceiling only. The *allocatable* payload ceiling is **65,531**: a block's total (4-byte header + payload) must not wrap the 16-bit window, so the allocator rejects any request whose payload exceeds 65,531 with the OOM trap (M4 review N3 resolution — the two ceilings are consistent: 65,533 remains the format bound on content length, 65,531 the overflow-safe bound on an allocation). Whether an allocation below either ceiling actually succeeds depends on the configured heap and on the shared `DATA_S`/`BSS_S` pool (§3.1).

**Value layouts.**

| Value | Layout |
|---|---|
| ADT block | header + `tag : u8` + fields packed in declaration order, each field in its unboxed natural layout (scalars inline, pointers 2 bytes). Tag numbers are declaration order starting at 0. |
| All-nullary ADT | represented as an immediate tag byte — no heap block, no RC. |
| Nullary constructor of a payload type | static `rc = 0` block containing just the tag byte (e.g. `None`, `[]`); one static block per nullary constructor. |
| Tuple | header + packed fields, no tag. |
| `string` | header + `length : u16` + bytes (no terminator); immutable; literals are static `rc = 0` `DATA_S` blocks. |
| `bytes` | same payload shape as `string`; mutable, heap-allocated, RC-managed; `Bytes.create` zero-fills. |
| Closure | header + `code : u16` + captured values packed in natural layout; the destructor releases pointer captures. |
| `file` | opaque pointer/handle to a heap block containing the 28-byte kernel file struct (shared memory ≥ $4000); not equality-safe, not ordered, no constructors exposed; RC-managed. |
| `unit` | zero size. |

List cells follow the ADT rule: a `list i8` cell is a tag byte + unboxed head byte + tail pointer word — the element is unboxed/byte-packed, with no boxing of the `i8` field (§3.5).

**Ownership.** A let-bound heap value owns one reference, released at scope exit unless moved out; parameters are owned by the callee; closures retain captures at construction and the destructor releases them; static `rc = 0` values skip retain/release; mutable globals are permanent roots (above). Move-on-last-use avoids needless retains; only aliasing/storing creates a retain.

**Release must not recurse over structure depth** (a 1000-element list must free safely): the compiler emits a per-type destructor; `release(ptr, dtor)` decrements rc and, when it reaches 0, threads the dead block onto a global worklist — using the dead block's `rc` field as next pointer — then drains the worklist iteratively (each destructor releases child fields, then returns the block to the allocator). Single-spine types (lists) may be handled by a loop as an optimisation. Structural equality for lists likewise iterates along the spine (or uses a safe explicit worklist), never recursing per element. *Implementation note (M4): the worklist is one head cell PER destructor family, not one type-erased list* — the pinned `{rc, size}` block format carries no type field, so a single list cannot dispatch per-block destructors; each family list threads the dead block's `rc` field exactly as pinned above, and one iterative sweep drains all families until every list is empty (a child threaded during a destructor is picked up by a later pass — still never recursion over data depth). Closure records form one universal family dispatched through the record's `code` field.

**Allocator.** The heap is a `BSS_S` symbol `ml8_heap` of configured size (default 32 KiB, `--heap <bytes>` compiler flag): bump pointer + first-fit free list with splitting. The free list is **byte-granular** (no alignment requirement); a free block keeps its `{rc : u16, size : u16}` header but **overlays `rc` with the next-free pointer** (`0` = end of list), while `size` continues to hold the payload size. Allocation splits a found block only when the remainder can hold a 4-byte header plus at least 1 payload byte; otherwise the whole block is allocated. All block arithmetic is overflow-safe: header + payload sums and the heap-end address comparison must never wrap the 16-bit heap window. The free-list head, bump pointer and heap limit are explicitly initialised at startup (§3.5) — the kernel does not zero `BSS_S`. Freed blocks are reused by allocation (acceptance requirement: allocation loops return heap memory). Adjacency coalescing is a documented v2 refinement, not required by v1. Exhaustion — or a request whose payload exceeds the overflow-safe allocatable ceiling of 65,531 bytes (header + payload must not wrap the 16-bit window; the 65,533-byte content bound stays a *format* ceiling — N3 resolution, see the Block header paragraph) — triggers the OOM trap deterministically.

**Interrupt safety.** The allocator and the RC worklist are **non-reentrant**. That is safe today because the kernel's ISR is balanced and never calls client code, and v1 has no user-facing interrupts or asynchronous runtime calls; if either is ever added, the allocator/worklist must gain protection (interrupt-masked critical sections or deferred release) before client code can run under an ISR (§7).

**Placement.** Static data in `DATA_S`, globals and heap in `BSS_S`; pointers passed to kernel syscalls must be ≥ $4000 — this placement guarantees it. String literals and static ADT blocks carry `rc = 0` headers.

### 3.4 Systems access and I/O

- `raw` (compiler-provided namespace, lowercase; the only place addresses are dereferenced):
  - `raw.peek8 : u16 -> u8`
  - `raw.poke8 : u16 -> u8 -> unit`
  - `raw.addr_of : bytes -> u16` — address of the first data byte; no bounds guarantee.
  - `raw.syscall : u8 -> u16 -> u16 -> u16 -> u16` ≡ `(n, FT, BC, DE) -> resulting FT`. Loads the three register inputs, executes `SYS n` (immediate through a 19-entry stub/dispatch table in the runtime, covering kernel syscalls 0..18), returns the resulting FT. The kernel preserves BC/DE and the SYS/RETI pair restores HL. The stub follows the ml8 internal ABI (reads args from the DE frame, pops frame/args). `n` outside 0..18 takes the invalid-syscall trap. A constant `n` may later specialise to a direct `SYS n`.
- Stdlib provides typed safe wrappers (`Print`, `File`, `Dir`, `Sys`, … — full API in §5), returning `result` where the syscall can fail. Syscall wrapper stubs (in the emitted runtime or internal primitives) adapt to the `SYS n` register protocol:
  - `KGetCommandLine` fills a 256-byte `BSS_S` buffer with the kernel's tokenised command line: a sequence of Pascal tokens `[length : u8][bytes]` terminated by a single zero length byte; the first token is the program name; empty arguments are not represented; total capacity is 256 bytes. `Sys.command_line` returns all tokens including the program name; `Sys.args` drops the first (§5).
  - Kernel path strings are Pascal-style (1-byte length ≤ 255, then data); converted from ml8 `string` — length > 255 → `Error TooLarge`.
  - File/dir structs live at ≥ $4000.
  - Kernel error codes map to `sys_error`: 0 → `Protocol`, 1 → `Timeout`, 3 → `NotAvailable`, 4 → `Format`, others → `Other n`.
- **Calling convention:** generated code uses ml8's own internal calling convention (§3.6), not the standard RC800 one. The standard RC800 ABI appears only in extern wrappers and hand-written syscall/runtime stubs. `extern name : type` declares a hand-written ASMotor routine that follows the standard RC800 convention; the compiler emits an ABI-conformant wrapper for each extern declaration. Extern types are scalar only (`i8 u8 i16 u16 i32 u32 char bool unit`; 32-bit supported via the standard wide-parameter ladder) — an `extern` type outside scalars is a compile error. The wrapper follows the standard convention: T/B/C/D/E byte lanes, FT/BC/DE pair assignment, D1 callee-extension, D2 spill-phase, HL-stack params pushed in reverse declaration order, return in FT/T, 32-bit MSW in FT/FT'. Its **exact dual-ABI sequence** is pinned: (1) the wrapper is entered through the ml8 internal ABI — arguments in DE frame cells, HL holding the internal return address; (2) `push hl` saves the internal link on the HL stack; (3) the standard HL-stack params are pushed in reverse declaration order — the standard contract that the callee consumes/discards them is relied on; a wide (32-bit) spilled param occupies two words: the wrapper pushes the HIGH word first and the LOW word last (topmost), so a hand-written callee consuming from the stack top sees a wide param's words low-then-high (N6 resolution); (4) standard register params are loaded per the T/B/C/D/E lanes and FT/BC/DE pair assignment (D1/D2) — the FT-resident placements (lane T, the FT pair, the wide ladder) load LAST, because every other load routes through T/FT as a transfer hub and would clobber an earlier FT-resident param (M1 resolution); (5) `JAL extern`; (6) after return the saved internal RA is on the HL-stack top — `pop hl` restores it; (7) the result is mapped to the internal convention (FT / T / `FT:FT'`), the internal DE argument cells are popped in the epilogue, and the wrapper returns with `J (HL)`. The wrapper is a **non-leaf** function and preserves the internal link across the standard call. Hand-written extern routines follow the standard's hand-written convention: **the callee consumes/discards its HL-stack params** before returning. Extra hand-written `.asm`/`.obj` files are linked alongside the generated program. No inline assembly.
- Failure behaviour:
  - Fixed runtime traps print a fixed message via the debug UART (`KDebugCharacterOut`) and exit with `SYS KExit`. Entry SPs are restored before printing/exiting; the trap path order is: restore SPs → print message → `SYS KExit`. **Evidence channel:** the screen is *not* the UART channel and the headless debug protocol has no UART read command — on the emulator a trap is observed by launching with `-u <scratch-dir>` (UART file-host mode prints every `KDebugCharacterOut` character to emulator **stdout**) and capturing that stdout; the trapped program must also return to a fresh `Ready.` prompt, proving `KExit` worked (§6). The three v1 traps:
    - `"ml8: out of memory\n"` — heap exhaustion, or a block request whose payload exceeds the maximum representable size (`Bytes.create n` with `n > 65,533`; §3.1/§3.3).
    - `"ml8: division by zero\n"` — `/` or `mod` by zero; the divisor is checked before any hardware/coprocessor divide, because IO_MATH division by zero never completes.
    - `"ml8: invalid syscall\n"` — `raw.syscall` with `n` outside 0..18.
  - Recursion exhaustion: not checked by the language/runtime; the kernel's existing hard error handles stack overflow. Iteration is by tail call; non-tail recursion depth is bounded (order of a hundred frames).

### 3.5 Tools and output

- Emits ASMotor source: program definitions, runtime (startup, heap/allocator, RC primitives, global init, trap handler, syscall wrappers), readable and following RC800 conventions.
- Emitted source is **self-contained**: it defines the EQU constants it needs; no firmware `INCLUDE`. Structure: `SECTION "Code",CODE` first with global `Entry::` at $0000, then program/runtime code, then data/bss sections (`DATA_S` / `BSS_S`). Project ASMotor conventions: lowercase mnemonics, UPPERCASE directives, tabs, no space after commas. Avoid `J @+1` (emulator breakpoint quirk). Emit only forms `motorrc8` accepts; instruction selection is driven by the true clobber/flag effect table (`MACHINE-v2.md`, `ai-docs/REFERENCE.md`).
- Links with `xlink` small model: `-c hc8s` / `-s Entry` / `-m map` / `-o out`, `-f hc800`.
- Startup sequence: **explicitly initialise every runtime control word before any allocation or release** — heap base, heap limit/end, bump pointer, free-list head, RC worklist head, any counters, the entry register-stack-pointer snapshots (LCR on `RC8_SP_FT/BC/DE/HL`, indices 0–3, into `BSS_S` globals) and the top-level globals. This is mandatory because the kernel neither zeroes nor loads `BSS_S`: RAM may hold residue from a previous program, and stale control words would corrupt the first allocation or release. Then evaluate top-level initialisers/globals in source order (function definitions emit code only); call `main ()`; release the result; restore the entry SPs; `SYS KExit`. `Sys.exit` uses the same exit path (§3.6). A dirty-RAM test is required (M4/M6 acceptance): a prior program writes a pattern over the client BSS/heap area, or the harness pokes physical memory before launch, and the next program must start and run correctly.
- Monomorphization per concrete type with natural unboxed layout (e.g. a `list i8` cell = tag byte + unboxed head byte + tail pointer word — the element is unboxed/byte-packed; there is no boxing of the `i8` field). Instances shared across call sites of the same concrete type; unused instances not emitted. The unused-instance rule is enforced at **emit time**: the emitter (M4) emits only instances reachable from the entry point, the global initialisers, `ClosureConstruct` codes and `App` callees — the monomorphizer's binding-position prescan can leave a dead earlier-sigma (defaulted) local instance unreferenced in the intermediate program (a documented backstop; resolution keys stay exact concrete types, so it is dead code, never a wrong selection), and reachability is what closes "unused instances not emitted" for that shape. **Polymorphic value bindings are specialized per concrete type in v1** — not only functions: each emitted instance's initializer runs in source order during startup initialization and unused pure instances emit nothing, so an **effectful polymorphic top-level initializer is not a guaranteed feature** (whether its effects run, and how often, depends on which instances are emitted). Type errors reported before code generation.
- CLI: `ml8` compiles `.ml8` → `.rc8` (readable ASMotor); `--heap <bytes>` (default 32768; values above 65,535 are a compile diagnostic — the allocator's limit arithmetic is 16-bit, so a larger reservation would wrap the limit silently otherwise). A driver script (or a `build` subcommand) runs `motorrc8` and `xlink` with firmware-app flags (`-chc8s -fhc800`, entry `Entry`, map file). Note: xlink v1.3.4 mishandles absolute-path positional arguments (prints its usage and exits 0 without linking) — build scripts must invoke it with `current_dir` + relative names and verify the output object exists.

### 3.6 Internal calling convention

ml8 has its **own internal ABI**; the standard RC800 ABI appears only in extern wrappers and hand-written syscall/runtime stubs (§3.4).

- **The DE register stack is the frame and argument stack.** Every argument occupies one 16-bit cell (32-bit = two cells). The caller allocates and initialises the argument cells; the callee allocates its locals/temps in the same ring and accesses everything via `PICK DE,#k` / `STOW DE,#k` at statically known depths. The callee owns and pops its frame and argument cells in its epilogue, restoring the caller's SP.
- **Frame-depth budget (compile-time enforced).** The `PICK`/`STOW` immediate index is **i8**: usable positive indices are `0..127`, and an out-of-range index wraps silently at runtime — no fault. The emitter therefore computes each frame's static depth and enforces a budget: every emitted `PICK/STOW DE,#k` index must be within `0..127`, accounting for frame cells, parameters, the active outgoing-argument area and tail-call padding. A function that exceeds the budget gets a compile diagnostic (*frame too large*) instead of a wrapped index. Total recursion depth remains bounded only by the kernel's stack-overflow fault (§3.4).
- **Calls.** Direct calls to statically known, saturated functions are n-ary. Closure values are unary (one parameter + hidden closure-environment cell), with the environment pointer as an extra argument cell. Escaping/partial applications allocate closure records; saturated direct calls allocate none. Arity analysis recognises `fun x1 … -> fun xn -> body` definitions and their saturated uses, generating wrapper closures for other uses. A multi-argument call through a closure record is decomposed into a chain of unary applications with **every argument evaluated into its own temp before the first chained application** — the decomposition preserves strict left-to-right evaluation (§3.2) for allocating arguments too, never interleaving argument construction with the intermediate partial applications; the outermost call keeps the tail mark.
- **Tail calls** (self, mutual, indirect) are guaranteed O(1): a function's frame includes padding for its largest outgoing/tail-call argument list (`max_out_args`, reserved above the scratch pool when wider than the param area); the tail-call arguments occupy the TOP `A'` cells of the frame (anchored at the param-area top: the callee's epilogue pops them, leaving SP exactly where this function's caller left it), `pop hl` restores the link register if it was saved, the DE stack pointer is adjusted with `LCR` by `L + A − A'` to the new argument-area start, then `J target` / `J (reg)` without touching HL. No dynamic copying. The `LCR` SP write clobbers DE, so an indirect tail re-derives the code word AFTER the adjust (the record rides the tail area as arg 0). A tail site whose argument list exceeds the frame gets the *frame too large* diagnostic — never a wrapped index.
- **Return values:** 16-bit in FT; 8-bit in T (low byte of FT); `unit` no bits; 32-bit as `FT:FT'` (MSW in FT, LSW at the next FT-stack cell / `PICK FT,1`) — the caller discards the ladder cell after use. FT-stack discipline is balanced by the callee (plus the return ladder).
- **HL is the link register** (`JAL` writes it; return with `J (HL)`). Non-leaf functions save it on the HL stack (`push hl`) and restore before returning; arguments/frames live on the DE ring, not the HL ring. The extern wrapper is one such non-leaf: it saves the internal link across the standard-convention call and restores it before its internal epilogue — the exact sequence is pinned in §3.4.
- **Expression-target contract:** each expression is emitted with a destination class FT or BC; 16-bit values alternate FT/BC; 8-bit values live in the low byte (T with FT destination, C with BC destination); 32-bit values always target `FT:FT'`. DE and BC registers are scratch across calls; live locals/temps live in DE frame cells and are reloaded with PICK/STOW; the DE stack pointer and its cells are the frame. The true clobber/flag effect table (`MACHINE-v2.md` / `ai-docs/REFERENCE.md`) governs any optimisation.
- **Register-stack snapshots and exits.** Runtime startup snapshots the four register-stack pointers (LCR on `RC8_SP_FT/BC/DE/HL`, indices 0–3) into `BSS_S` globals. Every exit path (normal return from main, trap, `Sys.exit`) restores those SPs before `SYS KExit`; the trap path restores SPs first, then prints the message, then `SYS KExit`. Normal function calls/frames are balanced by construction, but exit always restores.

### 3.7 Compiler architecture

- **Language/toolchain:** Rust — crate in `ml8/`, edition 2021, single binary `ml8`. Parser generated by **LALRPOP 0.23.2** (`build.rs`, `lalrpop-util`), version pinned in `Cargo.lock`. The OCaml alternative (the prototype's language) was considered and rejected (§8). LALRPOP is the parser of record: there is **no fallback parser**. The M1 grammar/layout spike still gates the frontend, but if LALRPOP conflicts cannot be resolved the Builder stops and escalates to the Director/user — never a silent switch to a hand-written parser (§7, §8; `IMPLEMENTATION-PLAN.md` M1).
- **Front-end split:** a hand-written **lexer + layout pass** owned outside LALRPOP; the parser receives a token stream with source spans. Upper/lower case identifies constructors/modules vs values.
- **Nesting budget:** accepted programs have AST nesting depth ≤ 256 (top-level declarations at depth 0; every child node increments the depth), enforced iteratively at the end of parsing; deeper input is rejected with a positioned compile diagnostic — never a stack-overflow crash. M2–M4 passes may rely on the bound or be iterative. **Core-depth discipline (M3):** lowering expands shapes the AST bound does not cover — a flat list literal becomes a right-nested cons chain as deep as the item count. All M3 passes walk such chains iteratively, run on scoped large-stack workers, and enforce a Core-depth limit (`CORE_DEPTH_LIMIT = 12000`, `src/core.rs`) with a clean positioned diagnostic instead of a stack-overflow abort (the limit bounds recursive drop glue and derived `Debug`). M4 inherits this discipline: the emitter receives programs of at most that Core depth, must keep its own walkers chain-iterative or bound-respecting, and pins its depth/stack strategy before the first emitted program.
- **Pipeline:** source → tokens+layout → AST → name resolution → HM type inference (with integer-width, equality-safe and ordered constraints) → typed Core → monomorphization → closure conversion/lambda lifting + arity analysis → RC ownership pass → destination-class emitter → ASMotor text → `motorrc8` → `xlink`.
- **Stdlib strategy:** the stdlib is written in ml8 source and compiled by the same compiler (so generic stdlib functions monomorphize); only a small primitive/runtime core is hand-written ASMotor emitted by the compiler. Unused monomorphized instances are not emitted. Polymorphic recursion is rejected with a diagnostic. Until the ml8 stdlib sources land (plan M5), the compiler-provided namespace members act as **builtin targets** (plan M3): monomorphic signatures and readable mangled names — the mangled name is the interface between the emitted calls and the later-compiled stdlib definitions.
- **Crate layout (suggested; the plan may refine):** `src/span.rs`, `lexer.rs`, `layout.rs`, `ast.rs`, `parser.lalrpop`, `types.rs`, `unify.rs`, `infer.rs`, `exhaust.rs`, `core.rs`, `mono.rs`, `closure.rs`, `rc.rs`, `emit/…`, `stdlib/*.ml8`, `tests/`, `tools/`.

## 4. User Experience — Language Surface

- OCaml/F#-shaped: lowercase values/types, uppercase module names and constructors, `(* *)` comments.
- **Namespaces:** v1 accepts `Module.name` qualified access for **compiler-provided namespaces only**: `List`, `Option`, `Result`, `String`, `Bytes`, `Char`, `Print`, `Debug`, `File`, `Dir`, `Sys`, and `raw` (lowercase, e.g. `raw.peek8`). User-defined modules and local `open` remain v2 (§8). Conversions are flat prelude functions (`i8_to_i16`, …), unqualified. Constructor and type names are globally unique (no user modules in v1); prelude constructors (`None`, `Some`, `Ok`, `Error`, `[]`, `::`) are in initial scope.
- Declarations (top-level at column 0): `let f args = e`, `let rec … and …`, `type t = …`, `type … and …`, `let mutable g : t = e` (the `: t` annotation is **required** in v1), `extern name : type`. Top-level declarations are evaluated/initialised in source order; **a top-level name is in scope only after its declaration** — an earlier initialiser or function body referring to a later top-level binding is a name-resolution error (a `let rec … and …` group is mutually in scope within itself). Top-level duplicate value names are an error; local shadowing is allowed. `main : unit -> unit` must exist at top level (missing or wrong type is a compile error).
- **ADT declarations:** tuple-style constructor fields: `type t = A | B of i8 * string`; constructor application `B (e1, e2)`; single field `C e`; nullary `A`. Constructor application is unary with tuple fields. A non-nullary constructor must be applied — bare use of a non-nullary constructor as a value is a compile error in v1 (nullary constructors are values; §3.1). `type … and …` declares recursive/mutually recursive ADTs. Parametric declaration form: `type box 'a = Box of 'a`; type application is postfix (`list 'a`, `option 'a`, `result 'a 'e`). **Type declarations are single-line in v1:** the constructor list and `type … and …` groups stay on one line; multi-line ADT listings are deferred (a line-ending `=` after `type …` is not part of the surface). No type aliases in v1 unless needed internally.
- **`let rec … and …`** is **top-level only in v1** (local recursive bindings deferred to v2). Groups are functions only (each RHS a lambda / function abbreviation); definitions inside their own group are monomorphic and mutually in scope; polymorphic recursion is rejected with a diagnostic.
- Lists: `[]`, `[e1; e2]`, cons `e1 :: e2` (right-associative); list patterns `[]`, `[p1; p2]`, `p1 :: p2`.
- **Lexical:** decimal integer literals only; `true` / `false`; `()`; string literals with escapes `\n` `\r` `\t` `\\` `\"` `\0`; char literals `'a'` (escapes as for strings plus `\'`); nested `(* … *)` comments; identifiers ASCII — lowercase values, uppercase constructors/modules, `'a` type variables. No string/char literal may contain a newline.
- **Unary minus** is prefix and binds at the unary level, looser than application: `-f x` parses as `-(f x)`. Application arguments are **atoms** — a literal, variable, parenthesised expression or constructor application — and a prefix `-` is not an atom, so `f -1` parses as the binary subtraction `f - 1`; a negative argument requires parentheses: `f (-1)` (prefix `-` is allowed on literals/parenthesised expressions).
- **Precedence**, tightest to loosest:
  1. application (juxtaposition; arguments are atoms — see the unary-minus note above)
  2. prefix `-` / `not`
  3. `* / mod land lor lxor lsl lsr asr` (left)
  4. `+ -` (left)
  5. `::` (right)
  6. `= <> < <= > >=` (**non-associative** — a chained comparison such as `a = b = c` without parentheses is a syntax error; the other levels keep their recorded associativity)
  7. `&&` (right)
  8. `||` (right)
  9. `|>` (left)
  10. assignment `<-` (**non-associative**; the LHS must be a bare top-level mutable-global identifier and the type checker rejects non-`Ident` targets, §3.3; `g <- e1 |> f` parses as `g <- (e1 |> f)`)
  11. sequencing `;` (lowest; `g <- e1; e2` parses as `(g <- e1); e2`)

  No user-defined operators or precedence changes. `|>` is a predefined polymorphic function (pipes the left operand into the call).
- **F#-style layout blocks (normative — implemented and tested by the layout pass):**
  - A block is let-bindings followed by an expression.
  - For a block-opening `=` / `->` / `then` / `else`, the column of the first token on the **next** line sets the block column. For `with`, the arm-block column is the column of the **first arm's `|`**: its textual column when the first arm sits on the same line as `with`, or its indentation when the first arm starts on the next line. The arm-column rule constrains only `|` tokens that **begin a new line** (see the `|` bullet below); arms sharing one line are unconstrained by it.
  - A line at the block column starts the next item — a `let` binding or the final expression (match arms are governed by the arm-block-column rule — the `with` bullet above and the `|` bullet below). Deeper lines continue the current expression; lesser indentation closes the block(s).
  - A binding whose RHS starts on the same line ends at the next line at or left of its `let` column.
  - Blank/comment-only lines are ignored. Indentation is columns with tab stops of 8.
  - Parentheses and brackets suspend layout.
  - Explicit `in` remains legal — use it inside parentheses or on one line.
  - `|` starts the next arm of the enclosing `match` — multiple arms on the same line as `with` (and on the same line as each other) are legal: `match x with | A -> 1 | B -> 2`. The arm-column rule constrains only `|` tokens that **begin a new line**: such a `|` must align with the first arm's `|` column (the arm-block column); a line-starting `|` at an inconsistent column is a syntax error. Lesser indentation closes the match.
  - A same-line `|` after a nested `match … with` belongs to the **innermost open match** (greedy arm ownership): in `match x with | 0 -> match y with | 1 -> "a" | _ -> "b"` the two inner `|`s arm the inner match, and the outer match resumes on a new line at its own arm column.
  - `else`/`elif` are continuation keywords — never a new item: they close the enclosing `then`-block only when they sit exactly at the block's column and that block is the then-branch of the nearest still-open `if`. An `else`/`elif` at a deeper column than the enclosing block's column is accepted as a continuation of the current item — permissive formatting, no misparse.

  Normative examples:

  ```
  (* let-block: the block column is 4 (first token after "=");
     the line at column 4 is the final expression *)
  let area w h =
      let w2 = i8_to_i16 w
      let h2 = i8_to_i16 h
      w2 * h2
  ```

  ```
  (* match: each "|" at column 4 starts the next arm; the wildcard is
     required because the integer domain is not enumerable *)
  let describe code =
      match code with
      | 0 -> "idle"
      | 1 -> "busy"
      | _ -> "other"
  ```

  ```
  (* match arms: several arms on one line are legal —
     match x with | A -> 1 | B -> 2 — and the arm-column rule
     constrains only "|" tokens that begin a new line: each must
     align with the first arm's "|" column; a line-starting "|" at
     an inconsistent column is a syntax error *)
  let label n = match n with | 0 -> "zero" | _ -> "many"
  ```

  ```
  (* explicit "in" stays legal inside parentheses (or on one line) *)
  let scale x =
      (let twice = x + x in
       twice * 2)
  ```
- Expressions: `if c then e elif c2 then e2 else e3` (condition strictly `bool`; `else` mandatory — `if` is an expression), `match … with | …`, `fun x -> e`, tuples, lists `[1; 2; 3]`, `()`, literals, assignment `g <- e` (top-level mutable globals only; result type `unit`; §3.3), `;` (requires the left operand to be `unit`), annotations `(e : t)`.
- **Expression-level forms and greedy tails:** `let … in`, `if`, `fun` and `match` are expression-level constructs (the grammar's TopE level). As operands of binary/unary operators or of `;` they require parentheses — `1 + (if c then 2 else 3)`, `a; (match x with …)`. A trailing `;` after an unparenthesized expression-level form attaches to its innermost greedy tail: `if c then a else b; d` parses as `if c then a else (b; d)`, and `fun x -> e1; e2` as `fun x -> (e1; e2)`.
- **Patterns:** variables, `_`, literal patterns — integer (including **negative integer literal patterns** such as `-1`), char, string (`"abc"` matches string **content**), bool and the **unit literal pattern `()`** — tuples, constructor application, list/cons, nested patterns, `as` (form `p as x`); no or-patterns/guards. **Two pattern dialects:** match-arm patterns allow greedy constructor application (`C p`); parameter patterns (`let`/`fun`) allow bare constructor patterns but a constructor application must be parenthesised (`let f (Some x) = …`) — a bare constructor of non-zero arity or with fields is rejected in a parameter position (§3.2). Exhaustive matching is enforced: a non-exhaustive match is a compile error; `bool` is enumerable (`true`/`false` arms suffice), but integer/char/string literal domains are not — those matches require a wildcard; redundant patterns may be warned about. Annotations `(p : t)` are optional on patterns too.
- **Annotations** `(e : t)` optional everywhere — **except `let mutable`, where the `: t` annotation is required** (§3.3); inference is the default. Annotations are checked by ordinary unification — ordinary type variables scoped to the enclosing definition, no rigid skolems/higher-rank in v1 (§3.1).
- `extern` declarations, `raw` primitives, `main`.
- **Modules (v2 convention):** capitalised module names (`I8`, `U8`, `List`); qualified access `Module.name`; local open `Module.(expr)` exposes names only within that expression; no bare top-level `open` initially. Per-width conversion modules: inside `I8`, `to_i16 : i8 -> i16`, `of_i16 : i16 -> i8`; likewise every width pair and `Char`. In v1, conversions are flat prelude functions (`i8_to_i16`, …) and qualified access is limited to the compiler-provided namespaces above.

## 5. Standard Library (v1)

Written in ml8 source and compiled by the same compiler (§3.7); accessed through the compiler-provided namespaces of §4. Prelude types, operators, constructors (`None`, `Some`, `Ok`, `Error`, `[]`, `::`) and flat conversions are in initial scope.

Predefined ADT and error type:

```
result 'a 'e = Ok of 'a | Error of 'e
sys_error = Protocol | Timeout | NotAvailable | Format | TooLarge | Other of u8
```

(`TooLarge` is a stdlib-level error for path > 255 bytes, file > 65,533 bytes (`read_all`), or a `File.read` request with `n > 65,533` — not a kernel code; 65,533 is the maximum *representable* `string`/`bytes` content length, a format ceiling from the 16-bit header — not an allocatability guarantee: an allocation below that ceiling still takes the OOM trap when it exceeds the available heap (§3.1/§3.3).)

- `List` (signatures use `list 'a`):
  - `map : ('a -> 'b) -> list 'a -> list 'b`
  - `filter : ('a -> bool) -> list 'a -> list 'a`
  - `fold_left : ('b -> 'a -> 'b) -> 'b -> list 'a -> 'b`
  - `fold_right : ('a -> 'b -> 'b) -> list 'a -> 'b -> 'b`
  - `length : list 'a -> u16`
  - `append : list 'a -> list 'a -> list 'a`
  - `rev : list 'a -> list 'a`
  - `nth : list 'a -> u16 -> option 'a`
  - `find : ('a -> bool) -> list 'a -> option 'a`
  - `exists : ('a -> bool) -> list 'a -> bool`
  - `for_all : ('a -> bool) -> list 'a -> bool`
- `Option`: `map : ('a -> 'b) -> option 'a -> option 'b`, `bind : ('a -> option 'b) -> option 'a -> option 'b`, `is_some : option 'a -> bool`, `is_none : option 'a -> bool`, `default : 'a -> option 'a -> 'a`.
- `Result`: `map : ('a -> 'b) -> result 'a 'e -> result 'b 'e`, `map_error : ('e -> 'f) -> result 'a 'e -> result 'a 'f`, `bind : ('a -> result 'b 'e) -> result 'a 'e -> result 'b 'e`, `is_ok : result 'a 'e -> bool`, `is_error : result 'a 'e -> bool`.
- `String`: `length : string -> u16`, `get : string -> u16 -> option char`, `concat : string -> string -> string`, `compare : string -> string -> i8` (−1/0/1), `equal : string -> string -> bool`, `to_bytes : string -> bytes`, `of_bytes : bytes -> string`.
- `Bytes`: `create : u16 -> bytes` (zero-filled; `n > 65,533` exceeds the maximum representable content length and takes the OOM trap — §3.1/§3.4), `length : bytes -> u16`, `get : bytes -> u16 -> option u8`, `set : bytes -> u16 -> u8 -> bool` (true if written; false out of range), `copy : bytes -> bytes`, `fill : bytes -> u8 -> unit` (fills whole buffer).
- `Char`: `to_u8 : char -> u8`, `of_u8 : u8 -> char`, classification `is_digit`, `is_alpha`, `is_alnum`, `is_space`, `is_upper`, `is_lower` : `char -> bool`. ASCII only.
- `Print`: `char : char -> unit`, `string : string -> unit`, `i8`, `i16`, `i32`, `u8`, `u16`, `u32` : `<type> -> unit`, `newline : unit -> unit`; via `KCharacterOut` (`newline` writes `'\n'`).
- `Debug`: `char : char -> unit`, `string : string -> unit`; via `KDebugCharacterOut` (UART).
- `File`: `open : string -> result file sys_error`, `close : file -> unit`, `read : file -> u16 -> result bytes sys_error` (reads up to n; `read f 0` short-circuits to `Ok (empty bytes)` without a syscall, regardless of what remains; otherwise success returns exactly `min(n, remaining)` bytes; remaining 0 → `Error NotAvailable`; an `n` above 65,533 returns `Error TooLarge` up front — no syscall, no trap, consistent with `read_all`), `read_all : string -> result bytes sys_error` (whole file; > 65,533 bytes → `Error TooLarge`).
- `Dir`: `list : string -> result (list (string * u32 * bool)) sys_error` (filename, length, is_dir; opens, reads all entries, closes).
- `Sys`: `command_line : unit -> list string` (all tokens including program name; decoded from the `KGetCommandLine` Pascal-token buffer format of §3.4), `args : unit -> list string` (tokens after program name), `read_char : unit -> option char`, `print_error : u8 -> unit` (`KPrintError`, kernel code), `kernel_version : unit -> (u8 * u8 * u8)`, `exit : unit -> unit` (restores entry SPs, `SYS KExit`).
- `raw`: §3.4 (`peek8`, `poke8`, `addr_of`, `syscall`).
- Entry: top-level `main : unit -> unit`.
- Excluded from the v1 stdlib: generic array, `u16` buffers, sorting, hashing, formatting DSL (acceptance milestone 1 implements sorting in ml8 itself).

## 6. Acceptance Criteria (PoC)

1. **Pure functional milestone:** sort/fold a small list of numbers and print the result — exercises inference, ADTs, pattern matching, closures, monomorphized generics, heap allocation, RC.
2. **Systems milestone:** a utility taking a path from the command line, reading a file into a `bytes` buffer or listing a directory, printing the result — exercises `string`, `bytes`, `result`, `raw`, syscall wrappers, globals.
3. Type inference: unannotated program infers and monomorphizes; mixed widths without conversion is a compile error; non-exhaustive match is a compile error; comparing a function-containing type is a compile error; polymorphic recursion is rejected with a diagnostic; an integer literal out of range for its inferred type is rejected; a string literal longer than 65,533 bytes is rejected (§3.1); assignment to anything but a top-level mutable global is a static type error (§3.3); a forward reference to a later top-level name is a name-resolution error (§4).
4. `list i8` layout is byte-packed (tag byte + unboxed head byte + tail pointer word); generics compiled per concrete type with instances shared across call sites; unused instances not emitted.
5. Tail-recursive loop runs in O(1) stack — demonstrated over far more iterations than the 256-cell DE ring (the plan fixes ≥10,000); RC returns heap memory between iterations of an allocation loop (demonstrated on a small `--heap`); a 1000-element list is released and traversed (equality/fold) at runtime without deep recursion (§3.3).
6. Out-of-memory gives the fixed trap message (`"ml8: out of memory\n"`) — for any allocation exceeding the available heap (possible well below the 65,533-byte representable-content ceiling, which is a format bound, not a guarantee, §3.1/§3.3), including `Bytes.create n` with `n > 65,533` — and returns to the kernel; division-by-zero (`"ml8: division by zero\n"`) and invalid-syscall (`"ml8: invalid syscall\n"`) traps take the same path (entry SPs restored, then `SYS KExit`); each trapped program returns to a fresh `Ready.` prompt, and the exact messages are captured from emulator stdout in UART file-host mode (`-u <scratch-dir>`) — the screen is not the UART channel (§3.4); recursion overflow is the kernel's hard error.
7. Generated ASMotor assembles and links with existing tooling; programs run on the emulator and the board.

`IMPLEMENTATION-PLAN.md` maps each criterion to concrete tests (M6).

## 7. Risks and Edge Cases

- RC cost on allocation/non-tail calls must stay visible; avoid needless retains on linear consumption (move-on-last-use).
- Monomorphization code bloat; per-concrete-type instance sharing is the mitigation.
- Recursion depth is small and unchecked by the runtime; tail-call discipline must be natural and documented. **DE-ring depth budget (N9 resolution):** every non-tail activation consumes its outgoing argument cells plus the callee's frame cells on the 256-cell DE ring, and a `PUSH` at depth 255 raises the kernel's stack-overflow fault — the practical non-tail recursion bound is therefore ≈ 255 / (cells per activation) (a typical small frame with args runs ~8–12 cells → ~20–30 nested non-tail frames; deep non-tail recursion is a design smell in v1). Tail calls consume ZERO ring (the STOW-in-place + `LCR` advance has zero drift per iteration), so tail loops are unbounded with respect to the ring — the ≥10,000-iteration acceptance probe rides it.
- Closures: escaping/partial application allocates; over-currying has a visible cost.
- Layout parsing: small deterministic indentation rule (§4, normative); explicit `in`/delimiters are the escape hatch.
- LALRPOP grammar conflicts: the surface is precedence-heavy and layout-driven. M1 starts with a timeboxed grammar/layout spike gate (zero conflicts + exact layout token rules). LALRPOP is the parser of record and there is **no fallback parser**: if conflicts cannot be resolved, the Builder stops and escalates to the Director/user — a silent switch to a hand-written recursive-descent parser is not an option (§3.7, §8; `IMPLEMENTATION-PLAN.md` M1).
- Free-list fragmentation: v1 has no coalescing; first-fit with splitting plus the mandatory reuse acceptance test (allocation loops return heap memory) contain it. Adjacency coalescing is a documented v2 refinement.
- Hardware shifts: `LS/RS/RSA` operate on 16-bit FT and mask counts to 4 bits — codegen must sign/zero-extend sub-word values and assemble 32-bit shifts from both words; out-of-range counts are UB (assumed in-range, unchecked).
- Arithmetic lowering: the coprocessor divide must never see a zero divisor — IO_MATH division by zero never completes — so every `/` and `mod` checks the divisor first and takes the division-by-zero trap; wrap semantics, `min / -1` and signed-mod corner cases are pinned by per-width unit tests (`IMPLEMENTATION-PLAN.md` M4). *Implementation note (M4): v1 lowers division/modulo to shift-subtract software routines (16/32 fixed iterations, no coprocessor dependency) — the zero pre-check still runs before any divide attempt at every width, so the trap fires and IO_MATH is never reached with a zero divisor.*
- Dirty RAM: the kernel neither zeroes nor loads `BSS_S`; startup must explicitly initialise every runtime control word (§3.5) or a previous program's residue corrupts the first allocation — covered by a dirty-RAM acceptance test (M4/M6).
- Interrupt safety: the allocator/RC worklist are non-reentrant; safe today because the kernel ISR is balanced and never calls client code and v1 adds no user interrupts or asynchronous runtime calls — any future entry of an ISR into client code requires allocator/worklist protection first (§3.3).
- Deep structures: release and list equality must not recurse per element (a 1000-element list must free safely) — per-type destructors with worklist drain, and spine iteration for equality.
- AST nesting depth is bounded at 256 with a clean positioned diagnostic (M1 guard, §3.7), so recursive front-end/AST processing is safe on accepted programs; any later pass that could recurse past the bound must rely on the bound or be iterative.
- Heap sizing is a per-program runtime concern (`--heap`).
- `bytes` aliasing is intended; `=` on `bytes` is structural content equality.
- Future `ref` can create RC cycles; revisit before it lands.
- Board verification is the slow path: emulator first, board spot-checks at milestones via the disk image — a manual Director/user-operated gate with recorded evidence, no emulator substitute (`IMPLEMENTATION-PLAN.md` M7).

## 8. Decisions and Assumptions

**User-confirmed:** practical application language; standalone programs; compile to ASMotor source; RC only, immutable heap, mutable globals, `bytes` buffers; modules essential v2 with capitalised names/local open; `result`/`option` over exceptions; explicit widths `i8/i16/i32/u8/u16/u32`, `char` distinct, no implicit conversion; monomorphization; systems/performance focus; OCaml+F# surface (layout blocks, `|>`, optional `in`); stdlib scope; no generic array/`u16` buffers in v1; heap trap, stack overflow left to kernel; structural equality and scalar/char/string ordering; no overloaded operators or user precedence; **internal calling convention (not the standard RC800 ABI), standard ABI only via emitted wrappers for externs/syscalls**; **8-bit values live in the low byte — T or C — of the alternating destination pair**; PoC milestones.

**Designer recommendations in the brief (approved by incorporation):** no records/or-patterns/guards in v1; exhaustive match = compile error; strict left-to-right; trap message via debug UART + `KExit`; `bytes` structural equality; runtime emitted per program; literal default `i8` with range check; `|>` prelude operator.

**Resolved** (closes the former "Outstanding" list — default heap size/config; exact syscall wrapper list; compiler implementation language and internal ABI details):

- **Compiler implementation language:** Rust — crate in `ml8/`, edition 2021, single binary `ml8`; parser generated by LALRPOP 0.23.2 (`build.rs`, `lalrpop-util`), pinned in `Cargo.lock`. The OCaml alternative (the prototype's language) was considered and rejected. Hand-written lexer + layout pass outside LALRPOP; the parser receives a token stream with source spans; case identifies constructors/modules vs values (§3.7). There is **no fallback parser**: the M1 spike gates the frontend, and unresolved LALRPOP conflicts stop the work and escalate to the Director/user (§3.7, §7).
- **Internal ABI details:** recorded in full in §3.6 — DE ring as frame + argument stack with `PICK`/`STOW` at static depths; n-ary saturated direct calls, unary closures with environment cell, wrapper closures from arity analysis; O(1) tail calls via frame padding + `LCR` SP adjust + `J`/`J (reg)`; returns in FT (16-bit) / T (8-bit low byte) / `FT:FT'` ladder (32-bit); HL link register saved on the HL stack by non-leaves; expression-target contract (FT/BC alternation, low-byte T/C, DE/BC scratch across calls); startup SP snapshot restored on every exit path. The standard RC800 ABI appears only in extern wrappers and hand-written syscall/runtime stubs.
- **Default heap size / config mechanism:** 32 KiB default, `--heap <bytes>` compiler flag; heap is `BSS_S` symbol `ml8_heap`; bump pointer + first-fit free list with splitting; exhaustion traps deterministically (§3.3, §3.5).
- **Exact syscall wrapper list:** the full v1 stdlib API is recorded in §5; the `raw` boundary, extern rules, syscall stubs and error mapping in §3.4.
- **Shift semantics:** count outside `0..(width-1)` is undefined behaviour — no runtime check, compiler may assume in-range. This supersedes the earlier saturating-shift proposal (never user-confirmed). Hardware operates on 16-bit FT with 4-bit count masking; codegen handles extension/assembly (§3.1).
- **Trap behaviour:** three fixed messages — `"ml8: out of memory\n"`, `"ml8: division by zero\n"`, `"ml8: invalid syscall\n"` — printed via `KDebugCharacterOut` after entry-SP restore, then `SYS KExit` (§3.4).
- **v1 namespaces:** `Module.name` accepted for compiler-provided namespaces only (`List`, `Option`, `Result`, `String`, `Bytes`, `Char`, `Print`, `Debug`, `File`, `Dir`, `Sys`, and lowercase `raw`); user-defined modules and local `open` remain v2; conversions are flat prelude functions (§4).
- **Stdlib strategy:** stdlib written in ml8 source, compiled by the same compiler (generic functions monomorphize); only a small primitive/runtime core is hand-written ASMotor emitted by the compiler; unused instances not emitted; polymorphic recursion rejected with a diagnostic (§3.7).
- **Value representation & RC:** block header (`rc : u16`, `size : u16`, payload at +4); `rc = 0` immortal/static with retain/release no-ops; per-type destructors with global-worklist release (never recursing over structure depth); list equality iterates the spine; `DATA_S`/`BSS_S` placement guarantees kernel pointers ≥ $4000 (§3.3).
- **Top-level semantics:** declarations evaluated/initialised in source order; a top-level name is in scope only after its declaration (a forward reference is a name-resolution error; a `let rec … and …` group is mutually in scope and **top-level only in v1** — local recursive bindings are deferred to v2); duplicate top-level value names are an error; local shadowing allowed; `main : unit -> unit` required, missing/wrong type a compile error (§4).
- **Extern boundary:** scalar types only; non-scalar extern types are a compile error; the emitted wrapper follows the standard convention (D1 callee-extension, D2 spill-phase, reverse-order HL-stack params, return in FT/T); hand-written routines' callee consumes its HL-stack params. The exact dual-ABI wrapper sequence — internal-ABI entry, `push hl` link save, standard param setup, `JAL extern`, link restore, internal epilogue — is pinned in §3.4.
- **Operator-overloading reading:** builtin `+ - * / mod` and bitwise operators apply to all integer types via type-directed dispatch (ad-hoc overloading across widths). The user-confirmed "no overloaded operators" decision means no *user-defined* operators and no precedence changes — unchanged (§3.1, §4).

**Assumptions (remaining):** runtime links against the kernel's syscall interface; ASMotor toolchain handles 16-bit addressing and banking; the kernel's ISR is balanced and never calls client code, and v1 has no user interrupts or asynchronous runtime calls — so the non-reentrant allocator/RC worklist is safe (§3.3, §7). (The former assumption "implementation language Director's choice" is resolved above: Rust.)

## 9. Technical Considerations (recommendations from prototype research — non-binding)

The research prototype lives at `../arcaml` — `/home/ces/dev/arcaml`, a sibling of the meta repo (not a submodule, not present inside the tree): OCaml/dune, with `bin/rc8output.ml`, `optimizer/rc8peephole.ml`, `bin/letclosures.ml`, `bin/letdefinitions.ml`, `bin/typeinference.ml`, `bin/rc8modules.ml`. The ml8 compiler is Rust (§3.7); the prototype is prior art to reuse, rework or replace — none of its code is a dependency.

1. **Expression-target contract.** Every expression is emitted with a destination register class; the operand evaluation uses the alternate class, and operation shapes are selected per destination. Recommended extension for ml8: 16-bit values alternate `FT`/`BC`; 8-bit values live in the low byte, `T` (with `FT` destination) or `C` (with `BC` destination). Because writing a byte invalidates its parent pair, the generator's effect tracking must treat the pair as clobbered (the machine model in `MACHINE-v2.md` is the reference). *(Now normative — §3.6.)*
2. **Peephole optimisation.** A block-local, fixpoint textual pass over emitted ASMotor source is cheap and effective — the prototype's push/pop elimination (scanning for a write to the saved register or its pair) is the pattern to start from; it also folds `ld ft,hl; jal (hl)` to `jal addr` and similar. Any ported rules must use the true clobber/flag effect table, not the prototype's assumptions (`jal` writing only `ft/hl`, `j` clobbering everything).
3. **Closures.** The prototype's explicit extra-parameter lifting (lambda lifting of statically known definitions) covers saturated direct calls; first-class closures (escaping functions, partial application) need heap closure records (code pointer + captures — §3.3). The prototype's local-function hoisting and label renaming are reusable techniques.
4. **Monomorphization** generalises the prototype's typed internal operators (`Int16`, `bool`, per-destination-shape code arrays) to arbitrary definitions.
5. **Type inference** in the prototype is expected-type checking, not HM; HM unification and monomorphization are new work.
6. **Prototype limitations not to inherit:** uniform 16-bit values, `DE`-stack parameter passing (fine as an internal choice, not the standard ABI — adopted as the ml8 internal ABI, §3.6), no effects/RC/ADTs/pattern matching; the parser already has a `Module` AST place. It is OCaml/dune — a reasonable prior, but the implementation language is now decided: Rust (§8).

## 10. Handoff Notes for Director

- The design is implementation-ready: §§3–5 carry the agreed decisions (language surface, numeric semantics, internal ABI, value representation, RC, systems boundary, emitted-output/build conventions, full stdlib API), and §8 closes the former Outstanding list. The authoritative staged plan is `IMPLEMENTATION-PLAN.md` (M0–M7).
- Governance: the Director owns decisions, scope and reporting; a Builder implements the milestones exactly as planned; a Reviewer independently reviews the plan and each milestone. No commits unless explicitly instructed; independent review precedes acceptance.
- Preserved invariants — do not silently change: monomorphization, cycle-free RC, mutable globals, the `raw` boundary, explicit-width/no-conversion typing, internal ABI + wrapper boundary, byte-in-low-byte register mapping, and the §§3–4 semantics recorded here.
- Engineering-owned items (compiler implementation, internal calling convention, value representation, runtime/allocator, heap sizing, emitted-code structure, optimiser soundness, test harness) are now resolved in §§3.3–3.7 and staged in `IMPLEMENTATION-PLAN.md`.
- Return to the user if any of these must change: v2 module support, local mutable/ref plans, exceptions stance, numeric semantics, stdlib contents, failure behaviour, or the ABI boundary.
- `../arcaml` (`/home/ces/dev/arcaml`) is preliminary research; you may reuse, rework or replace any of it.
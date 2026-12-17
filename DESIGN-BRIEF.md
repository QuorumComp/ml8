# DESIGN BRIEF — ml8

**Status: USER-APPROVED DESIGN BRIEF — READY FOR DIRECTOR**

## 1. Overview

**Name:** ml8.
**What:** A statically typed functional language in the ML/OCaml family, with an F#-flavoured surface, for the HC800 computer's RC800 processor. Standalone programs compile to ASMotor assembly source (`.rc8`), assembled by `motorrc8` and linked with `xlink`; the per-program runtime is emitted as ASMotor source too.
**Problem:** HC800 software today is assembly, C (sdcc `rc8` port) and Millfork; there is no ML-family language with type inference targeting the machine as a real systems language.
**Outcome:** A working proof of concept (v1) with pure-functional and systems milestone programs running on the emulator and board.
**Users:** HC800 application programmers who want typed, inferred, functional code with predictable machine costs.

## 2. Goals and Non-Goals

**Goals (v1 PoC)**
- Hindley–Milner type inference, let-polymorphism, monomorphized compilation to unboxed per-type layout.
- Algebraic data types, pattern matching, tuples, lists, first-class curried functions, closures, guaranteed tail calls.
- Reference-counting memory management, no tracing GC; immutable heap values; mutable globals; mutable `bytes` buffers.
- Systems access: a small explicit `raw` module and typed stdlib wrappers over kernel syscalls.
- 8-bit default integer width (`i8`), explicit widths, no implicit conversions.
- Readable generated ASMotor source, runtime included.

**Non-goals (v1):** modules/functors/signatures (essential in v2; must not be precluded), records, or-patterns, guards, exceptions (use `option`/`result`), floats, generic indexed arrays, non-`u8` buffers, hashing/`Map`/`Set`/`sort`/printf-style formatting, local mutable variables and `ref` (planned later; locals immutable in v1), inline assembly, user-defined or overloaded operators.

## 3. Product Requirements

### 3.1 Types
- Primitive: `i8 i16 i32` (signed two's complement), `u8 u16 u32` (unsigned), `char` (distinct 8-bit byte type), `bool`, `unit`. No bare `int`. No floats.
- Composite: tuples, ADTs (`type t = A | B of i8 * string | …`), `list 'a`, `option 'a`, `result 'a 'e` (predefined ADTs; list syntax `[a; b]`; constructors in initial scope).
- `string`: immutable byte sequence. `bytes`: mutable flat byte buffer, no pointer fields. Lengths/indices are `u16`.
- **No implicit conversions**; conversions are explicit stdlib functions.
- Unannotated integer literals default to `i8` when context does not determine width; literals are range-checked against the inferred type.
- `+ - *` wrap (modular). `/` and `mod` truncate toward zero; division by zero is a defined trap. No overflow checks.
- Bitwise: `land lor lxor lsl lsr asr`; `not` is boolean.
- Structural `=`/`<>` on all data types; comparing a type containing a function value is a **static type error**. `< <= > >=` only on scalar types, `char`, and `string` (lexicographic).
- No operator overloading; fixed operator table and precedence.

### 3.2 Functions and evaluation
- Curried functions, application by juxtaposition. Saturated calls compile to direct calls; closures are allocated only for escaping functions or partial applications.
- Strict, left-to-right evaluation; `&&`/`||` short-circuit; sequencing in source order.
- Tail calls guaranteed (self, mutual, indirect) — the loop mechanism.
- Patterns: variables, `_`, literals, tuples, constructor application, nested patterns, `as`; no or-patterns/guards. Matching must be exhaustive; a non-exhaustive match is a compile error.
- `let rec … and …` for recursive/mutually recursive definitions.
- `main : unit -> unit` is the entry point; returning exits to the kernel.

### 3.3 Memory model
- Heap values (ADT/tuple/list cells, closures, `string`, `bytes`) are reference-counted; no tracing GC. Cycles are impossible in v1: heap data is immutable and `bytes` holds no pointers.
- Mutable globals are fixed cells and permanent roots: `let mutable g : t = e`, assignment `g <- e` (decrement old value, retain new). No heap object owns a global cell; closures refer to globals by address.
- Locals are immutable and participate in RC; scope exit releases them.
- Heap lives in a runtime-managed RAM region of compile-time-configured size; allocator bounds are checked per allocation.
- String literals may be shared static data; immutability is the observable contract.

### 3.4 Systems access and I/O
- `raw` module (the only place addresses are dereferenced): `peek8 : u16 -> u8`, `poke8 : u16 -> u8 -> unit`, `addr_of : bytes -> u16`, `syscall` (bare `SYS n` escape with explicit register arguments).
- Stdlib provides typed safe wrappers (`Print`, `File`, `Dir`, `Sys`, …), returning `result` where the syscall can fail.
- **Calling convention:** generated code uses ml8's own internal calling convention, not the standard RC800 one. `extern name : type` declares a hand-written ASMotor routine that follows the standard RC800 convention; the compiler emits an ABI-conformant wrapper for each extern declaration. Stdlib syscall wrappers adapt to the `SYS n` register protocol. No inline assembly.
- Failure behaviour:
  - Heap exhaustion: deterministic runtime trap — fixed message through the debug UART, then `KExit`.
  - Recursion exhaustion: not checked by the language/runtime; the kernel's existing hard error handles stack overflow. Iteration is by tail call; non-tail recursion depth is bounded (order of a hundred frames).

### 3.5 Tools and output
- Emits ASMotor source: program definitions, runtime (startup, heap/allocator, RC primitives, global init, trap handler, syscall wrappers), readable and following RC800 conventions.
- Monomorphization per concrete type with natural unboxed layout (e.g. `list i8` cell = tag byte + one data byte). Instances shared across call sites of the same concrete type; unused instances not emitted. Type errors reported before code generation.

## 4. User Experience — Language Surface

- OCaml/F#-shaped: lowercase values/types, uppercase module names and constructors, `(* *)` comments.
- Declarations: `let f args = e`, `let rec … and …`, `type t = …`, `let mutable g : t = e`; top-level at column 0.
- **F#-style layout blocks:** a block is `let` bindings followed by an expression; the column after `=` sets the block column; `let` or match clause `|` at that column starts the next item; deeper lines continue the expression; lesser indentation closes the block. Explicit `in` remains legal.
- Expressions: `if/then/else/elif` (condition strictly `bool`), `match … with | …`, `fun x -> e`, tuples, lists `[1; 2; 3]`, `()`, literals, `;`.
- Operators: `+ - * / mod`, `= <> < <= > >=`, `&& || not`, `land lor lxor lsl lsr asr`, prelude pipe `|>` (predefined polymorphic function, left-associative). No other precedence changes, no user-defined operators.
- Annotations `(e : t)` optional; inference is the default.
- `extern` declarations, `raw` primitives, `main`.
- **Modules (v2 convention):** capitalised module names (`I8`, `U8`, `List`); qualified access `Module.name`; local open `Module.(expr)` exposes names only within that expression; no bare top-level `open` initially. Per-width conversion modules: inside `I8`, `to_i16 : i8 -> i16`, `of_i16 : i16 -> i8`; likewise every width pair and `Char`. In v1, conversions are flat prelude functions (`i8_to_i16`, …).

## 5. Standard Library (v1)

- `List`: map, filter, fold_left, fold_right, length, append, rev, nth, find, exists, for_all.
- `Option`, `Result`; `String` (length, get, concat, compare, equality, string/bytes conversions); `Bytes` (create, length, get/set, copy, fill); `Char` (classification, `to_u8`/`of_u8`).
- `Print` (`char string i8 i16 i32 u8 u16 u32`, newline via `KCharacterOut`); `Debug.char`/`Debug.string` via UART.
- `File`/`Dir`/`Sys` syscall wrappers.
- Excluded: generic array, `u16` buffers, sorting, hashing, formatting DSL.

## 6. Acceptance Criteria (PoC)

1. **Pure functional milestone:** sort/fold a small list of numbers and print the result — exercises inference, ADTs, pattern matching, closures, monomorphized generics, heap allocation, RC.
2. **Systems milestone:** a utility taking a path from the command line, reading a file into a `bytes` buffer or listing a directory, printing the result — exercises `string`, `bytes`, `result`, `raw`, syscall wrappers, globals.
3. Type inference: unannotated program infers and monomorphizes; mixed widths without conversion is a compile error; non-exhaustive match is a compile error; comparing a function-containing type is a compile error.
4. `list i8` layout is byte-packed; generics compiled per concrete type.
5. Tail-recursive loop runs in O(1) stack; RC returns heap memory between iterations of an allocation loop.
6. Out-of-memory gives the fixed trap message and returns to the kernel; recursion overflow is the kernel's hard error.
7. Generated ASMotor assembles and links with existing tooling; programs run on the emulator and the board.

## 7. Risks and Edge Cases

- RC cost on allocation/non-tail calls must stay visible; avoid needless retains on linear consumption.
- Monomorphization code bloat; per-concrete-type instance sharing is the mitigation.
- Recursion depth is small and unchecked by the runtime; tail-call discipline must be natural and documented.
- Closures: escaping/partial application allocates; over-currying has a visible cost.
- Layout parsing: small deterministic indentation rule; explicit `in`/delimiters are the escape hatch.
- Heap sizing is a per-program runtime concern.
- `bytes` aliasing is intended; `=` on `bytes` is structural content equality.
- Future `ref` can create RC cycles; revisit before it lands.

## 8. Decisions and Assumptions

**User-confirmed:** practical application language; standalone programs; compile to ASMotor source; RC only, immutable heap, mutable globals, `bytes` buffers; modules essential v2 with capitalised names/local open; `result`/`option` over exceptions; explicit widths `i8/i16/i32/u8/u16/u32`, `char` distinct, no implicit conversion; monomorphization; systems/performance focus; OCaml+F# surface (layout blocks, `|>`, optional `in`); stdlib scope; no generic array/`u16` buffers in v1; heap trap, stack overflow left to kernel; structural equality and scalar/char/string ordering; no overloaded operators or user precedence; **internal calling convention (not the standard RC800 ABI), standard ABI only via emitted wrappers for externs/syscalls**; **8-bit values live in the low byte — T or C — of the alternating destination pair**; PoC milestones.

**Designer recommendations in the brief (approved by incorporation):** no records/or-patterns/guards in v1; exhaustive match = compile error; strict left-to-right; trap message via debug UART + `KExit`; `bytes` structural equality; runtime emitted per program; literal default `i8` with range check; `|>` prelude operator.

**Assumptions:** compiler is a standalone tool built in this repo (implementation language Director's choice); runtime links against the kernel's syscall interface; ASMotor toolchain handles 16-bit addressing and banking.

**Outstanding:** default heap size/config mechanism; exact syscall wrapper list; compiler implementation language and internal ABI details (Director).

## 9. Technical Considerations (recommendations from prototype research — non-binding)

The research prototype lives in `../arcaml` (OCaml/dune): `bin/rc8output.ml`, `optimizer/rc8peephole.ml`, `bin/letclosures.ml`, `bin/letdefinitions.ml`, `bin/typeinference.ml`, `bin/rc8modules.ml`.

1. **Expression-target contract.** Every expression is emitted with a destination register class; the operand evaluation uses the alternate class, and operation shapes are selected per destination. Recommended extension for ml8: 16-bit values alternate `FT`/`BC`; 8-bit values live in the low byte, `T` (with `FT` destination) or `C` (with `BC` destination). Because writing a byte invalidates its parent pair, the generator's effect tracking must treat the pair as clobbered (the machine model in `MACHINE-v2.md` is the reference).
2. **Peephole optimisation.** A block-local, fixpoint textual pass over emitted ASMotor source is cheap and effective — the prototype's push/pop elimination (scanning for a write to the saved register or its pair) is the pattern to start from; it also folds `ld ft,hl; jal (hl)` to `jal addr` and similar. Any ported rules must use the true clobber/flag effect table, not the prototype's assumptions (`jal` writing only `ft/hl`, `j` clobbering everything).
3. **Closures.** The prototype's explicit extra-parameter lifting (lambda lifting of statically known definitions) covers saturated direct calls; first-class closures (escaping functions, partial application) need heap closure records (code pointer + captures). The prototype's local-function hoisting and label renaming are reusable techniques.
4. **Monomorphization** generalises the prototype's typed internal operators (`Int16`, `bool`, per-destination-shape code arrays) to arbitrary definitions.
5. **Type inference** in the prototype is expected-type checking, not HM; HM unification and monomorphization are new work.
6. **Prototype limitations not to inherit:** uniform 16-bit values, `DE`-stack parameter passing (fine as an internal choice, not the standard ABI), no effects/RC/ADTs/pattern matching; the parser already has a `Module` AST place. It is OCaml/dune — a reasonable prior, but implementation choice belongs to the Director.

## 10. Handoff Notes for Director

- Preserve §§3–4 semantics and the user-confirmed decisions in §8; do not silently change monomorphization, cycle-free RC, mutable globals, the `raw` boundary, explicit-width/no-conversion typing, internal ABI + wrapper boundary, or byte-in-low-byte register mapping.
- Engineering owns: compiler implementation, internal calling convention details, value representation, runtime/allocator, heap sizing, emitted-code structure, optimiser soundness, test harness.
- Return to the user if you need to change: v2 module support, local mutable/ref plans, exceptions stance, numeric semantics, stdlib contents, failure behaviour, or the ABI boundary.
- `../arcaml` is preliminary research; you may reuse, rework or replace any of it.

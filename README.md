# ml8

ml8 is a statically typed functional language in the ML/OCaml family, with an
F#-flavoured surface, for the HC800 computer's RC800 processor. Standalone
programs compile to self-contained assembly for the HC800 toolchain
(`motorrc8` + `xlink`) and run as NP program images under the HC800 kernel —
on the emulator or the board. The standard library is written in ml8 itself;
a small `raw` namespace plus hand-written runtime primitives provide the
systems boundary. This is a v1 proof of concept.

## Quick example

```ml
(* hello.ml8 *)
let main = fun () -> Print.string "hello\n"
```

`main : unit -> unit` is the required entry point.

## Language at a glance

### Types and type variables

- Built-in types: `i8 i16 i32 u8 u16 u32`, `char` (a distinct 8-bit byte
  type, no arithmetic), `bool`, `unit`, `string` (immutable byte sequence)
  and `bytes` (mutable flat byte buffer). There is no bare `int` and no
  floats.
- Type variables are written `'a`, `'b`, … — the `'` prefix is reserved for
  them: `list 'a`, `option 'a`, `result 'a 'e`, `'a -> 'b`, tuples like
  `i8 * string`.
- Hindley–Milner type inference with let-polymorphism. Type annotations
  `(e : t)` are optional everywhere except `let mutable g : t = e`, where
  the type is required; annotation type variables are ordinary unification
  variables (no higher-rank polymorphism in v1).

### Algebraic data types

- `type t = A | B of i8 * string` — tuple-style fields, applied as
  `B (e1, e2)`; a single-field constructor applies as `C e`; `A` may be
  nullary. A non-nullary constructor must be applied — using it bare is a
  compile error.
- `type … and …` declares recursive or mutually recursive types; types can
  be parametric (`type box 'a = Box of 'a`). Type application is postfix
  (`list 'a`, `option 'a`, `result 'a 'e`).
- Constructor names are uppercase and globally unique (there are no
  user-defined modules in v1).
- Predefined types: `list` (`[]` / `::`), `option` (`None` / `Some`),
  `result` (`Ok` / `Error`) and `sys_error`
  (`Protocol | Timeout | NotAvailable | Format | TooLarge | Other of u8`).

### Pattern matching

- `match e with | p -> e | …`. Patterns: variables, `_`, literals
  (integers including negatives such as `-1`, chars, strings matched by
  content, bools), unit `()`, tuples, constructor application, list/cons
  (`[]`, `[p1; p2]`, `p :: ps`), nested patterns, `p as x`, and optional
  annotations `(p : t)`. There are no or-patterns and no guards.
- Matching must be exhaustive: a non-exhaustive match is a compile error.
  `bool` is enumerable (`true`/`false` arms suffice); integer, `char` and
  string literal domains are not, so those matches require a wildcard.
- Parameter patterns in `let`/`fun` must be irrefutable: a parameter has
  to match every value of its type, so literals, cons patterns and
  non-covering constructors (e.g. `Some x` against `option 'a`) are
  compile errors — bind a variable or `_` and match inside the body. A
  constructor application written in a parameter pattern needs
  parentheses.

### Declarations and functions

- Top-level declarations: `let f args = e`, `let rec … and …` (function
  groups only, top level only in v1), `type … [and …]`,
  `let mutable g : t = e` (annotation required) with assignment `g <- e`,
  and `extern name : type` to call a hand-written routine (scalar types
  only).
- `main : unit -> unit` is the required entry point.
- Functions are curried, applied by juxtaposition, and first-class
  (closures); `fun x -> e` builds one. Tail calls — self, mutual and
  indirect — are guaranteed in constant time.
- A top-level name is in scope only after its declaration (a
  `let rec … and …` group is mutually in scope within itself); local
  shadowing is allowed.

### Expressions and syntax

- Decimal integer literals, `true`/`false`, tuples `(e1, e2)`, lists
  `[1; 2]` with cons `e1 :: e2`, unit `()`, string literals with escapes
  (`\n \r \t \\ \" \0`), char literals (`'a'`), and nested `(* … *)`
  comments.
- `if c then e elif … else e` (the condition must be `bool`; `else` is
  mandatory), `match`, `let … in`, sequencing `e1; e2` (the left operand
  must be `unit`), annotations `(e : t)` and the pipe `|>`.

### Operators and numeric rules

- Arithmetic `+ - * / mod`; bitwise and shift `land lor lxor lsl lsr asr`;
  comparison `= <> < <= > >=` (non-associative — `a = b = c` is a syntax
  error); short-circuiting `&&` / `||`; `not`; unary `-`. Precedence is
  fixed; there are no user-defined or overloaded operators.
- Arithmetic wraps on overflow; `/` and `mod` truncate toward zero.
  Division or mod by zero, heap exhaustion and invalid syscalls are defined
  traps. Shift counts must be in `0..width-1`; an out-of-range count is
  undefined.
- No implicit conversions: widths are explicit through flat conversion
  functions (`i8_to_i16`, `u8_to_char`, …). Unannotated integer literals
  default to `i8`, and literals are range-checked against the inferred
  type; each operator unifies its operands and result into a single
  integer width.
- Structural `=`/`<>` on all non-function data (strings and bytes compare
  by content); comparing a type that contains a function value or a `file`
  handle is a static type error. Ordering `< <= > >=` works on integers,
  `char` and `string` (unsigned-byte lexicographic).

### Layout and namespaces

- F#-style indentation layout: a block is let-bindings followed by an
  expression, delimited by columns; explicit `in` remains a legal escape
  hatch (inside parentheses or on one line).
- Namespaces are compiler-provided only — `List`, `Option`, `Result`,
  `String`, `Bytes`, `Char`, `Print`, `Debug`, `File`, `Dir`, `Sys` and the
  lowercase `raw` boundary — reached as `Module.name`. There are no
  user-defined modules and no `open` in v1.
- Not in v1: records, or-patterns, guards, exceptions, floats, `ref`, local
  mutable variables, local recursive bindings and higher-rank polymorphism.

For the full guide to the language — types and `'a` notation, algebraic
data types, pattern matching, polymorphic functions, `let … in`,
indentation/layout rules, operators and numeric semantics, mutable globals
and interop, the standard library, traps and complete examples — see
[docs/LANGUAGE.md](docs/LANGUAGE.md).

## Building and running

```sh
cargo build                          # builds the compiler → target/debug/ml8
target/debug/ml8 build hello.ml8     # compiles, assembles and links hello.np
```

Stage `hello.np` onto a FAT32 volume and type its name at the kernel's
`Ready.` prompt (emulator or board). Prerequisites: Rust/Cargo, and ASMotor
installed so `motorrc8` and `xlink` are on `PATH`
(`cd asmotor && just install`).

Implementation details — compiler architecture, CLI reference,
testing/verification, technical limitations and repository layout — are in
[docs/IMPLEMENTATION.md](docs/IMPLEMENTATION.md). Future plans (user
modules, local recursion, `ref`, data structures, codegen performance) are
staged in [V2-PLAN.md](V2-PLAN.md).

## Status

- v1 proof of concept: language, compiler and standard library complete.
- Tested on the HC800 emulator (full emulator evidence recorded in the
  repository).
- The manual board spot-check is pending user/hardware execution — no
  emulator substitute is claimed for it.

## Agentic AI note

This project is agentic AI work: the design, implementation, tests, reviews
and documentation were produced by AI agents under a human-directed
multi-agent workflow (Director / Builder / Reviewer roles). The human owner
set the requirements and product decisions and authorized the commits. The
work was independently reviewed before acceptance at every stage. Treat this
as experimental AI-authored code: review it before any production use.

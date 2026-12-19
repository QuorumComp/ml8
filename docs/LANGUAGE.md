# The ml8 language

A complete guide to writing ml8 programs: lexical structure, types and the
`'a` notation, algebraic data types, pattern matching, polymorphic
functions, expressions and control flow, F#-style indentation layout,
operators and numeric semantics, declarations and interop, the standard
library, traps and limitations — finished with a complete worked program.

For building and running programs see the top-level [README](../README.md);
for compiler/CLI/testing details see [IMPLEMENTATION.md](IMPLEMENTATION.md);
for what comes after v1 see the [v2 roadmap](../V2-PLAN.md).

## 1. Overview and reading guide

ml8 is a statically typed functional language in the ML/OCaml family with an
F#-flavoured surface: indentation-sensitive layout blocks, `|>` pipes, and
optional `in`. Types are inferred (Hindley–Milner with let-polymorphism), so
annotations are rarely needed. Programs are standalone: they compile to a
self-contained program image for the HC800 computer's RC800 processor and
run under the HC800 kernel. Every program must declare the entry point:

```ml8
let main : unit -> unit = fun () -> Print.string "hello\n"
```

`main` takes `unit` and returns `unit`; returning from `main` (or calling
`Sys.exit ()`) exits to the kernel.

Conventions used in this guide:

- Code examples are fenced as ```ml8.
- Examples marked **Intentionally invalid** are rejected by the compiler on
  purpose; the actual diagnostic follows each one so you can recognise it.
- Everything else is valid, working ml8. Where an example is part of a
  larger program it says so.
- Type variables are written `'a`, `'b`, …; the leading apostrophe is
  reserved for them (and for char literals — see §2).

A quick map of this document:

| Section | Covers |
|---|---|
| §2 | Comments, identifiers, keywords, literals |
| §3 | Primitive and composite types, `'a` type variables, inference, annotations, equality/ordering |
| §4 | Algebraic data types, recursion, parametric types, predefined types |
| §5 | Pattern matching: pattern forms, exhaustiveness, parameter patterns |
| §6 | Functions: currying, closures, polymorphism, `let rec`, `|>` |
| §7 | Expressions: `if`, `match`, `let … in`, sequencing, assignment, precedence |
| §8 | Indentation layout — the go-to reference for blocks and `in` |
| §9 | Operators and numeric semantics: wrap, division, shifts, conversions |
| §10 | Declarations, top-level scope, mutable globals, `extern`, `main` |
| §11 | Namespaces and the standard library |
| §12 | Traps, memory behaviour, v1 limitations |
| §13 | A complete example program |

## 2. Lexical structure

### Comments

`(* … *)`, nestable:

```ml8
(* a comment *)
let x = 1 (* outer (* nested *) still one comment *)
```

Comments may appear anywhere whitespace can; comment-only lines are ignored
by the layout rules (§8). A `(*` or `*)` inside a string literal is just
text.

### Identifiers

Identifiers are ASCII: a letter or `_` to start, then letters, digits or
`_`. Case carries meaning:

- **lowercase** identifiers name values — functions, variables, globals,
  types;
- **UPPERCASE**-initial identifiers name constructors, namespaces and
  modules (`Red`, `List`, `raw.peek8`'s `raw` is the exception — see §11).

Writing an uppercase-initial name where a value name is expected is a
syntax error:

**Intentionally invalid:**

```ml8
let Foo = 1
```

```text
prog.ml8:1:5: syntax error: unexpected Ctor (expected "rec", "mutable", "Ident")
```

The apostrophe `'` is **not** a legal identifier character — it belongs to
type variables (`'a`) and char literals (`'a'`). `let x' = 1` is a lex
error, not a suffixed name. A leading underscore is an ordinary identifier
character (`let _helper x = x` is fine); by convention a leading underscore
marks a helper that is not meant to be used from outside its file.

### Keywords

The following words are reserved and cannot be used as identifiers:

```text
let  rec  and  in  type  of  mutable  extern  fun  match  with
if   then  elif  else  as  not  mod  land  lor  lxor  lsl  lsr  asr
true  false
```

**Intentionally invalid:**

```ml8
let let = 1
```

```text
prog.ml8:1:5: syntax error: unexpected let (expected "rec", "mutable", "Ident")
```

### Operators and punctuation

Binary: `+ - * / mod`, `land lor lxor lsl lsr asr`, `= <> < <= > >=`,
`&& || |> <- ::`. Prefix/unary: `-` and `not`. Structural punctuation:
`( ) [ ] , ; :` — `:` appears only in type annotations (`(e : t)`,
`let mutable g : t = e`, `extern name : t`, parameter annotations).
There are no user-defined or overloaded operators; precedence is fixed
(§7.6). Note `mod` is a word, not `%`, and there is no `==`/`!=` — equality
is `=` / `<>`.

### Integer literals

Decimal only — no hexadecimal, octal, binary, digit separators or exponent
forms. Writing `0x10` lexes as `0` followed by the identifier `x10`, i.e.
the application `0 x10`, which then fails to typecheck ("the callee must be
a function") — a confusing error to remember if you reach for hex out of
habit.

Literals are range-checked against the integer type they infer to:

**Intentionally invalid:**

```ml8
let big : i8 = 300
```

```text
prog.ml8:1:16: integer literal 300 is out of range for `i8` (-128..127)
```

An unannotated literal defaults to `i8` when nothing else determines its
width (§3.5). Negative integer literals exist as unary minus applied to a
literal (`-1`), and as negative literal *patterns* in matches (§5).

### String literals

Double-quoted sequences of bytes with the escapes `\n` `\r` `\t` `\\` `\"`
`\0`:

```ml8
let s = "tab:\t newline:\n quote:\" backslash:\\ zero:\0"
```

A string literal may not contain a raw newline:

**Intentionally invalid:**

```ml8
let s = "line1
line2"
```

```text
prog.ml8:1:9: lex error: newline in string literal
```

Strings are byte sequences, not Unicode text — there is no encoding layer
in v1. The content of a `string` (or `bytes`) is limited to 65,533 bytes
(a format ceiling); a literal longer than that is a compile error. See
also §12.3.

### Char literals

Single-quoted, exactly one ASCII byte, with the string escapes plus `\'`:

```ml8
let c1 = 'a'
let c2 = '\n'
let c3 = '\''
```

A char literal may not contain a newline, and must be a single ASCII byte.
The lexer distinguishes chars from type variables by the closing quote:
`'a'` (quote, character, quote) is a char literal; `'a` with no closing
quote is the type variable `'a` (§3.3).

### Unit and the empty list

`()` is both the unit value and the unit pattern. `[]` is the empty list
literal. Both are ordinary expressions/patterns like any other.

### Whitespace and layout

Whitespace separates tokens; indentation is *significant* — blocks are
delimited by columns, F#-style. Tabs count as 8 columns. §8 is the full
reference; everything else in this guide uses space indentation and keeps
blocks tidy so the examples read the same everywhere.

## 3. Types and type variables

### 3.1 Primitive types

| Type | Meaning |
|---|---|
| `i8` `i16` `i32` | signed two's-complement integers, 1/2/4 bytes |
| `u8` `u16` `u32` | unsigned integers, 1/2/4 bytes |
| `char` | a single ASCII byte — a *distinct* type: no arithmetic, ordered by byte value |
| `bool` | `true` / `false` |
| `unit` | the single value `()`; the type of side-effecting expressions |
| `string` | immutable sequence of bytes |
| `bytes` | mutable flat byte buffer (no pointer fields) |

There is **no bare `int`**, **no floats** and **no records** in v1. Widths
are always explicit once determined; integer ranges are the usual ones
(`i8`: −128..127, `u16`: 0..65,535, …).

`char` is deliberately not an integer: adding two chars is a type error;
convert with `char_to_u8` / `u8_to_char` (§9.4) when you need the byte.

### 3.2 Composite types

- **Tuples**: `t1 * t2 * …` — values `(e1, e2)`, patterns `(p1, p2)`.
- **Functions**: `t -> u`. Arrow types are right-associative and functions
  are curried: `i8 -> i8 -> i8` means `i8 -> (i8 -> i8)` — a function that
  takes an `i8` and returns another `i8 -> i8`.
- **Predefined parametric types**: `list 'a`, `option 'a`, `result 'a 'e`
  (§4.4).
- **Algebraic data types** you declare yourself (§4).

### 3.3 Type variables: the `'a` notation

A type variable is an apostrophe followed by a short name: `'a`, `'b`,
`'err`, … It stands for "some type, not fixed yet". Two things to keep
straight:

- `'a` — a **type variable** (no closing quote);
- `'a'` — a **char literal** (the character `a`).

Type application is **postfix**: the type comes first, its arguments after,
no angle brackets:

```ml8
let f (xs : list 'a) (o : option 'a) (r : result i8 sys_error) = ()
```

Concrete instances drop the variables: `list i8`, `option char`,
`result bytes sys_error`, `box i8` for your own parametric types (§4.3).

### 3.4 Inference and let-polymorphism

The compiler infers types without annotations. A simple unannotated
function gets a *polymorphic* type — one type variable for the argument
and the same variable for the result:

```ml8
let id x = x          (* infers the polymorphic type 'a -> 'a *)
let use it = (id 1, id true)   (* let-polymorphism: id instantiates at both types *)
```

A binding defined with `let` is generalised: each *use* of it may instantiate
the type variables at a different concrete type (that is what makes
`(id 1, id true)` typecheck). Annotations are optional everywhere:

```ml8
let scale (f : 'a -> 'a) (x : 'a) = f x        (* parameter annotations *)
let identity = ((fun x -> x) : 'a -> 'a)       (* expression annotation — the
                                                  annotated expression is parenthesised *)
```

Annotation type variables are ordinary unification variables scoped to the
enclosing definition — v1 has no rigid type variables and no higher-rank
polymorphism. In practice: annotate when inference needs help (empty
lists, ambiguous widths, `let mutable`), otherwise trust it.

One consequence to be aware of: a polymorphic *value* binding is compiled
separately for each concrete type it is used at. If such a binding's
initializer has side effects, whether (and how often) they run depends on
the emitted uses — don't put effectful initializers in polymorphic bindings;
use a concretely-typed global instead (§12.5).

### 3.5 Integer width defaulting

Integer literals and the arithmetic/bitwise/shift operators are not
width-polymorphic: an operator unifies its operands and its result into a
single integer width. When nothing determines the width, it defaults to
`i8` — at each let-generalisation boundary and when a top-level binding is
finalised. Annotate parameters to get other widths:

```ml8
let f (x : i16) = x + 1   (* f : i16 -> i16 *)
let g x = x + 1           (* g : i8  -> i8   (defaulted) *)
```

Literals are range-checked against the width they infer to (§2), and
mixing widths without an explicit conversion is a compile error (§9.4).

### 3.6 Type annotations

`(e : t)` annotates any expression; parameter annotations
`let f (x : i16) = …` are the same thing written locally. The one place an
annotation is **required** is a mutable global (§10.3):

```ml8
let mutable counter : u16 = 0
```

Patterns accept optional annotations too: `let f (x : i8) = …`,
`match v with | (n : i8) -> …`.

### 3.7 Equality and ordering

- **Structural equality** `=` / `<>` works on all non-function data —
  ADTs compare tag-then-fields recursively, tuples likewise, lists compare
  element-wise. `string` and `bytes` compare **by content**.
- A type that contains a **function value** or the opaque **`file` handle**
  is not equality-safe: comparing two values of such a type is a static
  type error, reported as soon as the concrete type is known.

**Intentionally invalid:**

```ml8
let eq f1 f2 = f1 = f2
let bad = eq (fun x -> x) (fun y -> y)
```

```text
prog.ml8:2:9: this comparison requires an equality-safe type, but `'_ -> '_` is not
```

- **Ordering** `< <= > >=` works on integers, `char` (unsigned byte order)
  and `string` (unsigned-byte lexicographic). It does not work on ADTs,
  tuples, lists, `bool`, `bytes`, or `file` — compare those with `=` / `<>`
  or write your own field-wise comparison.

## 4. Algebraic data types

### 4.1 Declaring types

A type declaration lists its constructors, separated by `|`. Fields are
tuple-style after `of`:

```ml8
type color = Red | Green | Blue
type shape = Point | Rect of i8 * i8 | Circle of i8
```

- `Red`, `Green`, `Blue`, `Point` are **nullary** constructors — values on
  their own.
- `Rect of i8 * i8` has two fields; `Circle of i8` has one.

**Type declarations are single-line in v1** — the whole `type … = … | …`
stays on one line (and a `type … and …` group does too):

**Intentionally invalid:**

```ml8
type shape =
    | Point
    | Rect of i8 * i8
```

```text
prog.ml8:1:12: syntax error: unexpected <block open> (expected "Ctor")
```

### 4.2 Constructing and matching

A constructor with fields is applied — tuple-style parentheses for
multi-field constructors, a bare argument for single-field ones:

```ml8
let r = Rect (3, 4)
let c = Circle 2
let p = Point              (* nullary: no application *)
```

A **non-nullary constructor must be applied** — using it bare as a value
is a compile error:

**Intentionally invalid:**

```ml8
type t = A of i8
let x = A
```

```text
prog.ml8:2:9: constructor `A` takes 1 field(s) — a bare non-nullary constructor is not a value in v1; apply it (e.g. `A e`)
```

Matching destructures with constructor patterns (§5): `Rect (w, h)`,
`Circle r`, `Point`.

Constructor and type names are **globally unique** — v1 has no user-defined
modules (§11), so all constructors live in one namespace. The predefined
constructor names (`None`, `Some`, `Ok`, `Error`, `::`, `[]`) and the
namespace names are therefore effectively reserved: don't redeclare them.

### 4.3 Recursive and mutually recursive types

`type … and …` declares several types at once; they are mutually in scope,
which is how recursion is expressed:

```ml8
type tree = Leaf | Node of tree * tree
type expr = Num of i8 | Add of expr * expr | Neg of expr
type value = VNum of i8 | VText of string and
             printer_state = Ready | Busy
```

(Each `type … and …` group is one line — keep groups compact.) A recursive
*function* over such a type needs `let rec` (§6.4); the type declaration
itself does not.

### 4.4 Parametric types

A type declaration may take type variables:

```ml8
type box 'a = Box of 'a
type pair2 'a 'b = Pair2 of 'a * 'b
```

Instances are written postfix: `box i8`, `pair2 i8 string`. The compiler
infers the instantiation from use:

```ml8
let f (b : box i8) = match b with | Box v -> v
let g = Box "hi"        (* g : box string *)
```

### 4.5 Predefined types

Four types are always in scope, with their constructors in the initial
scope (no import needed) — schematically:

```text
type list    'a     = [] | (infix cons ::)
type option  'a     = None | Some of 'a
type result  'a 'e  = Ok of 'a | Error of 'e
type sys_error       = Protocol | Timeout | NotAvailable | Format
                     | TooLarge | Other of u8
```

- **`list 'a`** — immutable singly-linked list. Literals `[e1; e2; e3]`,
  empty `[]`, cons `e1 :: e2` (right-associative: `1 :: 2 :: []` is
  `1 :: (2 :: [])`). Patterns §5.3.
- **`option 'a`** — `None` or `Some v`; the standard "maybe a value" for
  lookups that can miss (`List.nth`, `String.get`, `List.find`,
  `Sys.read_char`).
- **`result 'a 'e`** — `Ok v` or `Error e`; the standard "either a value or
  an error" for fallible operations. The error type is a parameter, so
  file operations give `result file sys_error` and `bytes` reads give
  `result bytes sys_error`.
- **`sys_error`** — the kernel-error classification used by the `File` and
  `Dir` namespaces: `Protocol`, `Timeout`, `NotAvailable`, `Format`,
  `TooLarge` (a stdlib-level error: path over 255 bytes, or a size over the
  65,533-byte content ceiling) and `Other of u8` (any other kernel code).

There are **no records** in v1 — a record with named fields is a tuple
plus your own constructor names, which is what ADTs give you anyway.

## 5. Pattern matching

### 5.1 Match expressions

The shape of a `match` expression (synopsis):

```text
match e with | p1 -> e1 | p2 -> e2 | …
```

Every arm starts with `|` — **including the first one, even when it sits on
the same line as `with`**:

```ml8
let label n = match n with | 0 -> "zero" | _ -> "many"

let describe code =
    match code with
    | 0 -> "idle"
    | 1 -> "busy"
    | _ -> "other"
```

**Intentionally invalid** (missing the first `|`):

```ml8
let f b = match b with true -> 1 | false -> 2
```

```text
prog.ml8:1:25: syntax error: unexpected true (expected "|")
```

The arms of a multi-line match align on the first arm's `|` column — that
column is the rule, and a line-starting `|` at any other column is a layout
error (§8.4).

### 5.2 Pattern forms

Complete catalogue, all usable in match arms:

| Pattern | Matches | Example |
|---|---|---|
| variable | anything, binds it | `x`, `name` |
| wildcard | anything, binds nothing | `_` |
| integer literal | that integer, including negatives | `0`, `-1` |
| char literal | that character | `'a'`, `'\n'` |
| string literal | a string with that **content** | `"abc"` |
| bool | `true` / `false` | `true` |
| unit | `()` | `()` |
| tuple | component-wise | `(p1, p2)`, `(x, 0)` |
| nullary constructor | that constructor | `None`, `Red`, `[]` |
| single-field constructor | payload, bound inside | `Some x`, `Circle r` |
| multi-field constructor | tuple-style fields | `Rect (w, h)`, `Node (l, r)` |
| empty list | `[]` | `[]` |
| list literal | exact-length list, element-wise | `[p1]`, `[p1; p2]` |
| cons | head/tail split | `p :: ps`, `x :: y :: t` |
| `as` | pattern *and* bind the whole | `Some x as whole` |
| annotation | pattern with type | `(p : i8)` |
| nesting | any combination | `Ok (Some n)`, `Error (Other c)` |

Worked example using most of them:

```ml8
type shape = Point | Rect of i8 * i8 | Circle of i8

let classify s =
    match s with
    | Point -> 0
    | Rect (w, h) -> if w = h then 1 else 2
    | Circle r -> 3

let first_two xs =
    match xs with
    | [] -> "empty"
    | [a] -> "one"
    | [a; b] -> "two"
    | x :: t -> "many"

let inspect o =
    match o with
    | Ok (Some n) -> "ok value"
    | Ok None -> "ok nothing"
    | Error Protocol -> "protocol"
    | Error (Other c) -> "other"
    | Error _ -> "error"

let whole_and_part xs =
    match xs with
    | y :: _ as rest -> List.length rest
    | [] -> 0
```

Notes:

- String patterns match **content**, not identity: `"abc"` matches any
  `string` whose bytes are `a`, `b`, `c`.
- Nested constructor patterns cover the inner shape: `Error Protocol`
  matches only the `Error` arm whose payload is `Protocol`.
- `p as x` binds the *whole matched value* to `x` while still destructuring
  per `p`.
- There are **no or-patterns** (`A | B` inside a pattern) and **no guards**
  (`| p if cond -> …`) in v1. Write separate arms, or bind and use an `if`
  in the arm body.

### 5.3 Exhaustiveness

A `match` must cover every value of the scrutinee's type — a non-exhaustive
match is a **compile error**:

- **ADTs**: every constructor of the type needs an arm (directly or through
  a covering nested/wildcard pattern). Coverage is checked recursively
  through fields: matching `result 'a sys_error` with `Ok _` and
  `Error Protocol` is still missing cases.
- **`bool`** is enumerable: `true`/`false` arms suffice, no wildcard needed.
- **`unit`** is single: one `()` arm suffices.
- **`int`, `char`, `string`** have infinite literal domains — finitely many
  literal arms can never cover them, so such a match **requires a wildcard
  or variable arm**:

**Intentionally invalid:**

```ml8
let f n = match n with
    | 1 -> "one"
    | 2 -> "two"
```

```text
prog.ml8:1:11: non-exhaustive match: literal arms leave values unmatched — a match on an integer, `char` or `string` domain requires a wildcard or variable arm
```

- **Lists** are covered by `[]` plus cons patterns (a cons pattern covers
  any non-empty list; `[p1; p2]` covers exactly length 2, so a wildcard or
  `x :: t`-style arm is still needed for "longer").

A pattern that an earlier arm already covers produces a **warning**
(non-fatal; the program still compiles, and the warning goes to stderr):

```ml8
let f n = match n with
    | _ -> 1
    | 2 -> 2
```

```text
prog.ml8:3:5: warning[redundant-pattern]: this pattern is redundant — an earlier arm already covers everything it matches
```

### 5.4 Parameter patterns must be irrefutable

Patterns in `let`/`fun` **parameter** positions must match *every* value of
the parameter's type — they may fail at runtime nowhere, because there is
no fallback. Variables, `_`, unit `()`, tuples and single-constructor
patterns are irrefutable; literals, cons patterns and non-covering
constructors are not:

**Intentionally invalid:**

```ml8
let f (Some x) = x        (* None does not match *)
let g -1 = 0              (* other integers do not match *)
let h (x :: xs) = x       (* [] does not match *)
```

```text
prog.ml8:1:8: refutable pattern in parameter position — `let` parameters must
match every value of their type (literal, constructor and cons patterns can
fail; bind a variable/wildcard and match inside the body)
```

The idiom is to bind a variable and match inside the body:

```ml8
let unwrap o = match o with
    | Some x -> x
    | None -> 0
```

A constructor pattern *is* allowed when the constructor is the type's only
one (it covers everything):

```ml8
type box 'a = Box of 'a
let f (Box x) = x          (* fine: Box is box 'a's only constructor *)
```

Two dialects, one rule: parameter patterns are separated by whitespace, so
a constructor *application* in a parameter must be parenthesised —
`let f (Box x) = …`, never `let f Box x = …` (which would read as two
parameters). Match-arm patterns have no such ambiguity and allow the bare
greedy form `C p`.

## 6. Functions: polymorphism and higher-order

### 6.1 Definitions and application

Functions are curried; application is juxtaposition, left-associative:

```ml8
let add x y = x + y
let two = add 2          (* partial application: two : i8 -> i8 *)
let sum = add 1 2        (* 3 *)
let piped = 2 |> add 1   (* 3 — the same call, piped *)
```

`fun x -> …` builds function values without a name:

```ml8
let double = fun x -> x * 2
let apply f x = f x
```

A unit parameter is written `()`:

```ml8
let greeting () = Print.string "hello\n"
```

### 6.2 Higher-order functions and closures

Functions are first-class. A closure captures the variables of its
definition scope:

```ml8
let make_adder n = fun x -> x + n
let add5 = make_adder 5
let ten = add5 5          (* 10 *)

let twice f x = f (f x)
let quadruple = twice double
```

Higher-order stdlib functions compose the same way — `List.map`,
`List.filter`, `List.fold_left` and friends all take functions:

```ml8
let doubles xs = List.map (fun x -> x * 2) xs
let big xs = List.filter (fun x -> x > 4) xs
let total xs = List.fold_left (fun acc x -> acc + x) 0 xs
```

### 6.3 Parametric polymorphism

A function whose type contains variables works at every instantiation —
that is ordinary ML-style polymorphism, inferred for free:

```ml8
let id x = x                       (* 'a -> 'a *)
let compose f g x = f (g x)        (* ('a -> 'b) -> ('b -> 'c) -> 'a -> 'c *)
let first_or (d : 'a) (o : option 'a) =
    match o with
    | Some x -> x
    | None -> d
```

Thanks to let-polymorphism (§3.4), one definition serves every type:

```ml8
let both = (id 1, id true, id "text")   (* (i8 * bool * string) *)
```

(Each use compiles to code specialised at that concrete type — you never
pay for a boxed generic at runtime, and the surface stays polymorphic. The
one caveat about *effectful* polymorphic bindings is §12.5.)

### 6.4 `let rec … and …`

Recursion is explicit:

```ml8
let rec fact n = if n <= 1 then 1 else n * fact (n - 1)

let rec even n = if n = 0 then true else odd (n - 1)
and odd n = if n = 0 then false else even (n - 1)
```

Rules for recursive groups in v1:

- **Top level only.** A local `let rec` is a syntax error — hoist the
  function to top level (local recursive bindings are planned for v2).
- **Functions only.** Every group member must be a lambda or a parameter
  abbreviation:

  **Intentionally invalid:**

  ```ml8
  let rec x = 1
  and y = 2
  ```

  ```text
  prog.ml8:1:9: `let rec` member `x` is not a function — group members must be lambdas or parameter abbreviations
  ```

- **Mutually in scope** within their own group; monomorphic within it —
  **polymorphic recursion is rejected**:

  **Intentionally invalid:**

  ```ml8
  let rec loop x = loop [x]
  ```

  ```text
  prog.ml8:1:18: polymorphic recursion is not supported in v1 … `let rec` group members are monomorphic within the group — the recursive reference would have to instantiate at a strictly more general type
  ```

- Members of one group see each other regardless of order; a plain `let`
  referring to a later top-level name is an unknown-name error (§10.2).

### 6.5 Tail calls

Tail calls — self, mutual and through function values — are guaranteed in
constant time. A tail-recursive function is a loop: it never grows the
stack, so it can run unboundedly:

```ml8
let rec count_down n =
    if n = 0 then Print.string "liftoff\n"
    else (Print.i8 n; Print.newline (); count_down (n - 1))
```

Non-tail recursion is bounded to a few dozen nested frames in practice
(§12.4) — prefer tail recursion or stdlib folds (`List.fold_left` and
friends are tail-recursive) for anything that can get deep.

### 6.6 The pipe `|>`

`x |> f` is `f x`; the value flows left-to-right through a pipeline.
`|>` is left-associative and predefined (no import):

```ml8
let process xs =
    xs
        |> List.filter (fun x -> x > 0)
        |> List.map (fun x -> x * x)
        |> List.fold_left (fun acc x -> acc + x) 0
```

(Continuation lines sit deeper than the block column so they continue the
expression — a line at the block column would start a new item; §8.)

It also works with multi-argument applications by giving the function
partially:

```ml8
let s = 40 |> (fun x -> x + 2)      (* 42 *)
```

## 7. Expressions and control flow

### 7.1 `if`

The shape of an `if` expression (synopsis):

```text
if c then e elif c2 then e2 else e3
```

- The condition must be strictly `bool` — no truthiness, no integers as
  conditions.
- `else` is **mandatory**; `if` is an expression (both branches share a
  type):

**Intentionally invalid:**

```ml8
let f c = if c then 1
```

```text
prog.ml8:1:22: syntax error: unexpected end of input (expected "elif", "else")
```

Branch bodies are layout blocks (§8) — a `then`/`else` branch may itself be
bindings-plus-expression:

```ml8
let clamp v lo hi =
    if v < lo then lo
    elif v > hi then hi
    else v
```

### 7.2 `match`

The matching expression of §5. Arms are expressions; the whole `match` has
the unified type of its arms.

### 7.3 Bindings: `let … in` and block form

Two equivalent ways to introduce a local binding:

```ml8
let area w h =
    let w2 = w * w in
    let h2 = h * h in
    w2 + h2
```

```ml8
let area w h =
    let w2 = w * w
    let h2 = h * h
    w2 + h2
```

The first uses explicit `in` (legal inside parentheses or on one line); the
second is the F#-style **block** form: let-bindings followed by a final
expression, delimited by columns. §8 covers the layout rules in full — the
block form is the preferred surface; explicit `in` remains a legal escape
hatch.

### 7.4 Sequencing `;`

`e1; e2` evaluates `e1`, discards its result, then evaluates `e2` (the
value of the sequence). **`e1` must have type `unit`** — sequencing exists
to chain side effects, not to compute:

**Intentionally invalid:**

```ml8
let u = 1; 2
```

```text
prog.ml8:1:9: an integer type was expected here in `e1; e2` — `e1` must have type `unit` (binding RHS), but `unit` is not an integer type
```

Valid use — assignments and `Print` calls are `unit`:

```ml8
let report () =
    (Print.string "name: ";
     Print.string "widget";
     Print.newline ())
```

**Layout caveat:** a `;` may not end a line inside a block — the next line
at the block column starts a new item, and an item must be a binding or the
block's single final expression. Multi-statement sequences therefore go
inside parentheses (as above), or stay on one line:

```ml8
let f () = Print.string "a"; Print.string "b"    (* one line: fine *)
```

```ml8
let f () =
    Print.string "a";
    Print.string "b"                             (* INVALID: dangling `;` at a block line *)
```

```text
prog.ml8:3:5: syntax error: unexpected <item break> (expected "not", "true", "false", "-", "(", "[", "IntLit", "StrLit", "CharLit", "Ident", "Ctor")
```

### 7.5 Assignment `g <- e`

Assigns to a top-level mutable global (§10.3); the expression's type is
`unit`. The right-hand side is evaluated first, then the new value is
stored — so `g <- g + 1` reads the old value. The target must be a bare
top-level mutable-global identifier; anything else is a static type error.
`<-` is non-associative (no chaining):

**Intentionally invalid:**

```ml8
let mutable g : i8 = 0
let mutable h : i8 = 0
let f = g <- h <- 1
```

```text
prog.ml8:3:16: syntax error: unexpected <- (expected "let", "type", "extern", "|>", ";")
```

### 7.6 Precedence and associativity

Tightest to loosest:

| # | Operators | Assoc. | Notes |
|---|---|---|---|
| 1 | application (juxtaposition) | left | arguments are **atoms** — see below |
| 2 | prefix `-`, `not` | — | binds looser than application: `-f x` is `-(f x)` |
| 3 | `* / mod land lor lxor lsl lsr asr` | left | arithmetic and bitwise share one level |
| 4 | `+ -` | left | |
| 5 | `::` | right | `1 :: 2 :: []` = `1 :: (2 :: [])` |
| 6 | `= <> < <= > >=` | **none** | chained comparison `a = b = c` is a syntax error |
| 7 | `&&` | right | short-circuits |
| 8 | `\|\|` | right | short-circuits |
| 9 | `\|>` | left | |
| 10 | `<-` | **none** | assignment; target must be a bare mutable global |
| 11 | `;` | — | lowest |

**Application atoms.** An application's argument must be an atom — a
literal, variable, parenthesised expression or constructor application. A
prefix `-` is *not* an atom, so:

```ml8
let n = 5
let a = n -1        (* parses as n - 1  →  4, subtraction *)
let f x = x + 1
let b = f (-1)      (* f applied to -1  →  0 *)
let c = -f 3        (* unary minus binds looser than application: -(f 3) *)
```

**Expression-level forms need parentheses as operands.** `let … in`, `if`,
`fun` and `match` are whole expressions; as an operand of an operator or
`-`;` they must be parenthesised:

**Intentionally invalid:**

```ml8
let u = 1 + if c then 2 else 3
```

```text
prog.ml8:1:13: syntax error: unexpected if (expected "not", "true", "false", "-", "(", "[", "IntLit", "StrLit", "CharLit", "Ident", "Ctor")
```

Write `1 + (if c then 2 else 3)` instead.

**Greedy tails.** A trailing `;` after an unparenthesised expression-level
form attaches to its *innermost* tail: `if c then a else b; d` parses as
`if c then a else (b; d)`, and `fun x -> e1; e2` as `fun x -> (e1; e2)`.
When in doubt, parenthesise.

Comparisons do not chain: `(a = b) = c` is fine (comparing two `bool`s),
`a = b = c` is a syntax error.

## 8. `let … in` and F#-style indentation (layout reference)

This section is the go-to reference for ml8's layout rules. The short
version: **a block is let-bindings followed by one final expression,
delimited by columns.** Explicit `in` stays legal inside parentheses or on
one line.

### 8.1 Blocks and the block column

After a block-opening `=`, `->`, `then` or `else`, the column of the first
token on the **next** line sets the block's column. Every line at that
column starts the next item — another `let` binding, or the final
expression. Lines **deeper** than the block column continue the current
item; a **lesser** indentation closes the enclosing block(s).

```ml8
let area w h =
    let w2 = w * w
    let h2 = h * h
    w2 + h2
```

The block column is 4 (set by the first token after `=`); the line at
column 4 (`w2 + h2`) is the final expression. Dedenting to column 0 ends
the block and the next declaration follows.

A binding whose right-hand side **starts on the same line** as its `let`
ends at the next line that is at or left of the `let`'s column — deeper
lines continue it:

```ml8
let cont v = v
    + 1
    * 2
```

(`cont v` = `(v + 1) * 2`.) Conversely, two adjacent bare expressions at
the block column are **not** a block — a block has exactly one final
expression:

**Intentionally invalid:**

```ml8
let f =
    g
    h
```

```text
prog.ml8:3:5: syntax error: unexpected <item break> (expected "BlkClose")
```

### 8.2 Nesting

Blocks nest arbitrarily; each opening keyword (`=`, `->`, `then`, `else`)
starts a new block column from its first next-line token:

```ml8
let deep v =
    if v > 0 then
        let w =
            v + 1
        w
    else
        0
```

Inner blocks may dedent partway: the `w` line returns to the `if`-branch's
block column and ends that block; the `else` continues the `if`.

### 8.3 Blank lines, comments, tabs

- Blank and comment-only lines are ignored by layout.
- Indentation counts in columns with **tab stops of 8**; mixing tabs and
  spaces is allowed as long as the columns work out. One tab-indented block
  is exactly an 8-space-indented one.

### 8.4 Match arms and the arm column

For `match … with`, the arm-block column is the column of the **first
arm's `|`** — its textual column when the first arm sits on the `with`
line, or its indentation when the first arm starts on the next line.
Every `|` that **begins a line** must align with that column; a
line-starting `|` at an inconsistent column is a layout error:

```ml8
let describe code =
    match code with
    | 0 -> "idle"
    | 1 -> "busy"
    | _ -> "other"
```

**Intentionally invalid:**

```ml8
let f n =
    match n with
    | 0 -> "zero"
     | 1 -> "one"
    | _ -> "many"
```

```text
prog.ml8:4:6: layout error: match arm '|' at inconsistent column (expected column 5, got 6)
```

Multiple arms on one line are legal, and the arm-column rule constrains
only line-starting `|` tokens:

```ml8
let label n = match n with | 0 -> "zero" | _ -> "many"
```

An arm body is itself a block — bindings plus a final expression, at
whatever column the first body token sets:

```ml8
let arms v =
    match v with
    | 0 ->
        let s = "zero"
        s
    | 1 -> "one"
    | _ ->
        match v with
        | 2 -> "two"
        | _ -> "many"
```

**Greedy arm ownership:** a `|` on the same line as (or after) a nested
`match … with` belongs to the **innermost open match**. In

```ml8
let pick x y =
    match x with
    | 0 -> match y with | 1 -> "a" | _ -> "b"
    | _ -> "c"
```

both inner `|`s arm the inner match; the outer match resumes on a new line
at its own arm column.

Lesser indentation than the arm column closes the match — that is how a
binding continues after a multi-line match:

```ml8
let second_area ss =
    match List.nth ss 1 with
    | Some s -> area s
    | None -> 0
```

### 8.5 Parentheses and brackets suspend layout

Inside `(...)` or `[...]`, layout is suspended: newlines carry no meaning
and you may break lines freely (conventionally aligned). This is the
escape hatch for multi-line sequences and explicit-`in` pipelines:

```ml8
let report s =
    let a = area s in
    (Print.string "area = ";
     Print.i8 a;
     Print.newline ())
```

```ml8
let in_parens_multiline x =
    (let twice = x + x in
     twice * 2)
```

A parenthesised multi-line form is equivalent to its one-line counterpart
— the compiler sees the same expression tree either way.

### 8.6 Explicit `in` as an escape hatch

Explicit `let … in` remains legal everywhere a binding can appear:

- **on one line**: `let u = (let twice = x + x in twice * 2)`;
- **inside parentheses**, broken across lines (§8.5);
- **as a block item**, where each `let … in` line is followed by the next
  item at the same column, and the last line carries the final expression
  without `in`:

```ml8
let u =
    let a = 1 in
    let b = 2 in
    a + b
```

The stdlib sources themselves are written in this explicit style; layout
blocks are the preferred surface for new code. Pick one style per program
and keep it consistent — mixing them is legal but harder to read.

### 8.7 `else` / `elif` are continuations, never items

`else` and `elif` never start a new block item: they close the enclosing
`then`-block of the nearest still-open `if` when they sit exactly at that
block's column. An `else`/`elif` at a deeper column than the enclosing
block's column is accepted as a continuation of the current item —
permissive formatting, no misparse. Align `else`/`elif` with their `if`
by convention:

```ml8
let f c =
    if c then
        1
    else
        2
```

### 8.8 The rules in one list

1. A block is let-bindings followed by exactly one final expression.
2. After `=`, `->`, `then`, `else`: the first token's column on the next
   line opens the block. After `with`: the first arm's `|` column opens
   the arms.
3. A line at the block column starts the next item; deeper lines continue
   the current expression; lesser indentation closes blocks.
4. A same-line RHS ends at the next line at or left of its `let` column.
5. Line-starting `|` must align with the match's arm column; same-line `|`
   arms belong to the innermost open match.
6. Blank/comment-only lines are ignored; tabs count as 8 columns.
7. Parentheses and brackets suspend layout entirely.
8. Explicit `in` is legal (one line, inside parens, or as block items).
9. `else`/`elif` continue the nearest open `if`; they never start an item.
10. Expression-level forms (`let … in`, `if`, `fun`, `match`) need
    parentheses as operator operands; a trailing `;` binds to the
    innermost greedy tail.

## 9. Operators and numeric semantics

### 9.1 Arithmetic

`+ - * / mod` on all integer types (`mod` is the remainder operator,
written as a word). Semantics:

- **Wrap on overflow**, modulo 2^width — two's complement for signed
  types. `127 + 1` on `i8` is `-128`. There are no overflow checks.
- **`/` and `mod` truncate toward zero** (not floor): `7 / 2` = `3`,
  `-7 / 2` = `-3`.
- **Signed `mod` takes the dividend's sign**: `-7 mod 2` = `-1`,
  `7 mod -2` = `1`.
- Corner cases are pinned: `min / -1` wraps to `min`, and `x mod -1` /
  `min mod -1` yields `0`.
- **Division or modulo by zero is a trap** (§12.1) — checked before any
  divide happens, at every width.

### 9.2 Shifts and bitwise operators

`lsl` (left), `lsr` (logical right, zero-fill), `asr` (arithmetic right,
sign-fill) on all integer types; `land`, `lor`, `lxor` bitwise
and/or/xor. They share precedence level 3 with `* / mod` (left).

**Shift counts must be in `0..(width-1)` for the operand's width** — an
out-of-range count is **undefined behaviour**: there is no runtime check
and results are whatever the machine produces. Keep counts in range (the
compiler does not verify this for you).

### 9.3 Boolean and comparison operators

- `not : bool -> bool` (prefix); `&&` and `||` on `bool`, right-associative,
  **short-circuiting** — the right operand is not evaluated when the
  result is already determined.
- Equality `=` / `<>` and ordering `< <= > >=` follow §3.7: structural
  equality on all non-function data (content equality for `string` /
  `bytes`), ordering on integers, `char` and `string` only. Comparisons
  are non-associative — parenthesise to chain.

### 9.4 Conversions — explicit only

**There are no implicit conversions.** An operator or binding never
silently changes width; mixing `i8` and `i16` in one expression is a type
error until you convert explicitly.

The prelude provides a flat conversion function for **every directed pair**
among `{i8, i16, i32, u8, u16, u32}` — 30 functions named
`<source>_to_<target>` — plus the two char bridges:

| from | conversions available |
|---|---|
| `i8` | `i8_to_i16` `i8_to_i32` `i8_to_u8` `i8_to_u16` `i8_to_u32` |
| `i16` | `i16_to_i8` `i16_to_i32` `i16_to_u8` `i16_to_u16` `i16_to_u32` |
| `i32` | `i32_to_i8` `i32_to_i16` `i32_to_u8` `i32_to_u16` `i32_to_u32` |
| `u8` | `u8_to_i8` `u8_to_i16` `u8_to_i32` `u8_to_u16` `u8_to_u32` `u8_to_char` |
| `u16` | `u16_to_i8` `u16_to_i16` `u16_to_i32` `u16_to_u8` `u16_to_u32` |
| `u32` | `u32_to_i8` `u32_to_i16` `u32_to_i32` `u32_to_u8` `u32_to_u16` |
| `char` | `char_to_u8` |

Semantics — all conversions are **total and unchecked** (no traps, no
saturation):

- **Widening extends per the source's signedness**: a signed source
  sign-extends (so `i8_to_u16 (-1)` is `65535`), an unsigned source
  zero-extends. The value is preserved under two's-complement
  reinterpretation.
- **Narrowing truncates** to the low bits/bytes (so `i32_to_u8 300` is
  `44`, and `u8_to_i8 200` is `-56`).
- `char_to_u8` / `u8_to_char` reinterpret the byte; `char` stays a
  distinct type with no arithmetic of its own.

Width selection is yours: annotate a parameter or binding and the literals
and operators around it follow (§3.5).

## 10. Declarations, top-level scope, mutable globals and interop

### 10.1 Top-level declarations

Programs are a sequence of top-level declarations (conventionally at
column 0):

| Form | Purpose |
|---|---|
| `let name args… = e` | value/function binding |
| `let rec name args… = e` … `and …` | mutually recursive function group (§6.4) |
| `type t = …` … `and …` | ADT declaration(s) (§4) |
| `let mutable g : t = e` | mutable global (§10.3) |
| `extern name : t` | hand-written routine import (§10.4) |

`main : unit -> unit` is the required entry point — a missing or wrongly
typed `main` is a compile error.

### 10.2 Scope rules

- Top-level bindings are **initialised in source order**.
- A top-level name is in scope **only after its declaration**. A forward
  reference — an earlier initialiser or function body naming a later
  top-level binding — is a name-resolution error:

  **Intentionally invalid:**

  ```ml8
  let u = v
  let v = 1
  ```

  ```text
  prog.ml8:1:9: unknown name `v`
  ```

  A `let rec … and …` group is the exception: its members are mutually in
  scope within the group, whatever the order.
- **Duplicate top-level value names are an error** (`duplicate top-level
  name`).
- **Local shadowing is allowed**: a `let` inside a block may rebind any
  existing name, including a top-level one.

Function definitions emit code only — defining a function has no side
effects; effects happen when it (or a global initializer) runs.

### 10.3 Mutable globals

A mutable global is a fixed cell declared with `let mutable`; **the type
annotation is required**:

```ml8
let mutable reported : u16 = 0
```

**Intentionally invalid:**

```ml8
let mutable counter = 0
```

```text
prog.ml8:1:13: `let mutable` requires a `: t` type annotation
```

Assignment is `g <- e` (§7.5): type `unit`, right-hand side evaluated
first. The target must be a **bare top-level mutable-global identifier** —
anything else is a static type error:

**Intentionally invalid:**

```ml8
let u = let y = 1 in y <- 2
```

```text
prog.ml8:1:22: cannot assign to local binding `y` — only top-level `let mutable` globals are assignable in v1
```

The same rule rejects the other shapes, each with its own diagnostic:
compound targets (`(g + 1) <- 2` → "assignment target must be a bare
top-level mutable global identifier"), qualified names, and
immutable/function/extern bindings (`f <- 1` where `f` is a plain binding →
"cannot assign to immutable binding `f`"; an `extern` name → "cannot assign
to extern").

Globals are permanent: no heap value owns a global cell, and closures refer
to globals by name (address) — a closure sees later assignments to a
global it captures. There are no local mutable variables and no `ref` in
v1 (§12.6).

### 10.4 `extern` — hand-written routines

`extern name : type` declares a routine you hand-wrote in ASMotor assembly
and link alongside the compiled program:

```ml8
extern my_routine : i8 -> u16 -> i8
```

Rules:

- **Scalar types only** — `i8 u8 i16 u16 i32 u32 char bool unit`:

  **Intentionally invalid:**

  ```ml8
  extern f : bytes -> i8
  ```

  ```text
  prog.ml8:1:12: `bytes` is not a scalar type — extern signatures accept i8 u8 i16 u16 i32 u32 char bool unit only
  ```

- `name` must be a **valid, non-reserved ASMotor identifier** matching the
  symbol your hand-written routine exports — the compiler neither mangles
  names nor diagnoses collisions; you own the namespace.
- Your routine follows the **standard RC800 calling convention** (the
  documented hand-written convention for the toolchain: register/stack
  parameter placement, return in FT/T; the hand-written callee consumes
  its stack parameters before returning). The compiler emits a conformant
  wrapper per declaration — you never see the boundary.
- Pass the extra assembly/object files to the build:
  `ml8 build prog.ml8 my_routines.asm` (they are assembled and linked
  alongside). See [IMPLEMENTATION.md](IMPLEMENTATION.md) for the CLI.
- **There is no inline assembly** in ml8 source.

The `raw` namespace (§11.7) is the built-in equivalent of `extern` for the
systems primitives — prefer it unless you have a genuine hand-written
routine.

## 11. Namespaces and the standard library

### 11.1 Namespaces in v1

Names are reached as `Module.name` — qualified access only, for the
compiler-provided namespaces:

```text
List  Option  Result  String  Bytes  Char  Print  Debug  File  Dir  Sys  raw
```

(`raw` is lowercase — it is the systems boundary, §11.7.) There are **no
user-defined modules and no `open` in v1**; everything else — the prelude
constructors, types, operators and conversion functions — is in the initial
scope unqualified: `None`, `Some`, `Ok`, `Error`, `[]`, `::`, `list`,
`option`, `result`, `sys_error`, all operators, `i8_to_i16` and friends.
User modules are the headline v2 addition (see the [v2
roadmap](../V2-PLAN.md)).

### 11.2 `List` — list operations

All traversals are tail-recursive or accumulator-based — safe for long
lists. Signatures use `list 'a`:

| Function | Signature | Notes |
|---|---|---|
| `map` | `('a -> 'b) -> list 'a -> list 'b` | order-preserving |
| `filter` | `('a -> bool) -> list 'a -> list 'a` | order-preserving |
| `fold_left` | `('b -> 'a -> 'b) -> 'b -> list 'a -> 'b` | tail-recursive; the workhorse loop |
| `fold_right` | `('a -> 'b -> 'b) -> list 'a -> 'b -> 'b` | `f a (f b (f c z))` |
| `length` | `list 'a -> u16` | |
| `append` | `list 'a -> list 'a -> list 'a` | |
| `rev` | `list 'a -> list 'a` | |
| `nth` | `list 'a -> u16 -> option 'a` | index from 0; `None` past the end |
| `find` | `('a -> bool) -> list 'a -> option 'a` | first match |
| `exists` | `('a -> bool) -> list 'a -> bool` | short-circuits |
| `for_all` | `('a -> bool) -> list 'a -> bool` | short-circuits |

### 11.3 `Option` and `Result`

| Function | Signature |
|---|---|
| `Option.map` | `('a -> 'b) -> option 'a -> option 'b` |
| `Option.bind` | `('a -> option 'b) -> option 'a -> option 'b` |
| `Option.is_some` | `option 'a -> bool` |
| `Option.is_none` | `option 'a -> bool` |
| `Option.default` | `'a -> option 'a -> 'a` |
| `Result.map` | `('a -> 'b) -> result 'a 'e -> result 'b 'e` |
| `Result.map_error` | `('e -> 'f) -> result 'a 'e -> result 'a 'f` |
| `Result.bind` | `('a -> result 'b 'e) -> result 'a 'e -> result 'b 'e` |
| `Result.is_ok` | `result 'a 'e -> bool` |
| `Result.is_error` | `result 'a 'e -> bool` |

### 11.4 `String` and `Bytes`

| Function | Signature | Notes |
|---|---|---|
| `String.length` | `string -> u16` | byte length |
| `String.get` | `string -> u16 -> option char` | bounds-checked |
| `String.concat` | `string -> string -> string` | fresh string; over the 65,533-byte ceiling traps OOM (§12.3) |
| `String.compare` | `string -> string -> i8` | −1/0/1, unsigned-byte lexicographic |
| `String.equal` | `string -> string -> bool` | content equality |
| `String.to_bytes` | `string -> bytes` | copy |
| `String.of_bytes` | `bytes -> string` | copy into an immutable string |
| `Bytes.create` | `u16 -> bytes` | zero-filled; `n` over the representable ceiling traps OOM |
| `Bytes.length` | `bytes -> u16` | |
| `Bytes.get` | `bytes -> u16 -> option u8` | bounds-checked |
| `Bytes.set` | `bytes -> u16 -> u8 -> bool` | `true` if written, `false` out of range |
| `Bytes.copy` | `bytes -> bytes` | fresh buffer |
| `Bytes.fill` | `bytes -> u8 -> unit` | fills the whole buffer |

`bytes` buffers are the mutable data of the language (§12.2): aliasing is
intended, and `=` on `bytes` is structural content equality.

### 11.5 `Char`

ASCII-only classification and conversion (signatures):

```text
Char.to_u8 : char -> u8
Char.of_u8 : u8 -> char
Char.is_digit / is_alpha / is_alnum / is_space / is_upper / is_lower : char -> bool
```

### 11.6 `Print`, `Debug`, `Sys`

`Print` writes to the **screen**; `Debug` writes to the **UART debug
channel** (the trap/evidence channel — on the emulator with the UART file
host enabled these characters appear on its stdout).

| Function | Signature | Channel |
|---|---|---|
| `Print.char` | `char -> unit` | screen |
| `Print.string` | `string -> unit` | screen |
| `Print.i8 / i16 / i32 / u8 / u16 / u32` | `<type> -> unit` | screen, decimal |
| `Print.newline` | `unit -> unit` | screen (`'\n'`) |
| `Debug.char` | `char -> unit` | UART |
| `Debug.string` | `string -> unit` | UART |
| `Sys.command_line` | `unit -> list string` | all command-line tokens, **including the program name** |
| `Sys.args` | `unit -> list string` | tokens after the program name |
| `Sys.read_char` | `unit -> option char` | polls one character; `None` if none available |
| `Sys.print_error` | `u8 -> unit` | asks the kernel to print its error code |
| `Sys.kernel_version` | `unit -> (u8 * u8 * u8)` | major/minor/revision |
| `Sys.exit` | `unit -> unit` | exits to the kernel (non-returning) |

Command lines are tokenised by the kernel; empty arguments are not
represented. Paths handed to the kernel are limited to 255 bytes.

### 11.7 `File`, `Dir` and the `file` handle

| Function | Signature |
|---|---|
| `File.open` | `string -> result file sys_error` |
| `File.close` | `file -> unit` |
| `File.read` | `file -> u16 -> result bytes sys_error` |
| `File.read_all` | `string -> result bytes sys_error` |
| `Dir.list` | `string -> result (list (string * u32 * bool)) sys_error` |

Notes:

- `file` is an **opaque handle**: no constructors are exposed, it is not
  equality-safe and not ordered (§3.7). Close what you open.
- `File.read f n` reads up to `n` bytes; success returns exactly
  `min(n, remaining)`; at end-of-file it reports `Error NotAvailable`.
  `File.read f 0` short-circuits to `Ok` of an empty buffer without a
  syscall. `n` above 65,533 gives `Error TooLarge` up front.
- `File.read_all path` opens, reads the whole file and closes; files over
  65,533 bytes give `Error TooLarge`; paths over 255 bytes give
  `Error TooLarge`.
- `Dir.list path` yields `(filename, length, is_dir)` triples.
- Kernel error codes map to `sys_error`: `0 → Protocol`, `1 → Timeout`,
  `3 → NotAvailable`, `4 → Format`, anything else → `Other n`.

### 11.8 `raw` — the systems boundary

The lowercase `raw` namespace is the only place addresses are dereferenced.
It is **unchecked by contract** — the runtime verifies nothing you do
through it:

| Function | Signature | Notes |
|---|---|---|
| `raw.peek8` | `u16 -> u8` | read one byte at an address |
| `raw.poke8` | `u16 -> u8 -> unit` | write one byte at an address |
| `raw.addr_of` | `bytes -> u16` | address of a buffer's first data byte |
| `raw.syscall` | `u8 -> u16 -> u16 -> u16 -> u16` | `(n, FT, BC, DE) → resulting FT`; kernel syscalls 0..18 |

`raw.syscall` with `n` outside 0..18 takes the invalid-syscall trap
(§12.1). `raw.addr_of`'s result is a **borrow**: keep the buffer alive for
as long as you use the address — the compiler cannot check this for you.
Everything else (`File`, `Dir`, `Sys`, `Print`, …) is a typed, checked
wrapper over these primitives; reach for `raw` only when a wrapper does not
exist.

## 12. Traps, memory behaviour and v1 limitations

### 12.1 Traps

ml8 has **no exceptions — ever, by design.** Errors are values: `option`
and `result` for recoverable failures, `sys_error` at the kernel boundary.
Exactly three conditions are **traps**, and all three behave the same way:
the runtime prints a fixed message on the debug UART, restores the entry
state and exits to the kernel. A trapped program does not crash, loop or
corrupt — it terminates, and the kernel prompt returns. There is no way to
catch a trap.

| Trap | Trigger | Message |
|---|---|---|
| division by zero | `/` or `mod` with a zero divisor | `ml8: division by zero` |
| out of memory | any allocation exceeding the available heap | `ml8: out of memory` |
| invalid syscall | `raw.syscall` with `n` outside 0..18 | `ml8: invalid syscall` |

(The debug UART is the evidence channel: on the emulator, launch with the
UART file host (`-u <dir>`) and the trap text appears on the emulator's
stdout. The screen is not the UART channel.)

Recursion-depth overflow is *not* an ml8 trap — the kernel's hard error
handles stack exhaustion (§12.4).

### 12.2 Memory model at user level

- **Heap values are immutable**: ADT instances, tuples, lists, closures and
  `string`s never change after construction. "Mutation" means building a
  new value.
- **Reclamation is automatic** (reference counting): when a value goes out
  of scope and nothing else refers to it, its memory is freed — no GC
  pauses to manage, no manual frees, no leaks from ordinary code.
- **Cycles cannot arise in v1**: heap data is immutable and `bytes` holds
  no pointers, so nothing can reference itself. There is no `ref` and no
  mutable object graph to worry about.
- **Two things are mutable**: top-level `let mutable` globals (§10.3) and
  `bytes` buffers (§11.4). Assigning a global releases the old value;
  `Bytes.set` writes in place. Aliasing a `bytes` buffer is intended and
  visible through every alias.
- Reading a global or passing a value around copies the *reference*, not
  the structure — sharing is the norm; immutability makes it safe.

### 12.3 Heap size and content ceilings

The heap is a fixed region per program — **default 32 KiB**, configurable
at build time with `--heap <bytes>` (values above 65,535 are a compile
diagnostic). It shares the program's small-model RAM pool with globals and
static data, so:

- The largest *allocatable* block depends on both the configured heap and
  the pool layout — an allocation that exceeds what is available takes the
  OOM trap, well below the format ceiling.
- The maximum *representable* `string`/`bytes` content is 65,533 bytes. A
  string literal longer than that is a compile error; `Bytes.create n`
  above it traps OOM regardless of heap size.
- Freed memory is reused by later allocations (allocation loops return
  heap memory); there is no coalescing of adjacent free blocks in v1, so
  heavy mixed-size churn can fragment the heap — size `--heap` with head-
  room when in doubt.

### 12.4 Recursion depth

- **Tail calls are constant-time and unbounded** (§6.5) — tail recursion
  is the iteration mechanism; write loops that way.
- **Non-tail recursion is shallow**: a few dozen nested frames in practice
  (each activation consumes argument/frame cells from a bounded register
  stack). Deep non-tail recursion — a recursive tree walk on a big tree,
  say — exhausts the ring and the kernel raises its hard error. Prefer
  explicit accumulators, tail calls, or the stdlib folds (which are
  tail-recursive throughout).

### 12.5 Effectful polymorphic bindings

A polymorphic top-level binding is compiled separately per concrete use.
Whether an initializer with side effects runs — and how often — depends on
which instances the compiler emits. **Do not rely on effectful polymorphic
top-level initializers**; make startup-effect globals concretely typed
(`let mutable log : list string = []`, not a polymorphic cell).

### 12.6 Not in v1 (exclusions)

Deliberate omissions — each either absent by design or deferred:

- **Exceptions**: never — a permanent decision, not a TODO. Use
  `option`/`result`.
- **Floats**: not in v1 and not planned for v2 (a separate future
  decision).
- **Records**, **or-patterns**, **guards** (in patterns).
- **User-defined modules / `open`** — compiler-provided namespaces only
  (§11.1); v2 adds user modules and local open.
- **Local `let rec`** — recursive groups are top-level only (§6.4); v2
  plans local recursion.
- **Local mutable variables / `ref`** — globals and `bytes` only; v2 plans
  `ref` behind a cycle-strategy gate.
- **Higher-rank polymorphism / rigid type variables** — annotations are
  ordinary unification (§3.4).
- **User-defined or overloaded operators**, precedence changes.
- **Hex/binary/character-grouped literals**, non-decimal integer syntax.
- **Multi-line type declarations**, type aliases.
- **Bare non-nullary constructors as values** (§4.2).
- **Inline assembly** — the `extern` boundary only (§10.4).
- **Generic arrays**, `u16`-index buffers other than `bytes`, sorting,
  hashing, `Map`/`Set`, printf-style formatting in the stdlib — write them
  in ml8 (the acceptance corpus sorts lists in pure ml8) or via `raw`.
- **Shift-count checking**: out-of-range shift counts are undefined, not
  trapped (§9.2).

## 13. A complete example

The full program lives on disk at
[examples/shapes.ml8](examples/shapes.ml8) — ADTs, exhaustive matching, a
polymorphic helper, layout blocks, stdlib combinators and a mutable global,
in one runnable file. (Verified: typechecks, builds to a linked program
image, and runs on the HC800 emulator producing the output shown below.)

```ml8
(* shapes.ml8 — a complete small ml8 program: an algebraic data type,
   exhaustive pattern matching, a polymorphic helper, layout blocks,
   stdlib combinators and a mutable global counter. *)

type shape = Point | Rect of i8 * i8 | Circle of i8

(* The area of one shape — every constructor is covered, so the match
   is exhaustive. Multi-field constructors apply tuple-style, single-
   field ones take their argument directly. *)
let area s =
    match s with
    | Point -> 0
    | Rect (w, h) -> w * h
    | Circle r -> r * r * 3

(* A polymorphic helper: d when the option is None, else the payload.
   The 'a type variables make it work at every element type. *)
let default_to (d : 'a) (o : option 'a) =
    match o with
    | Some x -> x
    | None -> d

(* The second shape's area, using the stdlib List/Option combinators —
   List.nth gives an option, Option.map applies area inside it, and
   default_to turns the result into a plain i8. *)
let second_area (ss : list shape) =
    default_to 0 (Option.map area (List.nth ss 1))

(* How many shapes have been reported — a mutable global. The type
   annotation on `let mutable` is required. *)
let mutable reported : u16 = 0

(* Report one shape: bump the counter, then print. A multi-statement
   sequence lives inside parentheses (a `;` may not end a block line —
   see §7.4/§8 of LANGUAGE.md). *)
let report s =
    let a = area s in
    (reported <- reported + 1;
     Print.string "area = ";
     Print.i8 a;
     Print.newline ())

let main : unit -> unit = fun () ->
    let shapes = [Rect (3, 4); Circle 2; Point] in
    let _all = List.map report shapes in
    (Print.string "total = ";
     Print.i8 (List.fold_left (fun acc s -> acc + area s) 0 shapes);
     Print.newline ();
     Print.string "second = ";
     Print.i8 (second_area shapes);
     Print.newline ();
     Print.string "reported = ";
     Print.u16 reported;
     Print.newline ())
```

Building it (from the `ml8` directory, with ASMotor installed):

```sh
ml8 build docs/examples/shapes.ml8    # → shapes.np; stage onto a disk image and run
```

Console output on the HC800 emulator:

```text
shapes.np
area = 12
area = 12
area = 0
total = 24
second = 12
reported = 3
Ready.
```

What the example shows, section by section: the single-line ADT with
nullary and fielded constructors (§4), tuple-style and single-field
constructor application plus exhaustive `match` (§5), the `'a`-annotated
polymorphic helper (§3.3/§6.3), postfix type application `list shape`
(§3.3), the required `let mutable` annotation and `<-` assignment
(§10.3), layout blocks with same-line RHS and parenthesised multi-statement
sequences (§7.4/§8), `let … in` bindings, `List`/`Option` combinators
(§11), and the mandatory `main : unit -> unit` entry point (§10.1).

## Further reading

- [README](../README.md) — what ml8 is, building and running programs.
- [docs/IMPLEMENTATION.md](IMPLEMENTATION.md) — compiler architecture, CLI
  reference, testing and verification records, repository layout, v1
  limitations in full.
- [V2-PLAN.md](../V2-PLAN.md) — the roadmap after v1: user modules and
  local open, local recursion, `ref`, data structures, codegen performance.
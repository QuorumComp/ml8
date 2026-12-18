//! Normative layout pass (DESIGN-BRIEF §4 "F#-style layout blocks",
//! IMPLEMENTATION-PLAN M1 task 4).
//!
//! The pass consumes the lexer's token stream and emits the annotated token
//! stream the LALRPOP parser consumes: real tokens (spans preserved) plus
//! four synthetic markers —
//!
//! - `BlkOpen` / `BlkClose`: layout blocks opened by a line-ending `=`,
//!   `->`, `then` or `else` (block column = the first token's column on the
//!   next line) and closed by dedent or EOF;
//! - `ItemBreak`: an item boundary inside a block — inserted before a new
//!   item that starts at the block column, so a completed item can never
//!   absorb the next item's first atom as an application argument;
//! - `ArmsClose`: ends a `match` arm region when it is closed (dedent below
//!   the arm column, or EOF). Parenthesised matches suspend layout and get
//!   no markers at all.
//!
//! Rules implemented (brief §4, normative):
//! - For a block-opening `=`/`->`/`then`/`else`, the column of the first
//!   token on the NEXT line sets the block column (a same-line RHS opens no
//!   block; such a binding ends at the next line at or left of its `let`
//!   column, which the column comparisons below deliver).
//! - For `with`, the arm-block column is the column of the FIRST arm's `|`:
//!   its textual column when the first arm sits on the same line as `with`,
//!   its indentation when the first arm starts on the next line.
//! - A line at the block column starts the next item; deeper lines continue
//!   the current expression; lesser indentation closes the block(s).
//! - Blank and comment-only lines are ignored (they carry no tokens).
//! - Indentation is columns with tab stops of 8 (via [`Lines`]).
//! - Parens/brackets suspend layout entirely (no markers, no column logic
//!   while the depth is > 0).
//! - Explicit `in` remains legal (a plain token; the grammar accepts an
//!   `ItemBreak` after `in`).
//! - `|` starts the next arm of the enclosing `match`: multiple arms on one
//!   line are legal; the column rule constrains only line-starting `|`
//!   tokens — such a `|` must align with the arm-block column, and a
//!   line-starting `|` at an inconsistent (deeper) column is a LAYOUT ERROR
//!   here, so it can never be mistaken for anything else. Lesser indentation
//!   closes the match.
//!
//! Pinned corner decisions (reported to the Director; no silent deviation):
//! - A line-starting `else`/`elif` closes the top `then`-block only when the
//!   block column matches AND that block is the then-branch of the nearest
//!   still-open `if` (the pass tracks open `if`s); otherwise the keyword
//!   continues the current item (nested `if … else` inside a block body).
//! - A line-starting `with` never closes a block and never takes an
//!   ItemBreak: it continues the enclosing (possibly multi-line) `match`.
//! - A non-`|` token starting a line at the arm column gets an `ItemBreak`
//!   (forcing a grammar error instead of a silent misparse); a line-starting
//!   `|` deeper than the arm column is a hard layout error.
//! - A pending block (opened at end of line) takes its column from the next
//!   content line whatever the enclosing columns are; degenerate inputs then
//!   fail in the grammar.
//! - Type declarations are single-line items: a line-ending `=` after
//!   `type …` still opens a block, which the grammar rejects (multi-line ADT
//!   listings are not part of the brief's surface).

use crate::lexer::{LexedTok, Tok};
use crate::span::{Lines, Span};

/// A layout-rule violation (currently only: line-starting `|` at an
/// inconsistent column).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LayoutError {
    pub span: Span,
    pub msg: String,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    /// Block opened by a line-ending `=` (a binding RHS).
    LetRhs,
    /// Block opened by a line-ending `then`.
    Then,
    /// Block opened by a line-ending `else`.
    Else,
    /// Block opened by a line-ending `->` (fun body / arm body).
    Fun,
    /// A `match` arm region (opened by `with`).
    Arms,
}

struct Block {
    kind: Kind,
    /// `None` until the first content line after the opening token sets it.
    col: Option<usize>,
    /// For `Then`: the pending-if id this then-branch belongs to (an
    /// `else`/`elif` may close this block only for that if).
    awaiting: Option<usize>,
    /// The paren/bracket depth at which the block was pushed. Arm regions
    /// pushed at depth > 0 carry no column enforcement (layout is suspended
    /// inside brackets); they are closed by the matching closer, which emits
    /// their `ArmsClose` so the grammar always sees one per arm region.
    depth: usize,
}

struct Pass<'src, 'a> {
    out: Vec<(usize, Tok<'src>, usize)>,
    stack: Vec<Block>,
    /// Paren/bracket depth; layout is suspended while > 0.
    depth: usize,
    /// Stack of open `if` ids (pushed on `if`, consumed by `else`/`elif`).
    pending_ifs: Vec<usize>,
    next_if: usize,
    lines: &'a Lines,
    src: &'src str,
}
impl<'src, 'a> Pass<'src, 'a> {
    fn emit(&mut self, tok: Tok<'src>, span: Span) {
        self.out.push((span.start, tok, span.end));
    }

    fn emit_marker(&mut self, tok: Tok<'src>, span: Span) {
        self.out.push((span.start, tok, span.end));
    }

    fn col_of(&self, offset: usize) -> usize {
        self.lines.col_of_slice(self.src, offset)
    }

    fn line_of(&self, offset: usize) -> usize {
        self.lines.line_of(offset)
    }

    /// True when the token at `idx` is the last on its line.
    fn last_on_line(&self, lexed: &[LexedTok<'src>], idx: usize) -> bool {
        match lexed.get(idx + 1) {
            None => true,
            Some(nx) => self.line_of(nx.span.start) != self.line_of(lexed[idx].span.start),
        }
    }

    /// Push a pending block for a line-ending opener and emit its `BlkOpen`
    /// marker (arm regions carry no open marker).
    fn push_opener(&mut self, kind: Kind, opener: &LexedTok<'src>, with_col: Option<usize>) {
        let depth = self.depth;
        self.stack.push(Block {
            kind,
            col: with_col,
            awaiting: if kind == Kind::Then { self.pending_ifs.last().copied() } else { None },
            depth,
        });
        if kind != Kind::Arms {
            let span = opener.span;
            self.emit_marker(Tok::BlkOpen, span);
        }
    }
}

/// Run the layout pass. Returns the annotated triple stream
/// `(start_offset, token, end_offset)` for the parser.
pub fn layout<'src, 'a>(
    lexed: &[LexedTok<'src>],
    src: &'src str,
    lines: &'a Lines,
) -> Result<Vec<(usize, Tok<'src>, usize)>, LayoutError> {
    let mut p = Pass {
        out: Vec::with_capacity(lexed.len() + 16),
        stack: Vec::new(),
        depth: 0,
        pending_ifs: Vec::new(),
        next_if: 0,
        lines,
        src,
    };

    let n = lexed.len();
    let mut i = 0;
    let mut cur_line: Option<usize> = None;

    while i < n {
        let line = p.line_of(lexed[i].span.start);
        if cur_line != Some(line) {
            // ---- line-start processing (layout suspended inside brackets) ----
            cur_line = Some(line);
            if p.depth == 0 {
                let c = p.col_of(lexed[i].span.start);
                let first = &lexed[i].tok;
                let lead_span = lexed[i].span;

                // 1. Pending top takes this line as its first item.
                let pending_set = matches!(p.stack.last(), Some(b) if b.col.is_none());
                if pending_set {
                    if let Some(top) = p.stack.last_mut() {
                        top.col = Some(c);
                    }
                } else {
                    // 2. Dedent: close blocks whose column is deeper than c.
                    // (Copy the top's fields before popping: the borrow of the
                    // stack must not outlive the mutation.)
                    loop {
                        let closes = p.stack.last().is_some_and(|t| matches!(t.col, Some(tc) if tc > c));
                        if !closes {
                            break;
                        }
                        let was_arms = p.stack.last().map(|t| t.kind == Kind::Arms).unwrap_or(false);
                        p.stack.pop();
                        let marker = if was_arms { Tok::ArmsClose } else { Tok::BlkClose };
                        p.emit_marker(marker, lead_span);
                    }
                    // 3. Item logic for the line's first token. (Copy the top
                    // block's fields first: closing a then-block below mutates
                    // the stack.)
                    let top_fields = p.stack.last().map(|b| (b.kind, b.col, b.awaiting));
                    let mut suppress_break = false;
                    let mut hard_error_col: Option<usize> = None;
                    if let Some((top_kind, top_col, top_awaiting)) = top_fields {
                        if matches!(first, Tok::Else | Tok::Elif | Tok::With) {
                            // Continuation keyword: never a new item.
                            if matches!(first, Tok::Else | Tok::Elif) {
                                // Close the top then-block iff it is the then-branch
                                // of the nearest still-open if and sits at column c.
                                if let Some(nearest) = p.pending_ifs.last().copied() {
                                    if top_kind == Kind::Then
                                        && top_col == Some(c)
                                        && top_awaiting == Some(nearest)
                                    {
                                        p.stack.pop();
                                        p.emit_marker(Tok::BlkClose, lead_span);
                                    }
                                }
                            }
                            suppress_break = true;
                        } else if top_kind == Kind::Arms {
                            if matches!(first, Tok::Pipe) {
                                if top_col == Some(c) {
                                    // New arm aligned with the arm column.
                                    suppress_break = true;
                                } else {
                                    // Line-starting `|` deeper than the arm column:
                                    // inconsistent — a syntax error per brief §4.
                                    hard_error_col = top_col;
                                }
                            } else if top_col == Some(c) {
                                // Non-`|` at the arm column: force a grammar error
                                // rather than silently misparsing.
                                suppress_break = false;
                            } else {
                                // Deeper than the arm column: continuation of the
                                // arm body.
                                suppress_break = true;
                            }
                        } else if top_col == Some(c) {
                            // New item at the block column.
                            suppress_break = false;
                        } else {
                            // Deeper than the block column: continuation.
                            suppress_break = true;
                        }
                    }
                    // stack empty → top level: declarations are keyword-delimited,
                    // no ItemBreak is inserted.
                    if let Some(expected) = hard_error_col {
                        return Err(LayoutError {
                            span: lead_span,
                            msg: format!(
                                "match arm '|' at inconsistent column (expected column {}, got {})",
                                expected + 1,
                                c + 1
                            ),
                        });
                    }
                    if !suppress_break && !p.stack.is_empty() {
                        p.emit_marker(Tok::ItemBreak, lead_span);
                    } else if p.stack.is_empty()
                        && c == 0
                        && !matches!(
                            first,
                            Tok::Let
                                | Tok::Type
                                | Tok::Extern
                                | Tok::And // `let rec … and …` / `type … and …` group members
                                | Tok::Else
                                | Tok::Elif
                                | Tok::With
                        )
                    {
                        // Top level: a column-0 line that cannot start a
                        // declaration would otherwise be silently absorbed
                        // into the previous declaration's greedy RHS
                        // (`let x = 1` ⏎ `x + 2` → `let x = (1 x) + 2`);
                        // force a grammar error instead. Declaration
                        // keywords need no marker; deeper lines are
                        // continuations (the brief's rule) and stay
                        // unmarked.
                        p.emit_marker(Tok::ItemBreak, lead_span);
                    }
                }
            }
        }

        let lt = &lexed[i];
        let tok = lt.tok.clone();
        let span = lt.span;

        // ---- closer-triggered arm-region pops (before emitting the closer):
        // an arm region pushed inside brackets is closed by the matching
        // closer, which emits its mandatory `ArmsClose` first ----
        if matches!(lt.tok, Tok::RParen | Tok::RBrack) && p.depth > 0 {
            let new_depth = p.depth - 1;
            loop {
                let qualifies = p.stack.last().is_some_and(|t| {
                    t.kind == Kind::Arms && t.depth > 0 && new_depth < t.depth
                });
                if !qualifies {
                    break;
                }
                p.stack.pop();
                p.emit_marker(Tok::ArmsClose, span);
            }
        }

        // ---- emit the token itself ----
        p.emit(tok, span);

        // ---- bracket depth ----
        match lt.tok {
            Tok::LParen | Tok::LBrack => p.depth += 1,
            Tok::RParen | Tok::RBrack => p.depth = p.depth.saturating_sub(1),
            _ => {}
        }

        // ---- pending-if bookkeeping (global: brackets pair locally) ----
        match lt.tok {
            Tok::If => {
                p.pending_ifs.push(p.next_if);
                p.next_if += 1;
            }
            Tok::Else | Tok::Elif => {
                p.pending_ifs.pop();
                if lt.tok == Tok::Elif {
                    // `elif` carries its own `if`.
                    p.pending_ifs.push(p.next_if);
                    p.next_if += 1;
                }
            }
            _ => {}
        }

        // ---- block openers ----
        // `with` pushes an arm region at ANY depth: inside brackets the
        // region carries no column enforcement, but the matching closer
        // still emits its `ArmsClose` (the grammar requires one per arm
        // region). The other openers push only at depth 0 (layout is
        // suspended inside brackets) and only at end of line.
        match lt.tok {
            Tok::With => {
                // Arm column: the first arm's `|` — textual column when it
                // sits on this same line, else set by the next content line.
                let same_line_pipe = lexed.get(i + 1).is_some_and(|nx| {
                    p.line_of(nx.span.start) == p.line_of(lt.span.start) && nx.tok == Tok::Pipe
                });
                if same_line_pipe {
                    let nx = &lexed[i + 1];
                    let col = p.col_of(nx.span.start);
                    p.push_opener(Kind::Arms, lt, Some(col));
                } else {
                    p.push_opener(Kind::Arms, lt, None);
                }
            }
            _ if p.depth == 0 && p.last_on_line(lexed, i) => {
                match lt.tok {
                    Tok::Eq => p.push_opener(Kind::LetRhs, lt, None),
                    Tok::Arrow => p.push_opener(Kind::Fun, lt, None),
                    Tok::Then => p.push_opener(Kind::Then, lt, None),
                    Tok::Else => p.push_opener(Kind::Else, lt, None),
                    _ => {}
                }
            }
            _ => {}
        }

        i += 1;
    }

    // ---- EOF: close everything still open ----
    let eof = Span::at(src.len());
    while let Some(top) = p.stack.pop() {
        let marker = if top.kind == Kind::Arms { Tok::ArmsClose } else { Tok::BlkClose };
        p.emit_marker(marker, eof);
    }

    Ok(p.out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lexer::lex;

    /// Render the annotated stream as a compact string for assertions:
    /// token names for real tokens, `<open>`/`<close>`/`<brk>`/`<arms>` for
    /// markers; data payloads elided.
    fn stream(src: &str) -> String {
        let lines = Lines::new(src);
        let lexed = lex(src).expect("lex failed");
        let out = layout(&lexed, src, &lines).expect("layout failed");
        let mut s = String::new();
        for (_, tok, _) in &out {
            if !s.is_empty() {
                s.push(' ');
            }
            let piece: String = match tok {
                Tok::IntLit(n) => (*n).to_string(),
                Tok::StrLit(_) => "str".to_string(),
                Tok::CharLit(_) => "char".to_string(),
                Tok::Ident(n) => (*n).to_string(),
                Tok::Ctor(n) => (*n).to_string(),
                Tok::TyVar(n) => format!("'{n}"),
                Tok::Underscore => "_".to_string(),
                Tok::BlkOpen => "<open>".to_string(),
                Tok::BlkClose => "<close>".to_string(),
                Tok::ItemBreak => "<brk>".to_string(),
                Tok::ArmsClose => "<arms>".to_string(),
                other => box_name(other).to_string(),
            };
            s.push_str(&piece);
        }
        s
    }

    fn box_name(t: &Tok) -> &'static str {
        // Small helper to keep `stream` readable without a giant match here.
        match t {
            Tok::Let => "let",
            Tok::Rec => "rec",
            Tok::And => "and",
            Tok::In => "in",
            Tok::Type => "type",
            Tok::Of => "of",
            Tok::Mutable => "mutable",
            Tok::Extern => "extern",
            Tok::Fun => "fun",
            Tok::Match => "match",
            Tok::With => "with",
            Tok::If => "if",
            Tok::Then => "then",
            Tok::Elif => "elif",
            Tok::Else => "else",
            Tok::As => "as",
            Tok::Not => "not",
            Tok::Mod => "mod",
            Tok::Land => "land",
            Tok::Lor => "lor",
            Tok::Lxor => "lxor",
            Tok::Lsl => "lsl",
            Tok::Lsr => "lsr",
            Tok::Asr => "asr",
            Tok::True => "true",
            Tok::False => "false",
            Tok::Plus => "+",
            Tok::Minus => "-",
            Tok::Star => "*",
            Tok::Slash => "/",
            Tok::AssignOp => "<-",
            Tok::Arrow => "->",
            Tok::PipeGt => "|>",
            Tok::ColonColon => "::",
            Tok::Colon => ":",
            Tok::AmpAmp => "&&",
            Tok::PipePipe => "||",
            Tok::Pipe => "|",
            Tok::Eq => "=",
            Tok::Ne => "<>",
            Tok::Lt => "<",
            Tok::Le => "<=",
            Tok::Gt => ">",
            Tok::Ge => ">=",
            Tok::Semi => ";",
            Tok::Comma => ",",
            Tok::Dot => ".",
            Tok::LParen => "(",
            Tok::RParen => ")",
            Tok::LBrack => "[",
            Tok::RBrack => "]",
            _ => "?",
        }
    }

    fn err_stream(src: &str) -> LayoutError {
        let lines = Lines::new(src);
        let lexed = lex(src).expect("lex failed");
        match layout(&lexed, src, &lines) {
            Err(e) => e,
            Ok(_) => panic!("expected layout error for {src:?}"),
        }
    }

    // ---- brief §4 normative example 1: let-block ----

    #[test]
    fn let_block_snippet() {
        let src = "\
let area w h =
    let w2 = i8_to_i16 w
    let h2 = i8_to_i16 h
    w2 * h2
";
        assert_eq!(
            stream(src),
            "let area w h = <open> let w2 = i8_to_i16 w <brk> let h2 = i8_to_i16 h <brk> w2 * h2 <close>"
        );
    }

    #[test]
    fn same_line_rhs_no_block() {
        let src = "let f x = x + 1\n";
        assert_eq!(stream(src), "let f x = x + 1");
    }

    #[test]
    fn same_line_rhs_continues_deeper() {
        // `+ 2` deeper than the let column continues the same-line RHS:
        // no ItemBreak (the brief: deeper lines continue the expression).
        let src = "\
let f = g 1
    + 2
";
        assert_eq!(stream(src), "let f = g 1 + 2");
    }

    #[test]
    fn same_line_rhs_ends_at_let_column() {
        // `+ 2` at the let column (0) ends the binding; it starts a new
        // top-level item. A column-0 line that cannot start a declaration
        // gets an ItemBreak, so the grammar rejects the dangling operator
        // explicitly (parse-level negative) instead of absorbing it.
        let src = "\
let f = g 1
+ 2
";
        assert_eq!(stream(src), "let f = g 1 <brk> + 2");
    }

    // ---- brief §4 normative example 2: next-line match arms ----

    #[test]
    fn match_next_line_arms() {
        let src = "\
let describe code =
    match code with
    | 0 -> \"idle\"
    | 1 -> \"busy\"
    | _ -> \"other\"
";
        assert_eq!(
            stream(src),
            "let describe code = <open> match code with | 0 -> str | 1 -> str | _ -> str <arms> <close>"
        );
    }

    // ---- brief §4 normative example 3: inline multi-arm match ----

    #[test]
    fn match_inline_arms() {
        let src = "let label n = match n with | 0 -> \"zero\" | _ -> \"many\"\n";
        assert_eq!(
            stream(src),
            "let label n = match n with | 0 -> str | _ -> str <arms>"
        );
    }

    #[test]
    fn match_inline_first_arm_then_misaligned_next_line() {
        // First arm's `|` has a textual column (mid-line); a line-starting
        // `|` at another column closes the arm region (dedent) and lands as
        // an ItemBreak'd item — a syntax error at the parse level (covered
        // by the negative fixtures), never a silent misparse.
        let src = "\
let f =
    match n with | 0 -> \"zero\"
    | _ -> \"many\"
";
        assert_eq!(
            stream(src),
            "let f = <open> match n with | 0 -> str <arms> <brk> | _ -> str <close>"
        );
        assert!(crate::parse_program(src).is_err());
    }

    // ---- brief §4 normative example 4: explicit in ----

    #[test]
    fn explicit_in_parens() {
        let src = "\
let scale x =
    (let twice = x + x in
     twice * 2)
";
        // Parens suspend layout: no markers inside.
        assert_eq!(stream(src), "let scale x = <open> ( let twice = x + x in twice * 2 ) <close>");
    }

    #[test]
    fn explicit_in_one_line() {
        assert_eq!(stream("let f = let x = 1 in x + 1"), "let f = let x = 1 in x + 1");
    }

    #[test]
    fn explicit_in_across_block_items() {
        let src = "\
let f =
    let x = 1 in
    x
";
        assert_eq!(stream(src), "let f = <open> let x = 1 in <brk> x <close>");
    }

    // ---- nested blocks / dedents ----

    #[test]
    fn nested_blocks_dedent() {
        let src = "\
let f x =
    if x then
        let y = 1
        y
    else
        2
";
        assert_eq!(
            stream(src),
            "let f x = <open> if x then <open> let y = 1 <brk> y <close> else <open> 2 <close> <close>"
        );
    }

    #[test]
    fn dedent_closes_multiple_blocks() {
        let src = "\
let f =
    let g =
        1
h
";
        // `h` at column 0 closes both blocks.
        assert_eq!(stream(src), "let f = <open> let g = <open> 1 <close> <close> <brk> h");
    }

    #[test]
    fn deeper_line_continues_expression() {
        let src = "\
let f =
    f a
      b
";
        assert_eq!(stream(src), "let f = <open> f a b <close>");
    }

    #[test]
    fn item_break_prevents_absorption() {
        // Without the ItemBreak, `f` (binding RHS) would absorb `y` as an
        // application argument.
        let src = "\
let f =
    let x = f
    y
";
        assert_eq!(stream(src), "let f = <open> let x = f <brk> y <close>");
    }

    // ---- tabs / blank & comment lines ----

    #[test]
    fn tab_stops_of_eight() {
        let src = "\
let f =
\tlet x = 1
\tx
";
        // A tab stops at column 8: both lines are at the block column 8.
        assert_eq!(stream(src), "let f = <open> let x = 1 <brk> x <close>");
    }

    #[test]
    fn tab_then_spaces_mismatch_is_a_new_deeper_item() {
        // tab (col 8) then 4 spaces → col 12 > 8: continuation, not a new item.
        let src = "\
let f =
\tlet x = 1
\t    + 2
";
        assert_eq!(stream(src), "let f = <open> let x = 1 + 2 <close>");
    }

    #[test]
    fn blank_and_comment_only_lines_ignored() {
        let src = "\
let f =
    (* comment *)

    let x = 1

    (* another *)
    x
";
        assert_eq!(stream(src), "let f = <open> let x = 1 <brk> x <close>");
    }

    #[test]
    fn trailing_comment_on_code_line_ignored() {
        let src = "\
let f =
    let x = 1 (* tail *)
    x
";
        assert_eq!(stream(src), "let f = <open> let x = 1 <brk> x <close>");
    }

    // ---- parentheses / brackets suspend layout ----

    #[test]
    fn parens_suspend_layout_multiline() {
        let src = "\
let f =
    g (a
       + b)
";
        assert_eq!(stream(src), "let f = <open> g ( a + b ) <close>");
    }

    #[test]
    fn brackets_suspend_layout_multiline() {
        let src = "\
let xs =
    [1;
     2;
     3]
";
        assert_eq!(stream(src), "let xs = <open> [ 1 ; 2 ; 3 ] <close>");
    }

    #[test]
    fn paren_suspended_match_emits_arms_close_at_closer() {
        // Layout is suspended inside the parens (no column checks, no Breaks),
        // but the arm region still closes with an ArmsClose before the `)` so
        // the grammar (mandatory ArmsClose per match) accepts it.
        let src = "(match x with | A -> 1\n          | B -> 2)";
        assert_eq!(stream(src), "<brk> ( match x with | A -> 1 | B -> 2 <arms> )");
    }

    #[test]
    fn nested_paren_matches_close_inner_first() {
        let src = "(match x with | A -> (match y with | C -> 1) | B -> 2)";
        assert_eq!(
            stream(src),
            "<brk> ( match x with | A -> ( match y with | C -> 1 <arms> ) | B -> 2 <arms> )"
        );
    }

    // ---- match arms: column rule corners ----

    #[test]
    fn arms_at_top_level_col_zero() {
        let src = "\
match x with
| A -> 1
| B -> 2
";
        assert_eq!(stream(src), "<brk> match x with | A -> 1 | B -> 2 <arms>");
    }

    #[test]
    fn arm_body_block_closes_before_next_arm() {
        let src = "\
match x with
| A ->
      1
| B -> 2
";
        assert_eq!(stream(src), "<brk> match x with | A -> <open> 1 <close> | B -> 2 <arms>");
    }

    #[test]
    fn line_starting_pipe_deeper_than_arm_column_is_error() {
        let src = "\
match x with
| A -> 1
   | B -> 2
";
        let e = err_stream(src);
        assert!(e.msg.contains("inconsistent column"), "{}", e.msg);
    }

    #[test]
    fn nested_match_without_parens_arms_close_in_order() {
        let src = "\
match x with
| A -> match y with
       | C -> 1
| B -> 2
";
        // The inner arm region closes (ArmsClose) when the outer `| B`
        // dedents past it, so the inner match cannot steal the outer arm.
        assert_eq!(
            stream(src),
            "<brk> match x with | A -> match y with | C -> 1 <arms> | B -> 2 <arms>"
        );
    }

    // ---- else/elif pairing ----

    #[test]
    fn nested_if_else_binds_nearest_if() {
        // The `else` at column 4 belongs to the INNER if (its then-block was
        // already closed by dedent); the outer then-block must NOT close —
        // it closes only at EOF here. Since the outer if has no else, the
        // grammar rejects this program (negative fixture covers it).
        let src = "\
if c1 then
    if c2 then
        a
    else
        b
";
        assert_eq!(
            stream(src),
            "<brk> if c1 then <open> if c2 then <open> a <close> else <open> b <close> <close>"
        );
    }

    #[test]
    fn else_deeper_than_enclosing_block_column_is_accepted() {
        // M1 follow-up ratification (permissive formatting): an `else` (or
        // `elif`) indented deeper than the enclosing block column is never a
        // new item and never a hard layout error — dedent closes the then
        // block first, so the keyword continues the current item and binds to
        // the nearest open if. (An `else` deeper than the then-BODY column
        // leaves the then block open; the grammar then rejects it with a
        // positioned syntax error — no misparse in either direction.)
        let src = "\
let f c =
    if c then
        1
      else
        2
";
        assert_eq!(
            stream(src),
            "let f c = <open> if c then <open> 1 <close> else <open> 2 <close> <close>"
        );
        assert!(crate::parse_program(src).is_ok());
    }

    #[test]
    fn elif_deeper_than_enclosing_block_column_is_accepted() {
        let src = "\
let f c d =
    if c then
        1
      elif d then
        2
      else
        3
";
        assert_eq!(
            stream(src),
            "let f c d = <open> if c then <open> 1 <close> elif d then <open> 2 <close> else <open> 3 <close> <close>"
        );
        assert!(crate::parse_program(src).is_ok());
    }

    #[test]
    fn inline_nested_match_same_line_pipe_belongs_to_inner() {
        // M1 follow-up ratification (greedy ownership): a same-line `|`
        // after a nested `match … with` belongs to the INNERMOST open match.
        let src = "\
let g x y =
    match x with
    | 0 -> match y with | 1 -> \"a\" | _ -> \"b\"
    | _ -> \"c\"
";
        let s = stream(src);
        // The inner match owns both same-line arms; the outer `| _` follows
        // as the outer match's second arm.
        assert!(s.contains("match y with | 1 -> str | _ -> str"), "{s}");
        assert!(crate::parse_program(src).is_ok());
    }

    #[test]
    fn flat_if_else_closes_then_block() {
        let src = "\
if c then
    a
else
    b
";
        assert_eq!(stream(src), "<brk> if c then <open> a <close> else <open> b <close>");
    }

    #[test]
    fn elif_chain() {
        let src = "\
if c1 then
    a
elif c2 then
    b
else
    c
";
        assert_eq!(
            stream(src),
            "<brk> if c1 then <open> a <close> elif c2 then <open> b <close> else <open> c <close>"
        );
    }

    #[test]
    fn else_inside_block_body_stays_with_inner_if() {
        let src = "\
let f =
    if c then
        a
    else
        b
";
        assert_eq!(
            stream(src),
            "let f = <open> if c then <open> a <close> else <open> b <close> <close>"
        );
    }

    // ---- fun bodies ----

    #[test]
    fn fun_arrow_opens_block() {
        let src = "\
let f =
    fun x ->
        x + 1
";
        assert_eq!(stream(src), "let f = <open> fun x -> <open> x + 1 <close> <close>");
    }

    // ---- type declarations ----

    #[test]
    fn single_line_type_decl() {
        let src = "type t = A | B of i8 * string\n";
        assert_eq!(stream(src), "type t = A | B of i8 * string");
    }

    #[test]
    fn parametric_type_decl() {
        let src = "type box 'a = Box of 'a\n";
        assert_eq!(stream(src), "type box 'a = Box of 'a");
    }

    // ---- misc operators flow through untouched ----

    #[test]
    fn operators_flow_through() {
        let src = "let f = g <- a |> b\n";
        assert_eq!(stream(src), "let f = g <- a |> b");
    }
}

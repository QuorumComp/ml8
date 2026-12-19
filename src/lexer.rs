//! Hand-written lexer for ml8 (DESIGN-BRIEF §3.7: "a hand-written lexer +
//! layout pass owned outside LALRPOP"; §4 lexical rules).
//!
//! Token classes: decimal integer literals, `true`/`false`, `()`, string
//! literals with escapes `\n \r \t \\ \" \0`, char literals `'a'` (same
//! escapes plus `\'`), nested `(* … *)` comments (skipped), ASCII identifiers
//! (lowercase values, uppercase constructors/namespaces, `'a` type
//! variables), all operators/keywords of §4, and the layout markers produced
//! by the layout pass ([`Tok::BlkOpen`], [`Tok::BlkClose`], [`Tok::ItemBreak`],
//! [`Tok::ArmsClose`]) — the lexer never emits those.
//!
//! Lexer errors carry spans: newline in string/char literal, unterminated
//! literal/comment, bad escape, unexpected character.

use crate::span::Span;

/// One source token with its byte span.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct LexedTok<'src> {
    pub span: Span,
    pub tok: Tok<'src>,
}

/// A lexical error with the span of the offending text.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LexError {
    pub span: Span,
    pub msg: String,
}

/// The token set of ml8 v1 (DESIGN-BRIEF §4). Layout markers are synthetic
/// tokens inserted by [`crate::layout`]; the lexer never emits them.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Tok<'src> {
    // ---- literals ----
    /// Decimal integer literal; carries the digit text (range checks are M2).
    IntLit(&'src str),
    /// String literal; carries the decoded content bytes.
    StrLit(Vec<u8>),
    /// Char literal; carries the decoded 8-bit value.
    CharLit(u8),

    // ---- identifiers / type variables ----
    /// Lowercase-start identifier: value names, `raw`, type names.
    Ident(&'src str),
    /// Uppercase-start identifier: constructor, module or namespace name.
    Ctor(&'src str),
    /// Type variable `'a`.
    TyVar(&'src str),
    /// `_` — pattern wildcard only.
    Underscore,

    // ---- keywords ----
    Let,
    Rec,
    And,
    In,
    Type,
    Of,
    Mutable,
    Extern,
    Fun,
    Match,
    With,
    If,
    Then,
    Elif,
    Else,
    As,
    Not,
    Mod,
    Land,
    Lor,
    Lxor,
    Lsl,
    Lsr,
    Asr,
    True,
    False,

    // ---- operators / punctuation ----
    Plus,
    Minus,
    Star,
    Slash,
    AssignOp, // <-   (distinct from < and <=)
    Arrow,    // ->
    PipeGt,   // |>
    ColonColon, // ::
    Colon,      // :
    AmpAmp,    // &&
    PipePipe,  // ||
    Pipe,      // |
    Eq,        // =
    Ne,        // <>
    Lt,
    Le,
    Gt,
    Ge,
    Semi,
    Comma,
    Dot,
    LParen,
    RParen,
    LBrack,
    RBrack,

    // ---- layout markers (synthetic; produced by the layout pass only) ----
    /// Opens a layout block (RHS/branch/arm-body block).
    BlkOpen,
    /// Closes a layout block.
    BlkClose,
    /// Item boundary inside a block: the next token starts a new item at the
    /// block column. Prevents a completed item from absorbing the next
    /// item's first atom as an application argument.
    ItemBreak,
    /// Ends a `match` arm region (emitted when the arm region is closed by
    /// dedent or EOF; absent for parenthesised matches).
    ArmsClose,
}

impl Tok<'_> {
    /// Human-readable terminal name (for diagnostics).
    pub fn name(&self) -> &'static str {
        match self {
            Tok::IntLit(_) => "IntLit",
            Tok::StrLit(_) => "StrLit",
            Tok::CharLit(_) => "CharLit",
            Tok::Ident(_) => "Ident",
            Tok::Ctor(_) => "Ctor",
            Tok::TyVar(_) => "TyVar",
            Tok::Underscore => "_",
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
            Tok::BlkOpen => "<block open>",
            Tok::BlkClose => "<block close>",
            Tok::ItemBreak => "<item break>",
            Tok::ArmsClose => "<arms close>",
        }
    }
}

/// Keyword table (§4): exact identifier text → keyword token.
fn keyword(w: &str) -> Option<Tok<'static>> {
    Some(match w {
        "let" => Tok::Let,
        "rec" => Tok::Rec,
        "and" => Tok::And,
        "in" => Tok::In,
        "type" => Tok::Type,
        "of" => Tok::Of,
        "mutable" => Tok::Mutable,
        "extern" => Tok::Extern,
        "fun" => Tok::Fun,
        "match" => Tok::Match,
        "with" => Tok::With,
        "if" => Tok::If,
        "then" => Tok::Then,
        "elif" => Tok::Elif,
        "else" => Tok::Else,
        "as" => Tok::As,
        "not" => Tok::Not,
        "mod" => Tok::Mod,
        "land" => Tok::Land,
        "lor" => Tok::Lor,
        "lxor" => Tok::Lxor,
        "lsl" => Tok::Lsl,
        "lsr" => Tok::Lsr,
        "asr" => Tok::Asr,
        "true" => Tok::True,
        "false" => Tok::False,
        _ => return None,
    })
}

fn is_ident_start(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_'
}

fn is_ident_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

struct Lexer<'src> {
    src: &'src str,
    i: usize,
}

impl<'src> Lexer<'src> {
    fn peek(&self) -> Option<char> {
        self.src[self.i..].chars().next()
    }

    /// The k-th character ahead (0 = current), by char index — never lands
    /// mid-UTF-8-sequence.
    fn peek_at(&self, k: usize) -> Option<char> {
        self.src[self.i..].chars().nth(k)
    }

    fn bump(&mut self) -> char {
        let c = self.peek().expect("internal: lexer only bumps at a known character");
        self.i += c.len_utf8();
        c
    }

    fn starts_with(&self, s: &str) -> bool {
        self.src[self.i..].starts_with(s)
    }

    fn err<T>(&self, start: usize, end: usize, msg: impl Into<String>) -> Result<T, LexError> {
        Err(LexError { span: Span::new(start, end), msg: msg.into() })
    }

    /// Skip whitespace and comments (nested `(* … *)`). Errors on an
    /// unterminated comment.
    fn skip_trivia(&mut self) -> Result<(), LexError> {
        loop {
            match self.peek() {
                Some(c) if c.is_whitespace() => {
                    self.i += c.len_utf8();
                }
                Some(_) if self.starts_with("(*") => {
                    let start = self.i;
                    self.i += 2;
                    let mut depth = 1usize;
                    while depth > 0 {
                        if self.i >= self.src.len() {
                            return self.err(start, self.src.len(), "unterminated comment");
                        }
                        // NOTE: advance by whole CHARS, never single bytes —
                        // comments may contain any UTF-8 text, and slicing
                        // mid-character panics.
                        let rest = &self.src[self.i..];
                        if rest.starts_with("*)") {
                            depth -= 1;
                            self.i += 2;
                        } else if rest.starts_with("(*") {
                            depth += 1;
                            self.i += 2;
                        } else {
                            let c = rest.chars().next().expect("internal: comment scan stops at end of source");
                            self.i += c.len_utf8();
                        }
                    }
                }
                _ => return Ok(()),
            }
        }
    }

    /// Scan a string literal. `start` is the offset of the opening quote
    /// (already consumed).
    fn string_lit(&mut self, start: usize) -> Result<Tok<'src>, LexError> {
        let mut out: Vec<u8> = Vec::new();
        loop {
            match self.peek() {
                None => return self.err(start, self.src.len(), "unterminated string literal"),
                Some('\n') | Some('\r') => {
                    return self.err(start, self.i, "newline in string literal")
                }
                Some('"') => {
                    self.bump();
                    return Ok(Tok::StrLit(out));
                }
                Some('\\') => {
                    let esc_start = self.i;
                    self.bump();
                    match self.peek() {
                        None | Some('\n') | Some('\r') => {
                            return self
                                .err(start, self.src.len(), "unterminated string literal")
                        }
                        Some(e) => {
                            let byte = match e {
                                'n' => b'\n',
                                'r' => b'\r',
                                't' => b'\t',
                                '\\' => b'\\',
                                '"' => b'"',
                                '0' => 0,
                                other => {
                                    return self.err(
                                        esc_start,
                                        esc_start + other.len_utf8(),
                                        format!("bad escape `\\{other}` in string literal"),
                                    )
                                }
                            };
                            out.push(byte);
                            self.bump();
                        }
                    }
                }
                Some(c) => {
                    let mut buf = [0u8; 4];
                    out.extend_from_slice(c.encode_utf8(&mut buf).as_bytes());
                    self.bump();
                }
            }
        }
    }

    /// Scan a char literal or a type variable at `'`. `start` is the offset
    /// of the opening quote (already consumed).
    ///
    /// Char literal: `'X'` or `'\X'` with the string escapes plus `\'`.
    /// Type variable: `'` followed by identifier text and no closing quote —
    /// the fallback when the text after `'` does not form a char literal.
    fn char_or_tyvar(&mut self, start: usize) -> Result<Tok<'src>, LexError> {
        // self.i points just past the opening quote.
        let c1 = match self.peek() {
            None => return self.err(start, self.src.len(), "unterminated char literal"),
            Some('\n') | Some('\r') => return self.err(start, self.i + 1, "newline in char literal"),
            Some(c) => c,
        };
        if c1 == '\'' {
            return self.err(start, self.i + 1, "empty char literal");
        }
        if c1 == '\\' {
            // Escaped char: '\n' … '\'' — the closing quote is mandatory.
            self.bump();
            let value = match self.peek() {
                None | Some('\n') | Some('\r') => {
                    return self.err(start, self.src.len(), "unterminated char literal")
                }
                Some(e) => match e {
                    'n' => b'\n',
                    'r' => b'\r',
                    't' => b'\t',
                    '\\' => b'\\',
                    '"' => b'"',
                    '0' => 0,
                    '\'' => b'\'',
                    other => {
                        return self.err(
                            self.i,
                            self.i + other.len_utf8(),
                            format!("bad escape `\\{other}` in char literal"),
                        )
                    }
                },
            };
            self.bump();
            match self.peek() {
                Some('\'') => {
                    self.bump();
                    Ok(Tok::CharLit(value))
                }
                None => self.err(start, self.src.len(), "unterminated char literal"),
                Some('\n') | Some('\r') => {
                    self.err(start, self.i + 1, "newline in char literal")
                }
                Some(_) => self.err(start, self.i + 1, "malformed char literal"),
            }
        } else {
            // Plain character: ml8 chars are single ASCII bytes.
            if !c1.is_ascii() {
                return self.err(
                    start,
                    self.i + c1.len_utf8(),
                    "char literal must be a single ASCII byte",
                );
            }
            let value = c1 as u8;
            self.bump();
            if self.peek() == Some('\'') {
                self.bump();
                return Ok(Tok::CharLit(value));
            }
            // Not a char literal: fall back to a type variable ('a, 'foo).
            if is_ident_start(c1) {
                let name_start = self.i - c1.len_utf8();
                while let Some(c) = self.peek() {
                    if is_ident_char(c) {
                        self.bump();
                    } else {
                        break;
                    }
                }
                let name = &self.src[name_start..self.i];
                return Ok(Tok::TyVar(name));
            }
            self.err(start, self.i, "malformed char literal")
        }
    }

    fn scan_ident(&mut self) -> &'src str {
        let start = self.i;
        while let Some(c) = self.peek() {
            if is_ident_char(c) {
                self.bump();
            } else {
                break;
            }
        }
        &self.src[start..self.i]
    }

    fn next_token(&mut self) -> Result<Option<LexedTok<'src>>, LexError> {
        self.skip_trivia()?;
        let start = self.i;
        let c = match self.peek() {
            None => return Ok(None),
            Some(c) => c,
        };
        let tok = match c {
            '0'..='9' => {
                while let Some(d) = self.peek() {
                    if d.is_ascii_digit() {
                        self.bump();
                    } else {
                        break;
                    }
                }
                Tok::IntLit(&self.src[start..self.i])
            }
            'a'..='z' | 'A'..='Z' => {
                let word = self.scan_ident();
                match keyword(word) {
                    Some(k) => k,
                    None if word.as_bytes()[0].is_ascii_lowercase() => Tok::Ident(word),
                    None => Tok::Ctor(word),
                }
            }
            '_' => {
                // `_` alone is the wildcard; `_foo` is an identifier.
                if matches!(self.peek_at(1), Some(c) if is_ident_char(c)) {
                    let word = self.scan_ident();
                    Tok::Ident(word)
                } else {
                    self.bump();
                    Tok::Underscore
                }
            }
            '"' => {
                self.bump();
                self.string_lit(start)?
            }
            '\'' => {
                self.bump();
                self.char_or_tyvar(start)?
            }
            '+' => {
                self.bump();
                Tok::Plus
            }
            '-' => {
                self.bump();
                if self.peek() == Some('>') {
                    self.bump();
                    Tok::Arrow
                } else {
                    Tok::Minus
                }
            }
            '*' => {
                self.bump();
                Tok::Star
            }
            '/' => {
                self.bump();
                Tok::Slash
            }
            '<' => {
                self.bump();
                match self.peek() {
                    Some('-') => {
                        self.bump();
                        Tok::AssignOp
                    }
                    Some('=') => {
                        self.bump();
                        Tok::Le
                    }
                    Some('>') => {
                        self.bump();
                        Tok::Ne
                    }
                    _ => Tok::Lt,
                }
            }
            '>' => {
                self.bump();
                if self.peek() == Some('=') {
                    self.bump();
                    Tok::Ge
                } else {
                    Tok::Gt
                }
            }
            '=' => {
                self.bump();
                Tok::Eq
            }
            '|' => {
                self.bump();
                match self.peek() {
                    Some('>') => {
                        self.bump();
                        Tok::PipeGt
                    }
                    Some('|') => {
                        self.bump();
                        Tok::PipePipe
                    }
                    _ => Tok::Pipe,
                }
            }
            '&' => {
                self.bump();
                if self.peek() == Some('&') {
                    self.bump();
                    Tok::AmpAmp
                } else {
                    return self.err(start, self.i, "unexpected character '&'");
                }
            }
            ':' => {
                self.bump();
                if self.peek() == Some(':') {
                    self.bump();
                    Tok::ColonColon
                } else {
                    Tok::Colon
                }
            }
            ';' => {
                self.bump();
                Tok::Semi
            }
            ',' => {
                self.bump();
                Tok::Comma
            }
            '.' => {
                self.bump();
                Tok::Dot
            }
            '(' => {
                self.bump();
                Tok::LParen
            }
            ')' => {
                self.bump();
                Tok::RParen
            }
            '[' => {
                self.bump();
                Tok::LBrack
            }
            ']' => {
                self.bump();
                Tok::RBrack
            }
            other => {
                return self.err(
                    start,
                    start + other.len_utf8(),
                    format!("unexpected character `{other}`"),
                )
            }
        };
        let end = self.i;
        Ok(Some(LexedTok { span: Span::new(start, end), tok }))
    }
}

/// Tokenise `src`. Comments are skipped; every other token carries its byte
/// span. The first error wins (lexer errors are reported one at a time).
pub fn lex<'src>(src: &'src str) -> Result<Vec<LexedTok<'src>>, LexError> {
    let mut lx = Lexer { src, i: 0 };
    let mut out = Vec::new();
    while let Some(t) = lx.next_token()? {
        out.push(t);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn toks(src: &str) -> Vec<Tok<'_>> {
        lex(src).unwrap().into_iter().map(|lt| lt.tok).collect()
    }

    fn err_msg(src: &str) -> String {
        match lex(src) {
            Ok(_) => panic!("expected lexer error for {src:?}"),
            Err(e) => e.msg,
        }
    }

    fn err_span(src: &str) -> Span {
        match lex(src) {
            Ok(_) => panic!("expected lexer error for {src:?}"),
            Err(e) => e.span,
        }
    }

    #[test]
    fn int_literals() {
        assert_eq!(toks("0"), vec![Tok::IntLit("0")]);
        assert_eq!(toks("42"), vec![Tok::IntLit("42")]);
        assert_eq!(toks("007"), vec![Tok::IntLit("007")]);
        assert_eq!(toks("1 23"), vec![Tok::IntLit("1"), Tok::IntLit("23")]);
    }

    #[test]
    fn bools_and_unit_parens() {
        assert_eq!(toks("true false"), vec![Tok::True, Tok::False]);
        assert_eq!(toks("()"), vec![Tok::LParen, Tok::RParen]);
    }

    #[test]
    fn strings_with_escapes() {
        assert_eq!(toks(r#""""#), vec![Tok::StrLit(vec![])]);
        assert_eq!(toks(r#""abc""#), vec![Tok::StrLit(b"abc".to_vec())]);
        assert_eq!(
            toks(r#""a\nb\r\t\\\" \0""#),
            vec![Tok::StrLit(b"a\nb\r\t\\\" \0".to_vec())]
        );
        assert_eq!(toks(r#""\0""#), vec![Tok::StrLit(vec![0])]);
    }

    #[test]
    fn chars_with_escapes() {
        assert_eq!(toks("'a'"), vec![Tok::CharLit(b'a')]);
        assert_eq!(toks("'0'"), vec![Tok::CharLit(b'0')]);
        assert_eq!(toks(r"'\\'"), vec![Tok::CharLit(b'\\')]);
        assert_eq!(toks(r"'\''"), vec![Tok::CharLit(b'\'')]);
        assert_eq!(toks(r"'\n'"), vec![Tok::CharLit(b'\n')]);
        assert_eq!(toks(r"'\0'"), vec![Tok::CharLit(0)]);
    }

    #[test]
    fn nested_comments() {
        assert_eq!(toks("(* c *) 1"), vec![Tok::IntLit("1")]);
        assert_eq!(toks("(* (* nested *) still *) x"), vec![Tok::Ident("x")]);
        assert_eq!(toks("1 (* mid *) 2"), vec![Tok::IntLit("1"), Tok::IntLit("2")]);
        // Comment-only lines produce no tokens (layout ignores them).
        assert_eq!(toks("(* only\n * comment *)"), vec![]);
        // `(*` inside a string is just text.
        assert_eq!(toks(r#""(*""#), vec![Tok::StrLit(b"(*".to_vec())]);
        // `*)` inside a string is just string content — comment and string
        // scanners are independent (as in OCaml/F#): a `*)` only ends a
        // comment when the comment scanner reaches it outside any string.
        assert_eq!(
            toks("x = \"a *) b\""),
            vec![Tok::Ident("x"), Tok::Eq, Tok::StrLit(b"a *) b".to_vec())]
        );
    }

    #[test]
    fn comments_and_strings_may_contain_utf8() {
        // Regression: the comment scanner must advance by chars, not bytes
        // (multi-byte text inside comments used to panic mid-char).
        assert_eq!(toks("(* émoji — ünïcode 漢 *) 1"), vec![Tok::IntLit("1")]);
        assert_eq!(
            toks("(* (* 嵌套 — nested *) still — ok *) x"),
            vec![Tok::Ident("x")]
        );
        // Non-ASCII in string literals encodes to UTF-8 bytes.
        assert_eq!(toks("\"é\""), vec![Tok::StrLit("é".as_bytes().to_vec())]);
        // Outside comments/strings, non-ASCII is an unexpected character.
        assert!(err_msg("é").contains("unexpected character"));
    }

    #[test]
    fn identifiers_and_case() {
        assert_eq!(toks("foo"), vec![Tok::Ident("foo")]);
        assert_eq!(toks("Foo"), vec![Tok::Ctor("Foo")]);
        assert_eq!(toks("raw"), vec![Tok::Ident("raw")]);
        assert_eq!(toks("x1_y"), vec![Tok::Ident("x1_y")]);
        assert_eq!(toks("_"), vec![Tok::Underscore]);
        assert_eq!(toks("_foo"), vec![Tok::Ident("_foo")]);
        assert_eq!(toks("foo_bar"), vec![Tok::Ident("foo_bar")]);
    }

    #[test]
    fn type_vars_vs_char_literals() {
        assert_eq!(toks("'a"), vec![Tok::TyVar("a")]);
        assert_eq!(toks("'abc"), vec![Tok::TyVar("abc")]);
        assert_eq!(toks("box 'a"), vec![Tok::Ident("box"), Tok::TyVar("a")]);
        // A quoted single char is a char literal, not a tyvar.
        assert_eq!(toks("'a'"), vec![Tok::CharLit(b'a')]);
    }

    #[test]
    fn keywords_vs_identifiers() {
        let kws = [
            "let", "rec", "and", "in", "type", "of", "mutable", "extern", "fun", "match",
            "with", "if", "then", "elif", "else", "as", "not", "mod", "land", "lor", "lxor",
            "lsl", "lsr", "asr", "true", "false",
        ];
        for w in kws {
            assert_eq!(toks(w).len(), 1, "{w} should lex as one token");
            assert!(
                !matches!(toks(w)[0], Tok::Ident(_) | Tok::Ctor(_)),
                "{w} lexed as an identifier"
            );
        }
        // Keywords are not prefixes of identifiers.
        assert_eq!(toks("letty"), vec![Tok::Ident("letty")]);
        assert_eq!(toks("matcher"), vec![Tok::Ident("matcher")]);
    }

    #[test]
    fn operator_tokens() {
        assert_eq!(
            toks("<- <- < <= <> -> |> :: : && || | = + - * /"),
            vec![
                Tok::AssignOp, Tok::AssignOp, Tok::Lt, Tok::Le, Tok::Ne, Tok::Arrow, Tok::PipeGt,
                Tok::ColonColon, Tok::Colon, Tok::AmpAmp, Tok::PipePipe, Tok::Pipe, Tok::Eq,
                Tok::Plus, Tok::Minus, Tok::Star, Tok::Slash,
            ]
        );
        assert_eq!(
            toks(">= > ; , . ( ) [ ]"),
            vec![
                Tok::Ge, Tok::Gt, Tok::Semi, Tok::Comma, Tok::Dot, Tok::LParen, Tok::RParen,
                Tok::LBrack, Tok::RBrack
            ]
        );
        // `<=` is not `<` followed by `=`; `->` is not `-` followed by `>`.
        assert_eq!(toks("a<=b"), vec![Tok::Ident("a"), Tok::Le, Tok::Ident("b")]);
        assert_eq!(toks("x->y"), vec![Tok::Ident("x"), Tok::Arrow, Tok::Ident("y")]);
    }

    #[test]
    fn err_newline_in_string() {
        let m = err_msg("\"abc\n\"");
        assert!(m.contains("newline in string"), "{m}");
        assert_eq!(err_span("\"abc\n\"").start, 0);
    }

    #[test]
    fn err_unterminated_string() {
        assert!(err_msg("\"abc").contains("unterminated string"));
    }

    #[test]
    fn err_newline_in_char() {
        assert!(err_msg("'\n'").contains("newline in char"));
        assert!(err_msg("'a\n'").contains("newline in char")
            || err_msg("'a\n'").contains("malformed")
            || err_msg("'a\n'").contains("unterminated"));
    }

    #[test]
    fn err_unterminated_and_malformed_char() {
        assert!(err_msg("'").contains("unterminated"));
        // `'a` with nothing after is the type-variable form (not an error);
        // a quote followed by a non-ident, non-quote char is malformed:
        assert!(err_msg("' ").contains("malformed"));
        // `'ab'` lexes as tyvar 'ab and then a stray quote errors:
        assert!(err_msg("'ab'").contains("unterminated"));
    }

    #[test]
    fn err_bad_escape() {
        let m = err_msg(r#""a\qb""#);
        assert!(m.contains("bad escape"), "{m}");
        let m2 = err_msg(r"'\q'");
        assert!(m2.contains("bad escape"), "{m2}");
    }

    #[test]
    fn err_unterminated_comment() {
        let m = err_msg("(* never closed");
        assert!(m.contains("unterminated comment"), "{m}");
    }

    #[test]
    fn err_unexpected_char() {
        assert!(err_msg("#").contains("unexpected character"));
        assert!(err_msg("a & b").contains("unexpected character"));
        assert!(err_msg("%").contains("unexpected character"));
    }

    #[test]
    fn spans_are_byte_ranges() {
        let v = lex("let x = 1").unwrap();
        assert_eq!(v[0].span, Span::new(0, 3)); // let
        assert_eq!(v[1].span, Span::new(4, 5)); // x
        assert_eq!(v[2].span, Span::new(6, 7)); // =
        assert_eq!(v[3].span, Span::new(8, 9)); // 1
    }

    #[test]
    fn empty_and_ws_only() {
        assert_eq!(toks(""), vec![]);
        assert_eq!(toks("   \n\t "), vec![]);
    }
}

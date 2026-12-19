//! Source spans and line/column computation (DESIGN-BRIEF §4: "Indentation is
//! columns with tab stops of 8").
//!
//! A [`Span`] is a half-open byte-offset range into the source text. Line and
//! column are derived on demand from a [`Lines`] table (with the source text,
//! because tab stops depend on the characters between the line start and the
//! offset) so that spans stay `Copy` and cheap to move around the AST.
//! Columns are reported 1-based for diagnostics; the layout pass works with
//! 0-based display columns (see [`Lines::col_of_slice`]).

/// A half-open byte range `[start, end)` into the source text.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default, Hash)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}

impl Span {
    pub fn new(start: usize, end: usize) -> Self {
        Span { start, end }
    }

    /// The empty span at a byte offset (used for synthetic tokens at EOF).
    pub fn at(offset: usize) -> Self {
        Span { start: offset, end: offset }
    }
}

/// Byte offsets of every line start in the source, for offset → (line, col).
#[derive(Clone, Debug)]
pub struct Lines {
    /// Byte offset of the first character of each line (0-based lines).
    line_starts: Vec<usize>,
}

impl Lines {
    pub fn new(src: &str) -> Self {
        let mut line_starts = vec![0usize];
        for (i, &b) in src.as_bytes().iter().enumerate() {
            if b == b'\n' {
                line_starts.push(i + 1);
            }
        }
        Lines { line_starts }
    }

    /// Number of lines (a trailing newline does not open a new line for token
    /// purposes; this is `line_starts.len()`).
    // Deliberate: `line_starts` always holds the offset 0, so `Lines` is
    // never empty — an `is_empty` would be a constant false. The lint's
    // premise does not apply; callers ask `line_of`/`col_of`, not emptiness.
    #[allow(clippy::len_without_is_empty)]
    pub fn len(&self) -> usize {
        self.line_starts.len()
    }

    /// Line index (0-based) containing `offset`.
    pub fn line_of(&self, offset: usize) -> usize {
        // line_starts is sorted; binary search for the greatest start <= offset.
        match self.line_starts.binary_search(&offset) {
            Ok(i) => i,
            Err(0) => 0,
            Err(i) => i - 1,
        }
    }

    /// 0-based display column of `offset` within `src`, tab stops of 8: a tab
    /// advances to the next multiple of 8 counted from the line start; every
    /// other character (counted per `char`, not per byte) advances one column.
    pub fn col_of_slice(&self, src: &str, offset: usize) -> usize {
        let line_start = self.line_starts[self.line_of(offset)];
        let mut col = 0usize;
        for ch in src[line_start..offset].chars() {
            if ch == '\t' {
                col += 8 - (col % 8);
            } else {
                col += 1;
            }
        }
        col
    }

    /// 1-based (line, column) of `offset` within `src`, tab stops of 8.
    pub fn locate_in(&self, src: &str, offset: usize) -> (usize, usize) {
        (self.line_of(offset) + 1, self.col_of_slice(src, offset) + 1)
    }

    /// Byte offset of the first character of line `li` (0-based).
    pub fn line_start(&self, li: usize) -> usize {
        self.line_starts[li]
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn empty_source() {
        let l = Lines::new("");
        assert_eq!(l.len(), 1);
        assert_eq!(l.line_of(0), 0);
        assert_eq!(l.locate_in("", 0), (1, 1));
    }

    #[test]
    fn line_and_col_basic() {
        let src = "ab\ncde\nf";
        let l = Lines::new(src);
        assert_eq!(l.line_of(0), 0);
        assert_eq!(l.line_of(2), 0); // the '\n' belongs to line 0
        assert_eq!(l.line_of(3), 1);
        assert_eq!(l.line_of(7), 2);
        assert_eq!(l.locate_in(src, 0), (1, 1));
        assert_eq!(l.locate_in(src, 3), (2, 1));
        assert_eq!(l.locate_in(src, 5), (2, 3));
        assert_eq!(l.locate_in(src, 8), (3, 2));
    }

    #[test]
    fn tab_stops_of_eight() {
        // src = TAB TAB 'x': the first tab lands at col 8, the second at 16
        // (where 'x' sits), and the end-of-`x` column is 17.
        let src = "\t\tx";
        let l = Lines::new(src);
        assert_eq!(l.col_of_slice(src, 0), 0);
        assert_eq!(l.col_of_slice(src, 1), 8);
        assert_eq!(l.col_of_slice(src, 2), 16);
        assert_eq!(l.col_of_slice(src, 3), 17);

        // src2 = 'x' TAB TAB 'z': a tab mid-stop advances to the NEXT
        // multiple of 8: from col 1 → 8 → 16 (where 'z' sits).
        let src2 = "x\t\tz";
        let l2 = Lines::new(src2);
        assert_eq!(l2.col_of_slice(src2, 0), 0);
        assert_eq!(l2.col_of_slice(src2, 1), 1); // the first tab itself
        assert_eq!(l2.col_of_slice(src2, 2), 8); // past it
        assert_eq!(l2.col_of_slice(src2, 3), 16); // 'z'
        assert_eq!(l2.col_of_slice(src2, 4), 17);
    }

    #[test]
    fn tab_stops_after_multibyte_char() {
        // A multi-byte char counts as one column: 'é' → col 1, then the tab
        // (at byte offset 2) sits at col 1 and advances to the next stop (8).
        let src = "é\tz";
        let l = Lines::new(src);
        assert_eq!(l.col_of_slice(src, 2), 1); // the tab itself: after 'é'
        assert_eq!(l.col_of_slice(src, 3), 8); // past the tab
        assert_eq!(l.col_of_slice(src, 4), 9); // 'z'
    }

    #[test]
    fn span_helpers() {
        let src = "let x = 1";
        let l = Lines::new(src);
        let s = Span::new(4, 5);
        assert_eq!(s.start, 4);
        assert_eq!(l.locate_in(src, s.start), (1, 5));
        assert_eq!(Span::at(9).start, 9);
        assert_eq!(Span::at(9).end, 9);
    }
}

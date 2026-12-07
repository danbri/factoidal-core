/-
L4Factoidal.Unicode.BidiIsolateTests — checks of the isolated display order and of the
isolate rules of `L4Factoidal.Unicode.Bidi` (https://github.com/danbri/factoidal-core/issues/1481).
Built by `l4unicode` (imported from `Harness.Unicode.Bidi`).
-/
import L4Factoidal.Unicode.BidiIsolate

namespace L4Factoidal.Unicode.BidiIsolateTests
open L4Factoidal.Unicode

private def u (s : String) : Array Char := s.toList.toArray

/-! ### URL display (WHATWG URL Standard, "URL rendering") -/

-- An ASCII URL is shown in logical order.
#guard urlDisplayOrder (u "https://a.b/c") == Array.range 13
-- A Hebrew host label is shown right to left inside its own place; the delimiters and the
-- other labels stay where they are.
#guard urlDisplayOrder (u "http://אב.com/") == #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12, 13]
-- Digits in a right-to-left label: the label is one isolate (first strong R).
#guard urlDisplayOrder (u "http://אב12.com/") == #[0, 1, 2, 3, 4, 5, 6, 9, 10, 8, 7, 11, 12, 13, 14, 15]
-- The reordering that isolation prevents: under the plain algorithm in a left-to-right
-- paragraph, "א.1.2" shows the digits and dots before the Hebrew letter; with each
-- component isolated, every component keeps its place.
#guard visualOrder (levelsOfChars (u "http://א.1.2/") .ltr).1 == #[0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 8, 7, 12]
#guard urlDisplayOrder (u "http://א.1.2/") == Array.range 13
-- A bidi control inside a URL is shown (not dropped by X9).
#guard (urlDisplayOrder (u "a/‮b")).size == 4
#guard urlPieces (u "http://אב.com/") == [(0, 4), (4, 5), (5, 6), (6, 7), (7, 9), (9, 10), (10, 13), (13, 14)]

/-! ### Page strings in chrome text -/

-- "T:" and "-3" are chrome; "אב c" is a page title. The title is shown right to left in its
-- own place; under the plain algorithm its last word would move.
#guard chromeDisplayOrder (u "T:אב c-3") [(2, 6)] == #[0, 1, 5, 4, 3, 2, 6, 7]
#guard visualOrder (levelsOfChars (u "T:אב c-3") .ltr).1 == #[0, 1, 3, 2, 4, 5, 6, 7]
-- A left-to-right title keeps its order.
#guard chromeDisplayOrder (u "T:ab c-3") [(2, 6)] == Array.range 8
#guard chromePieces 8 [(2, 6)] == [(0, 1), (1, 2), (2, 6), (6, 7), (7, 8)]

/-! ### Isolates in the algorithm (UAX #9 X5a to X6a, BD13)

Measured, not proved: the levels outside an isolate are those of the same text with the
isolate replaced by one neutral character (rule BD13: an isolate is a neutral of its
surrounding run sequence). -/

#guard (levels #[.L, .WS, .RLI, .R, .EN, .PDI, .WS, .L] {} .ltr).1.toList.take 3 ==
  (levels #[.L, .WS, .ON, .WS, .L] {} .ltr).1.toList.take 3
#guard (levels #[.L, .WS, .RLI, .R, .EN, .PDI, .WS, .L] {} .ltr).1.toList.drop 5 ==
  (levels #[.L, .WS, .ON, .WS, .L] {} .ltr).1.toList.drop 2
#guard (levels #[.R, .WS, .LRI, .L, .R, .PDI, .WS, .R] {} .rtl).1.toList.drop 5 ==
  (levels #[.R, .WS, .ON, .WS, .R] {} .rtl).1.toList.drop 2
#guard (levels #[.L, .WS, .FSI, .AN, .R, .PDI, .WS, .EN] {} .ltr).1.toList.drop 5 ==
  (levels #[.L, .WS, .ON, .WS, .EN] {} .ltr).1.toList.drop 2

/-! ### Depth (BD2)

Explicit levels stop at `maxDepth` = 125; rules I1 and I2 can raise a character one more, so
a resolved level is at most 126. (Issue 1481 asked for "0..125"; UAX #9 allows 126.) -/

private def maxLevel (cls : Array BidiClass) : Nat :=
  (levels cls {} .ltr).1.foldl (fun a o => max a (o.getD 0)) 0

#guard maxLevel (Array.replicate 130 BidiClass.RLE ++ #[.L, .R]) == maxDepth + 1
#guard maxLevel (Array.replicate 130 BidiClass.RLI ++ #[.L, .R, .EN]) == maxDepth + 1
#guard maxLevel (Array.replicate 130 BidiClass.LRE ++ #[.L, .R, .AN]) ≤ maxDepth + 1

end L4Factoidal.Unicode.BidiIsolateTests

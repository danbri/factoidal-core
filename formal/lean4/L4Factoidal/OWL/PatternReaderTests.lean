/-
Controls for the finite pattern reader. XML Schema 1.1 Part 2,
Appendix G, defines a language of complete character sequences.
-/
import L4Factoidal.OWL.PatternReader

namespace L4Factoidal.OWL.DS.Pattern.Reader.Tests

private def enumerate (text : String) := (read text).map words
private def accepts (text s : String) := (read text).map fun p => (words p).contains s

-- Each empty branch contributes the empty sequence. Repetition adds
-- another presentation of the same word.
#guard enumerate "" == some [""]
#guard enumerate "|" == some ["",""]
#guard enumerate "|x||" == some ["","x","",""]
#guard enumerate "ab|ab" == some ["ab","ab"]
#guard enumerate "()" == some [""]
#guard enumerate "a()c" == some ["ac"]
#guard enumerate "(left|right)" == some ["left","right"]
#guard enumerate "pre(|a|b|)post" == some ["prepost","preapost","prebpost","prepost"]
#guard enumerate "紅(茶|葉)" == some ["紅茶","紅葉"]
#guard enumerate "a(\t|\n)b" == some ["a\tb","a\nb"]

-- XSD has no implicit substring search. Caret and dollar sign outside
-- a character class are literal characters.
#guard accepts "a(b|c)" "ab" == some true
#guard accepts "a(b|c)" "ac" == some true
#guard accepts "a(b|c)" "xabc" == some false
#guard accepts "a(b|c)" "abc" == some false
#guard accepts "a(b|c)" "xab" == some false
#guard accepts "a(b|c)" "a" == some false
#guard accepts "a(b|c)" "AB" == some false
#guard accepts "^ab$" "^ab$" == some true
#guard accepts "^ab$" "ab" == some false
#guard accepts "x|y" "xy" == some false
#guard accepts "x|y" "y" == some true

-- A failure leaves full XSD validity open. Escapes, quantifiers,
-- wildcard, classes and more complex groups exceed this grammar.
#guard ["a.b", "a\\.", "a?", "a*", "a+", "a{3}", "a}", "[a-z]", "a]"].all
  (fun s => (read s).isNone)
#guard ["a(b", "a)b", "a((b))", "(a)(b)", "a|(b)", "(a)|b", "(a)b)"].all
  (fun s => (read s).isNone)
#guard (read (String.ofList [Char.ofNat 0])).isNone
#guard (read (String.ofList [Char.ofNat 0xffff])).isNone

/-- The whole language of the grouping used in the OWL 2 string
pattern and disjoint data properties test, quantified over all inputs. -/
theorem two_words :
    ∃ p, read "a(b|c)" = some p ∧
      ∀ s : String, p.language s.toList ↔ s = "ab" ∨ s = "ac" := by
  let p := Form.group ['a'] ['b','|','c'] []
  refine ⟨p, by decide +kernel, fun s => ?_⟩
  rw [← words_iff, show words p = ["ab","ac"] by decide +kernel]
  simp

#print axioms two_words

end L4Factoidal.OWL.DS.Pattern.Reader.Tests

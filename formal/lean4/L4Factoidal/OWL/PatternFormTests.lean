/-
XSD 1.1 Appendix G. The languages of small patterns are characterised
for every input, including the empty word and possible nonmatches.
-/
import L4Factoidal.OWL.PatternForm

namespace L4Factoidal.OWL.DS.Pattern.FormTests

theorem empty_word (s : List Char) :
    (Form.branches []).language s ↔ s = [] := by
  rw [Form.branches_iff, List.splitOn_nil]
  simp

theorem empty_group (a b s : List Char) :
    (Form.group a [] b).language s ↔ s = a ++ b := by
  rw [Form.group_iff, List.splitOn_nil]
  simp

/-- A leading, trailing or consecutive bar adds the empty branch.
Repetition of the same branch does not add a second word. -/
theorem empty_alternatives (s : List Char) :
    (Form.branches "|a||a|".toList).language s ↔ s = [] ∨ s = ['a'] := by
  rw [Form.branches_iff, show "|a||a|".toList.splitOn '|' =
    [[], ['a'], [], ['a'], []] by decide +kernel]
  simp [or_comm, or_left_comm]

/-- Both the prefix and suffix are part of the match. -/
theorem colours (s : List Char) :
    (Form.group "colo".toList "|u".toList ['r']).language s ↔
      s = "color".toList ∨ s = "colour".toList := by
  rw [Form.group_iff, show "|u".toList.splitOn '|' = [[], ['u']] by decide +kernel]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨_, rfl | rfl, rfl⟩
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl | rfl)
    · exact ⟨[], .inl rfl, rfl⟩
    · exact ⟨['u'], .inr rfl, rfl⟩

/-- In XSD these characters are ordinary atoms. The grammar itself
requires a whole-input match. -/
theorem literal_symbols (s : List Char) :
    (Form.branches "^$-".toList).legal ∧
    ((Form.branches "^$-".toList).language s ↔ s = "^$-".toList) := by
  refine ⟨by decide +kernel, ?_⟩
  rw [Form.branches_iff, List.splitOn_eq_singleton (by decide +kernel)]
  simp

theorem xml_characters :
    (Form.group "λ".toList "雪|🦉".toList ['\t']).legal ∧
    ¬ (Form.branches [Char.ofNat 0]).legal ∧
    ¬ (Form.group [] [Char.ofNat 11] []).legal := by decide +kernel

/-- These patterns require grammar productions beyond this fragment. -/
theorem outside_fragment :
    ¬ (Form.branches "a.*".toList).legal ∧
    ¬ (Form.branches "a\\|b".toList).legal ∧
    ¬ (Form.branches "[ab]".toList).legal ∧
    ¬ (Form.group [] "(a|b)".toList []).legal ∧
    ¬ (Form.group ['|'] [] []).legal ∧
    ¬ (Form.group [] [] ['?']).legal := by decide +kernel

/-- The grouped presentation is legal. The same characters cannot be
read as a sequence of ungrouped alternatives in this grammar. -/
theorem distinct_shapes :
    let p := Form.group ['a'] ['b', '|', 'c'] ['d']
    p.legal ∧ p.render = "a(b|c)d".toList ∧ ¬ (Form.branches p.render).legal := by
  intro p
  have hp : p.legal := by decide +kernel
  refine ⟨hp, rfl, fun h => ?_⟩
  exact (by decide +kernel : p ≠ Form.branches p.render) (Form.injective hp h rfl)

#print axioms empty_word
#print axioms empty_group
#print axioms empty_alternatives
#print axioms colours
#print axioms literal_symbols
#print axioms xml_characters
#print axioms outside_fragment
#print axioms distinct_shapes

end L4Factoidal.OWL.DS.Pattern.FormTests

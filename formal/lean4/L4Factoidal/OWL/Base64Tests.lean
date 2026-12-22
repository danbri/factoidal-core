/-
Controls for XSD 1.1 Part 2 §3.3.16.2, productions [27]–[38].
These concerns are independent of XML input whitespace processing.
-/
import L4Factoidal.OWL.Base64Semantics

namespace L4Factoidal.OWL.DS.Binary.Base64Tests
open Base64

example : Base64 "" [] := Quads.empty.lexical

/-- Padding signs can be separated, including the two in [32]. -/
example : Base64 "/ w = =" [255] := by
  refine ⟨_,?_,.padded8 63 48 255 (by decide)⟩
  change Spelling ['/',' ','w',' ','=',' ','='] ['/','w','=','=']
  exact .spaced (by decide) (.spaced (by decide) (.spaced (by decide) (.tight (by decide) .empty)))

example : Base64 "A g M =" [2,3] := by
  refine ⟨_,?_,.padded16 0 32 12 2 3 (by decide)⟩
  change Spelling ['A',' ','g',' ','M',' ','='] ['A','g','M','=']
  exact .spaced (by decide) (.spaced (by decide) (.spaced (by decide) (.tight (by decide) .empty)))

example : Base64 "+///" [251,255,255] :=
  (Quads.full 62 63 63 63 251 255 255 (by decide) .empty).lexical

/-- A space is also allowed at a boundary between quanta. -/
example : Base64 "TWFu TQ==" [77,97,110,77] := by
  refine ⟨_,?_,.full 19 22 5 46 77 97 110 (by decide) (.padded8 19 16 77 (by decide))⟩
  change Spelling ['T','W','F','u',' ','T','Q','=','='] ['T','W','F','u','T','Q','=','=']
  exact .tight (by decide) (.tight (by decide) (.tight (by decide)
    (.spaced (by decide) (.canonical (by decide)))))

private theorem low_four {cs bs} (q : Quads cs bs) (a b : Fin 64)
    (eq : cs = [digit a,digit b,'=','=']) : b.val % 16 = 0 := by
  cases q <;> simp [digit_inj,digit_ne_pad] at eq
  obtain ⟨rfl,rfl⟩ := eq
  omega

private theorem low_two {cs bs} (q : Quads cs bs) (a b c : Fin 64)
    (eq : cs = [digit a,digit b,digit c,'=']) : c.val % 4 = 0 := by
  cases q <;> simp [digit_inj,digit_ne_pad,Ne.symm (digit_ne_pad _)] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  omega

/-- Truncation would discard a set bit in each invalid spelling. -/
theorem bad_padding (bs : List (Fin 256)) : ¬ Base64 "TR==" bs ∧ ¬ Base64 "AgN=" bs := by
  constructor
  · rintro ⟨_,sp,q⟩
    exact (by decide : 17 % 16 ≠ 0) (low_four q 19 17 sp.strip.symm)
  · rintro ⟨_,sp,q⟩
    exact (by decide : 13 % 4 ≠ 0) (low_two q 0 32 13 sp.strip.symm)

/-- A space at either boundary or two consecutive spaces violate the
grammar even when deleting all spaces would give valid base64. -/
theorem bad_spaces (bs : List (Fin 256)) :
    ¬ Base64 " TQ==" bs ∧ ¬ Base64 "TQ== " bs ∧ ¬ Base64 "T  Q==" bs := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨cs,sp,_⟩
    change Spelling [' ','T','Q','=','='] cs at sp
    cases sp <;> contradiction
  · rintro ⟨cs,sp,_⟩
    change Spelling ['T','Q','=','=',' '] cs at sp
    repeat cases ‹Spelling _ _›
    contradiction
  · rintro ⟨cs,sp,_⟩
    change Spelling ['T',' ',' ','Q','=','='] cs at sp
    cases sp <;> cases ‹Spelling _ _› <;> contradiction

#print axioms bad_padding
#print axioms bad_spaces
end L4Factoidal.OWL.DS.Binary.Base64Tests

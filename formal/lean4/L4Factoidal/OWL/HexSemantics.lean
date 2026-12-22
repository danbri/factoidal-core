/-
OWL 2 Structural Specification §4.5 and XSD 1.1 Part 2 §§3.3.15, E.4.1.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Binary_Data
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#hexBinary

These relations describe the lexical space and mapping after any XML
whiteSpace processing. The octet sequences are coordinates in the value
space of xsd:hexBinary. OWL requires a separate, disjoint copy for
xsd:base64Binary even when the two sequences of octets coincide.
-/
import Init

namespace L4Factoidal.OWL.DS.Binary

/-- Production [24] and hexDigitMap. Both cases of A through F denote 10 through 15. -/
def HexDigit (c : Char) (n : Fin 16) : Prop :=
  (n.val < 10 ∧ c.toNat = '0'.toNat + n.val) ∨
  (10 ≤ n.val ∧ (c.toNat = 'A'.toNat + (n.val - 10) ∨
                  c.toNat = 'a'.toNat + (n.val - 10)))

theorem HexDigit.unique {c : Char} {m n : Fin 16}
    (hm : HexDigit c m) (hn : HexDigit c n) : m = n := by
  apply Fin.ext
  simp only [HexDigit, show '0'.toNat = 48 by rfl, show 'A'.toNat = 65 by rfl,
    show 'a'.toNat = 97 by rfl] at hm hn
  omega

theorem HexDigit.onto (n : Fin 16) : ∃ c, HexDigit c n := by
  have all : ∀ d : Fin 16, HexDigit (Char.ofNat (if d.val < 10 then
      '0'.toNat + d.val else 'A'.toNat + (d.val - 10))) d := by
    unfold HexDigit
    decide +kernel
  exact ⟨_, all n⟩

/-- Production [25] and hexOctetMap. The high four bits come first. -/
def HexOctet (hi lo : Char) (byte : Fin 256) : Prop :=
  ∃ a b : Fin 16, HexDigit hi a ∧ HexDigit lo b ∧ byte.val = 16 * a.val + b.val

theorem HexOctet.unique {hi lo : Char} {x y : Fin 256}
    (hx : HexOctet hi lo x) (hy : HexOctet hi lo y) : x = y := by
  obtain ⟨a, b, ha, hb, ex⟩ := hx
  obtain ⟨c, d, hc, hd, ey⟩ := hy
  rw [ha.unique hc, hb.unique hd] at ex
  exact Fin.ext (ex.trans ey.symm)

theorem HexOctet.onto (byte : Fin 256) : ∃ hi lo, HexOctet hi lo byte := by
  let a : Fin 16 := ⟨byte.val / 16, by omega⟩
  let b : Fin 16 := ⟨byte.val % 16, by omega⟩
  obtain ⟨hi, ha⟩ := HexDigit.onto a
  obtain ⟨lo, hb⟩ := HexDigit.onto b
  exact ⟨hi, lo, a, b, ha, hb, (Nat.div_add_mod byte.val 16).symm⟩

/-- Production [26] and hexBinaryMap. Concatenation preserves the order
and multiplicity of octets, including leading zeros. -/
inductive HexDigits : List Char → List (Fin 256) → Prop where
  | nil : HexDigits [] []
  | cons {hi lo x cs xs} : HexOctet hi lo x → HexDigits cs xs →
      HexDigits (hi :: lo :: cs) (x :: xs)

theorem HexDigits.unique {cs : List Char} {xs ys : List (Fin 256)}
    (h : HexDigits cs xs) (k : HexDigits cs ys) : xs = ys := by
  induction h generalizing ys with
  | nil => cases k; rfl
  | cons head _ ih =>
    cases k with
    | cons other tail => rw [head.unique other, ih tail]

theorem HexDigits.length {cs : List Char} {xs : List (Fin 256)}
    (h : HexDigits cs xs) : cs.length = 2 * xs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons]; omega

/-- The XSD lexical mapping as a relation between text and octet sequences. -/
def Hex (s : String) (bytes : List (Fin 256)) : Prop := HexDigits s.toList bytes

theorem hex_unique {s : String} {a b : List (Fin 256)}
    (ha : Hex s a) (hb : Hex s b) : a = b :=
  HexDigits.unique ha hb

theorem hex_onto (bs : List (Fin 256)) : ∃ s, Hex s bs := by
  induction bs with
  | nil => exact ⟨"", .nil⟩
  | cons b bs ih =>
    obtain ⟨s, h⟩ := ih
    obtain ⟨hi, lo, octet⟩ := HexOctet.onto b
    refine ⟨String.ofList (hi :: lo :: s.toList), ?_⟩
    rw [Hex, String.toList_ofList]
    exact .cons octet h

/-- Length facets apply to octets. Each octet takes two characters in the lexical form. -/
theorem hex_length {s : String} {bs : List (Fin 256)}
    (h : Hex s bs) : s.length = 2 * bs.length :=
  HexDigits.length h

theorem hex_no_odd {s : String} (odd : s.length % 2 = 1) (bs : List (Fin 256)) :
    ¬ Hex s bs := by
  intro h
  have := hex_length h
  omega

theorem hex_empty : Hex "" [] := .nil

/-- The personID literal in OWL 2 §4.5. -/
theorem hex_0203 : Hex "0203" [2, 3] :=
  .cons ⟨0, 2, by unfold HexDigit; decide, by unfold HexDigit; decide, rfl⟩
    (.cons ⟨0, 3, by unfold HexDigit; decide, by unfold HexDigit; decide, rfl⟩ .nil)

/-- The XSD §3.3.15 example and a mixed-case spelling denote the same two octets. -/
theorem hex_cases : Hex "0FB7" [15, 183] ∧ Hex "0fB7" [15, 183] := by
  have tail : HexDigits ['B', '7'] [183] :=
    .cons ⟨11, 7, by unfold HexDigit; decide, by unfold HexDigit; decide, rfl⟩ .nil
  exact ⟨.cons ⟨0, 15, by unfold HexDigit; decide, by unfold HexDigit; decide, rfl⟩ tail,
    .cons ⟨0, 15, by unfold HexDigit; decide, by unfold HexDigit; decide, rfl⟩ tail⟩

theorem hex_bad_digit (bs : List (Fin 256)) : ¬ Hex "0G" bs := by
  intro h
  change HexDigits ['0', 'G'] bs at h
  cases h with
  | cons octet _ =>
    obtain ⟨_, n, _, bad, _⟩ := octet
    have excluded : ∀ d, ¬ HexDigit 'G' d := by unfold HexDigit; decide +kernel
    exact excluded n bad

#print axioms hex_unique
#print axioms hex_onto
#print axioms hex_no_odd
#print axioms hex_empty
#print axioms hex_0203
#print axioms hex_cases
#print axioms hex_bad_digit

end L4Factoidal.OWL.DS.Binary

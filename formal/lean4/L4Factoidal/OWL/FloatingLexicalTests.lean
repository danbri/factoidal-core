/- XSD 1.1 floatRep and doubleRep before rounding, with no reader. -/
import L4Factoidal.OWL.FloatingLexical

namespace L4Factoidal.OWL.DS.Floating.LexicalTests
open Numeric

theorem specials :
    parse "INF" = some .posInf ∧ parse "+INF" = some .posInf ∧
    parse "-INF" = some .negInf ∧ parse "NaN" = some .nan :=
  ⟨parse_inf, parse_plus_inf, parse_neg_inf, parse_nan⟩

theorem signed_zero :
    parse "+0" = some (.number 0 false) ∧
    parse "-0" = some (.number 0 true) ∧ parse "+0" ≠ parse "-0" := by
  have pos : parse "+0" = some (.number 0 false) :=
    parse_iff.mpr (.finite (.whole (.numeral .plus ['0'] (by simp [digits]) (by decide))))
  have neg : parse "-0" = some (.number 0 true) :=
    parse_iff.mpr (.finite (.whole (.numeral .minus ['0'] (by simp [digits]) (by decide))))
  exact ⟨pos, neg, by rw [pos, neg]; decide⟩

private theorem spelling {ds : List Char} {x y : Input} {s : String} (h : Form ds x)
    (chars : ds = s.toList) (val : x = y) : parse s = some y := by
  rw [parse_iff, ← val, ← chars]
  exact h

theorem fractional_scientific : parse "-.5E+2" = some (.number (-50) true) :=
  spelling (.scientific
    (.point .minus [] ['5'] (by simp [digits]) (by simp [digits]) (by decide))
    (.inl rfl) (.numeral .plus ['2'] (by simp [digits]) (by decide)))
    (by decide +kernel) (by decide +kernel)

theorem negative_exponent : parse "1e-2" = some (.number (mkRat 1 100) false) :=
  spelling (.scientific
    (.whole (.numeral .omitted ['1'] (by simp [digits]) (by decide)))
    (.inr rfl) (.numeral .minus ['2'] (by simp [digits]) (by decide)))
    (by decide +kernel) (by decide +kernel)

theorem trailing_point : parse "+1.E3" = some (.number 1000 false) :=
  spelling (.scientific
    (.point .plus ['1'] [] (by simp [digits]) (by simp [digits]) (by decide))
    (.inl rfl) (.numeral .omitted ['3'] (by simp [digits]) (by decide)))
    (by decide +kernel) (by decide +kernel)

theorem zero_exponent_sign : parse "-0e-0" = some (.number 0 true) :=
  spelling (.scientific
    (.whole (.numeral .minus ['0'] (by simp [digits]) (by decide)))
    (.inr rfl) (.numeral .minus ['0'] (by simp [digits]) (by decide)))
    (by decide +kernel) (by decide +kernel)

/-- No implementation bound on the magnitude of an exponent enters
the grammar. Here the result stays symbolic. -/
theorem large_exponent :
    parse "1E50000" = some (.number ((10 : Rat) ^ (50000 : Int)) false) := by
  have exp : IntegerForm ['5','0','0','0','0'] 50000 :=
    .numeral .omitted ['5','0','0','0','0'] (by simp [digits]) (by decide)
  apply spelling (.scientific
    (.whole (.numeral .omitted ['1'] (by simp [digits]) (by decide))) (.inl rfl) exp)
    (by decide +kernel)
  change Input.number (1 * _) false = _
  rw [Rat.one_mul]

theorem wrong_sign (s : String) :
    parse s ≠ some (.number 17 true) ∧ parse s ≠ some (.number (-17) false) := by
  constructor
  · intro h
    exact (by decide : ¬ (17 : Rat) < 0) ((parse_sign h (by decide)).mp rfl)
  · intro h
    exact Bool.false_ne_true ((parse_sign h (by decide +kernel)).mpr (by decide +kernel))

private theorem rejected_special (s : String) (mem : 'N' ∈ s.toList)
    (bad : s.toList ≠ ['I','N','F'] ∧ s.toList ≠ ['+','I','N','F'] ∧
      s.toList ≠ ['-','I','N','F'] ∧ s.toList ≠ ['N','a','N']) : parse s = none := by
  cases h : parse s with
  | none => rfl
  | some x =>
    rcases (parse_iff.mp h).special_cases mem with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
    · exact False.elim (bad.1 e)
    · exact False.elim (bad.2.1 e)
    · exact False.elim (bad.2.2.1 e)
    · exact False.elim (bad.2.2.2 e)

theorem specials_exact :
    parse "-NaN" = none ∧ parse "+NaN" = none ∧ parse "INFINITY" = none ∧
    parse " INF" = none ∧ parse "NaN " = none := by
  repeat' first | constructor | apply rejected_special <;> decide +kernel

/-- No lexical form spells an exact third as the input to rounding. -/
theorem no_third (s : String) (b : Bool) : parse s ≠ some (.number (mkRat 1 3) b) := by
  intro h
  obtain ⟨z, k, eq⟩ := ((number_image _ _).mp ⟨s, h⟩).1
  rw [← Rat.mkRat_eq_div] at eq
  have e := (Rat.mkRat_eq_iff (by decide) (Nat.ne_of_gt (Nat.pow_pos (by decide)))).mp eq
  rw [Int.one_mul] at e
  have rem : (10 : Nat)^k % 3 = 1 := by
    clear e eq
    induction k with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
  omega

#print axioms specials_exact
#print axioms no_third
#print axioms specials
#print axioms signed_zero
#print axioms fractional_scientific
#print axioms negative_exponent
#print axioms trailing_point
#print axioms zero_exponent_sign
#print axioms large_exponent
#print axioms wrong_sign

end L4Factoidal.OWL.DS.Floating.LexicalTests

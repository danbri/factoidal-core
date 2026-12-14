/-
XML Schema 1.1 Part 2 §§3.3.7, D.2.2 and E.3.5.
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#dateTime

Every allowed finite decimal second admits a secondFrag spelling
with exactly two digits before the point. No precision limit is needed.
-/
import L4Factoidal.OWL.TimeLexical

namespace L4Factoidal.OWL.DS.Time
open Numeric

/-- A natural number fits into k decimal positions when it is less
than 10^k. Here we construct a witness, allowing leading zeroes. -/
theorem padded_digits {n k : Nat} (fit : n < 10^k) :
    ∃ ds, digits ds ∧ ds.length = k ∧ magnitude ds = n := by
  induction k generalizing n with
  | zero =>
    have eq : n = 0 := by simp at fit; omega
    exact ⟨[], by simp [digits], rfl, by rw [eq]; rfl⟩
  | succ k ih =>
    have pos : 0 < 10^k := Nat.pow_pos (by decide)
    have small : n / 10^k < 10 := by
      rw [Nat.div_lt_iff_lt_mul pos, Nat.mul_comm, ← Nat.pow_succ]
      exact fit
    obtain ⟨ds, valid, len, mag⟩ := ih (Nat.mod_lt n pos)
    refine ⟨(n / 10^k).digitChar :: ds, ?_, by simp [len], ?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | mem
      · rw [Nat.isDigit_digitChar]
        exact decide_eq_true small
      · exact valid _ mem
    · rw [magnitude_cons, len, mag]
      change 10 ^ k * ((n / 10 ^ k).digitChar.toNat - 48) + n % 10 ^ k = n
      rw [Nat.toNat_digitChar_sub_48_of_lt_ten small, Nat.div_add_mod]

theorem pair_digits {n : Nat} (h : n < 100) : ∃ p : Pair, p.shape ∧ p.val = n := by
  obtain ⟨ds, ok, len, mag⟩ := padded_digits (n := n) (k := 2) h
  rw [List.eq_getElem_of_length_eq_two ds len] at ok mag
  simp [digits] at ok
  exact ⟨(ds[0], ds[1]), ok, mag⟩

/-- Divide the scaled integer into whole seconds and the fractional
remainder. The width k of the latter is fixed by the denominator. -/
theorem secondsPart {q : Rat} (lo : 0 ≤ q) (hi : q < 60) (h : FiniteDecimal q) :
    ∃ (s : Pair) (f : List Char), s.shape ∧ s.val < 60 ∧ digits f ∧
      (((magnitude (s.1 :: s.2 :: f) : Nat) : Int) : Rat) / ((10 ^ f.length : Nat) : Rat) = q := by
  obtain ⟨z, k, rfl⟩ := h
  have pos : 0 < 10^k := Nat.pow_pos (by decide)
  have posQ := Rat.natCast_pos.mpr pos
  have nz : 0 ≤ z := by
    apply Rat.intCast_nonneg.mp
    rw [← Rat.not_lt]
    intro neg
    exact (Rat.not_lt.mpr lo) ((Rat.div_lt_iff posQ).mpr (by rw [Rat.zero_mul]; exact neg))
  have small : z.toNat / 10^k < 60 := by
    have ub := (Rat.div_lt_iff posQ).mp hi
    rw [Nat.div_lt_iff_lt_mul pos, ← Rat.natCast_lt_natCast, Rat.natCast_mul,
      ← Rat.intCast_natCast z.toNat, Int.toNat_of_nonneg nz]
    exact ub
  obtain ⟨s, valid, val⟩ := pair_digits (n := z.toNat / 10^k) (by omega)
  obtain ⟨f, digits, len, mag⟩ := padded_digits (Nat.mod_lt z.toNat pos)
  refine ⟨s, f, valid, val.symm ▸ small, digits, ?_⟩
  have eq : magnitude (s.1 :: s.2 :: f) = z.toNat := by
    change Nat.ofDigitChars 10 ([s.1, s.2] ++ f) 0 = _
    rw [Nat.ofDigitChars_append, Nat.ofDigitChars_eq_ofDigitChars_zero]
    change 10^f.length * s.val + magnitude f = _
    rw [len, val, mag, Nat.div_add_mod]
  rw [eq, len, Int.toNat_of_nonneg nz]

#print axioms padded_digits
#print axioms pair_digits
#print axioms secondsPart

end L4Factoidal.OWL.DS.Time

/-
XSD 1.1 Part 2, Appendix E, floatingPointRound.
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#f-floatPtRound

A magnitude |nV| is measured in units of 2^eMin, the least positive
subnormal. Let a/d be this exact number of units. Then p is cWidth and
k is the exponent relative to eMin after the underflow adjustment.
With k fixed the coefficient rounds a/(d * 2^k). These lemmas address
the magnitude. Sign and the two overflow tests belong to the format.
-/
import Init.Data.Rat

namespace L4Factoidal.OWL.DS.Floating

/-- Choose the least nonnegative exponent with a strict upper bound.
Truncated subtraction implements the clamp to eMin. -/
def shift (precision a d : Nat) : Nat := (a / d).log2 + 1 - precision

/-- Round the exact quotient to the nearest integer. At a tie choose
the even one of the two adjacent integers. -/
def nearest (a d : Nat) : Nat :=
  let m := a / d
  let r := a % d
  if 2 * r < d then m
  else if d < 2 * r then m + 1
  else if m % 2 = 0 then m else m + 1

variable {p a d k m n : Nat}

theorem shift_le_iff (hp : 0 < p) (hd : 0 < d) :
    shift p a d ≤ k ↔ a < 2^p * (d * 2^k) := by
  have cut : shift p a d ≤ k ↔ (a / d).log2 < p + k := by unfold shift; omega
  have bit : (a / d).log2 < p + k ↔ a / d < 2^(p+k) := by
    by_cases h : a / d = 0
    · rw [h]
      exact iff_of_true (by change 0 < p + k; omega) (Nat.pow_pos (by decide))
    · exact Nat.log2_lt h
  rw [cut, bit, Nat.div_lt_iff_lt_mul hd, Nat.pow_add, Nat.mul_assoc, Nat.mul_comm (2^k) d]

/-- The lower interval endpoint applies unless the exponent is already
at its minimum. At the upper endpoint the next binade begins. -/
theorem shift_eq_iff (hp : 0 < p) (hd : 0 < d) :
    shift p a d = k ↔ a < 2^p * (d * 2^k) ∧
      (k = 0 ∨ 2^p * (d * 2^(k-1)) ≤ a) := by
  rw [← Nat.not_lt, ← shift_le_iff hp hd, ← shift_le_iff hp hd]
  omega

theorem shift_bounds (hp : 0 < p) (hd : 0 < d) :
    a < 2^p * (d * 2^(shift p a d)) ∧
      (shift p a d = 0 ∨ 2^p * (d * 2^(shift p a d - 1)) ≤ a) :=
  (shift_eq_iff hp hd).mp rfl

theorem nearest_le (hd : 0 < d) (h : a < n * d) : nearest a d ≤ n := by
  have lt := (Nat.div_lt_iff_lt_mul hd).mpr h
  simp only [nearest]
  split
  · exact Nat.le_of_lt lt
  split
  · exact lt
  split <;> omega

theorem nearest_ge (hd : 0 < d) (h : n * d ≤ a) : n ≤ nearest a d := by
  have le := (Nat.le_div_iff_mul_le hd).mpr h
  simp only [nearest]
  split
  · exact le
  split
  · exact Nat.le_succ_of_le le
  split <;> omega

theorem nearest_exact (hd : 0 < d) (h : a = m * d) : nearest a d = m := by
  subst a
  simp [nearest, Nat.mul_div_cancel _ hd, hd]

/-- XSD's c is m + 1. Comparing twice the magnitude with the sum of
adjacent endpoints avoids computing any approximate midpoint. -/
theorem nearest_selection (hd : 0 < d) (lo : m * d ≤ a) (hi : a < (m + 1) * d) :
    nearest a d =
      if 2 * a < (2*m+1)*d then m
      else if (2*m+1)*d < 2*a then m+1
      else if m % 2 = 0 then m else m+1 := by
  have q : a / d = m := Nat.le_antisymm
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd).mpr hi))
    ((Nat.le_div_iff_mul_le hd).mpr lo)
  have r := Nat.mod_add_div' a d
  rw [q] at r
  have mid : (2*m+1)*d = 2*(m*d)+d := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  have left : 2*(a%d) < d ↔ 2*a < (2*m+1)*d := by rw [mid]; omega
  have right : d < 2*(a%d) ↔ (2*m+1)*d < 2*a := by rw [mid]; omega
  simp only [nearest, q, left, right]

theorem nearest_midpoint (hd : 0 < d) (tie : 2*a = (2*m+1)*d) :
    (nearest a d = m ∨ nearest a d = m + 1) ∧ nearest a d % 2 = 0 := by
  have mid := tie
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at mid
  have lo : m * d ≤ a := by omega
  have hi : a < (m+1) * d := by rw [Nat.add_mul, Nat.one_mul]; omega
  rw [nearest_selection hd lo hi, tie, if_neg (Nat.lt_irrefl _), if_neg (Nat.lt_irrefl _)]
  split <;> omega

/-- The distance to the selected coefficient is at most half a unit.
Both inequalities are stated without subtraction, including at zero. -/
theorem nearest_error (hd : 0 < d) :
    2 * a ≤ 2 * (nearest a d * d) + d ∧ 2 * (nearest a d * d) ≤ 2 * a + d := by
  have hi : a < (a / d + 1) * d :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have lo := Nat.div_mul_le_self a d
  have step : (a / d + 1) * d = (a / d) * d + d := by rw [Nat.add_mul, Nat.one_mul]
  rw [nearest_selection hd lo hi]
  rw [Nat.add_mul, Nat.one_mul] at hi
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  split
  · omega
  split
  · omega
  split <;> omega

/-- The exact rational magnitude lies below a given power-of-two
boundary precisely when that shift is large enough. -/
theorem shift_le_iff_rat (hp : 0 < p) (hd : 0 < d) :
    shift p a d ≤ k ↔ (a : Rat) / d < (2 : Rat)^p * 2^k := by
  rw [shift_le_iff hp hd, Rat.div_lt_iff (Rat.natCast_pos.mpr hd),
    ← Rat.natCast_lt_natCast (a := a), Nat.mul_comm d, ← Nat.mul_assoc]
  simp only [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat]

private theorem quotient_lt (hd : 0 < d) :
    (a : Rat) / d < (m : Rat) ↔ a < m*d := by
  rw [Rat.div_lt_iff (Rat.natCast_pos.mpr hd), ← Rat.natCast_mul, Rat.natCast_lt_natCast]

private theorem le_quotient (hd : 0 < d) :
    (m : Rat) ≤ (a : Rat) / d ↔ m*d ≤ a := by
  rw [← Rat.not_lt, quotient_lt hd, Nat.not_lt]

/-- Reference midpoint law over rational magnitudes. Each comparison
to the midpoint m + 1/2 is multiplied by two on both sides. -/
theorem nearest_selection_rat (hd : 0 < d) (lo : (m : Rat) ≤ (a : Rat) / d)
    (hi : (a : Rat) / d < ((m + 1 : Nat) : Rat)) :
    nearest a d =
      if 2 * ((a : Rat) / d) < 2 * (m : Rat) + 1 then m
      else if 2 * (m : Rat) + 1 < 2 * ((a : Rat) / d) then m+1
      else if m % 2 = 0 then m else m+1 := by
  have pos : 0 < (d : Rat) := Rat.natCast_pos.mpr hd
  have left : 2 * ((a : Rat) / d) < 2 * (m : Rat) + 1 ↔ 2*a < (2*m+1)*d := by
    rw [← Rat.mul_lt_mul_right pos, Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt pos),
      ← Rat.natCast_lt_natCast (a := 2*a)]
    simp
  have right : 2 * (m : Rat) + 1 < 2 * ((a : Rat) / d) ↔ (2*m+1)*d < 2*a := by
    rw [← Rat.mul_lt_mul_right pos, Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt pos),
      ← Rat.natCast_lt_natCast (b := 2*a)]
    simp
  simp only [left, right]
  exact nearest_selection hd ((le_quotient hd).mp lo) ((quotient_lt hd).mp hi)

/-- An unreduced fraction and its reduced form select the same
exponent. -/
theorem shift_congr {b e : Nat} (hp : 0 < p) (hd : 0 < d) (he : 0 < e)
    (eq : (a : Rat) / d = (b : Rat) / e) : shift p a d = shift p b e := by
  apply Nat.le_antisymm
  · rw [shift_le_iff_rat hp hd, eq, ← shift_le_iff_rat hp he]
    exact Nat.le_refl _
  · rw [shift_le_iff_rat hp he, ← eq, ← shift_le_iff_rat hp hd]
    exact Nat.le_refl _

/-- Rounding depends on the rational input, independently of the
chosen numerator and positive denominator. -/
theorem nearest_congr {b e : Nat} (hd : 0 < d) (he : 0 < e)
    (eq : (a : Rat) / d = (b : Rat) / e) : nearest a d = nearest b e := by
  have lo : ((a / d : Nat) : Rat) ≤ (a : Rat) / d :=
    (le_quotient hd).mpr (Nat.div_mul_le_self a d)
  have hi : (a : Rat) / d < ((a / d + 1 : Nat) : Rat) :=
    (quotient_lt hd).mpr ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _))
  rw [nearest_selection_rat hd lo hi, eq]
  rw [eq] at lo hi
  exact (nearest_selection_rat he lo hi).symm

/-- Rescaling both fractions by one binary unit preserves identity.
This applies in particular at the common exponent from shift_congr. -/
theorem nearest_scaled_congr {b e : Nat} (hd : 0 < d) (he : 0 < e)
    (eq : (a : Rat) / d = (b : Rat) / e) (k : Nat) :
    nearest a (d * 2^k) = nearest b (e * 2^k) := by
  have hk : 0 < (2 : Nat)^k := Nat.pow_pos (by decide)
  apply nearest_congr (Nat.mul_pos hd hk) (Nat.mul_pos he hk)
  have scaled (x y : Nat) :
      (x : Rat) / ((y * 2^k : Nat) : Rat) =
        ((x : Rat) / y) / ((2^k : Nat) : Rat) := by
    rw [Rat.natCast_mul, Rat.mul_comm (y : Rat), Rat.div_def, Rat.inv_mul_rev,
      ← Rat.mul_assoc]
    rfl
  rw [scaled, scaled, eq]

#print axioms shift_le_iff
#print axioms shift_eq_iff
#print axioms nearest_le
#print axioms nearest_ge
#print axioms nearest_error
#print axioms nearest_exact
#print axioms nearest_selection
#print axioms nearest_midpoint
#print axioms shift_congr
#print axioms nearest_congr
#print axioms nearest_scaled_congr

end L4Factoidal.OWL.DS.Floating

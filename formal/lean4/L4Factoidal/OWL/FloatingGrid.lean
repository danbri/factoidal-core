/-
XSD 1.1 Part 2 §§3.3.4.1 and 3.3.5.1.
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#float

Finite magnitudes in units of the least positive subnormal. An interval
of integer ticks need not contain a representable magnitude. The spacing
at its lower bound determines the first candidate. The same result
applies to the absolute values of negative numbers in reverse order.
-/
import L4Factoidal.OWL.FloatingRounding

namespace L4Factoidal.OWL.DS.Floating

/-- Round upward on the format's grid. At a bound exceeding the largest
finite magnitude this is an integer calculation only. -/
def nextTick (f : Format) (n : Nat) : Nat :=
  let k := shift f.precision n 1
  ((n + 2^k - 1) / 2^k) * 2^k

private theorem ceil_le {d m n : Nat} (hd : 0 < d) :
    (n + d - 1) / d ≤ m ↔ n ≤ m * d := by
  rw [Nat.div_le_iff_le_mul_add_pred hd, Nat.mul_comm d]
  omega

theorem le_nextTick (f : Format) (n : Nat) : n ≤ nextTick f n :=
  (ceil_le (Nat.pow_pos (by decide : 0 < 2))).mp (Nat.le_refl _)

variable {f : Format} {n m : Nat} {t : Int}

private theorem shift_bound {j u : Nat} (small : u < 2^f.precision)
    (h : n ≤ u * 2^j) : shift f.precision n 1 ≤ j := by
  apply (shift_le_iff (precision_pos f) (by decide : 0 < 1)).mpr
  rw [Nat.one_mul]
  exact Nat.lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_right small (Nat.pow_pos (by decide)))

/-- Every admissible representation at or above n has a shift at least
as large as the chosen one, so its tick count is a multiple of the
chosen spacing. -/
theorem nextTick_le (sp : space f (.finite t)) (h : n ≤ t.natAbs) :
    nextTick f n ≤ t.natAbs := by
  obtain ⟨j, _, u, hu, eq⟩ := sp
  rw [eq, Int.natAbs_mul, Int.natAbs_natCast] at h ⊢
  let k := shift f.precision n 1
  have le : k ≤ j := shift_bound hu h
  have multiple : u.natAbs * 2^j = (u.natAbs * 2^(j-k)) * 2^k := by
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel le]
  rw [multiple] at h ⊢
  exact Nat.mul_le_mul_right _ ((ceil_le (Nat.pow_pos (by decide : 0 < 2))).mpr h)

theorem nextTick_exact (sp : space f (.finite t)) :
    nextTick f t.natAbs = t.natAbs :=
  Nat.le_antisymm (nextTick_le sp (Nat.le_refl _)) (le_nextTick _ _)

/-- Unless the chosen exponent is maximal, rounding upward can carry
into its successor. At the maximal exponent the bound on n precludes
such a carry. -/
theorem space_nextTick (h : n ≤ f.maxTicks) :
    space f (.finite (↑(nextTick f n))) := by
  let k := shift f.precision n 1
  let u := (n + 2^k - 1) / 2^k
  have hp := precision_pos f
  have small : 2^f.precision - 1 < (2 : Nat)^f.precision :=
    Nat.sub_one_lt (Nat.ne_of_gt (Nat.pow_pos (by decide)))
  have hk : k ≤ f.steps := shift_bound small h
  have bound : u ≤ 2^f.precision := by
    apply (ceil_le (Nat.pow_pos (by decide : 0 < 2))).mpr
    have lt := (shift_le_iff hp (by decide : 0 < 1)).mp (Nat.le_refl k)
    rw [Nat.one_mul] at lt
    exact Nat.le_of_lt lt
  change space f (.finite (↑(u * 2^k : Nat)))
  rcases Nat.eq_or_lt_of_le bound with carry | fits
  · have step : k < f.steps := by
      apply Nat.lt_of_le_of_ne hk
      intro same
      have limit : u ≤ 2^f.precision - 1 :=
        (ceil_le (Nat.pow_pos (by decide : 0 < 2))).mpr (by rw [same]; exact h)
      exact Nat.not_le_of_gt small (carry ▸ limit)
    have narrow : 2^(f.precision - 1) < (2 : Nat)^f.precision :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (by omega)
    have next : u * 2^k = 2^(f.precision - 1) * 2^(k+1) := by
      rw [carry, ← Nat.pow_add, ← Nat.pow_add,
        show f.precision + k = f.precision - 1 + (k+1) by omega]
    rw [next]
    exact signed_mem narrow step false
  · exact signed_mem fits hk false

/-- Exact test for a representable magnitude in a closed interval of
ticks. At magnitude zero this concerns existence only, since both
signed zero values have the same rank in XSD comparisons. -/
theorem nextTick_interval :
    (∃ t : Int, space f (.finite t) ∧ n ≤ t.natAbs ∧ t.natAbs ≤ m) ↔
      n ≤ f.maxTicks ∧ nextTick f n ≤ m := by
  constructor
  · rintro ⟨t, sp, lo, hi⟩
    exact ⟨Nat.le_trans lo (finite_bound sp), Nat.le_trans (nextTick_le sp lo) hi⟩
  · rintro ⟨bounded, fits⟩
    exact ⟨_, space_nextTick bounded, le_nextTick _ _, fits⟩

#print axioms le_nextTick
#print axioms nextTick_le
#print axioms nextTick_exact
#print axioms space_nextTick
#print axioms nextTick_interval

end L4Factoidal.OWL.DS.Floating

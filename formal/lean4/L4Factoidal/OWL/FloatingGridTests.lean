/-
Controls for the binary spacing changes in XSD 1.1 Part 2 §§3.3.4.1
and 3.3.5.1, in counts of the smallest positive subnormal.
-/
import L4Factoidal.OWL.FloatingGrid

namespace L4Factoidal.OWL.DS.Floating.GridTests

theorem endpoints (f : Format) :
    nextTick f 0 = 0 ∧ nextTick f 1 = 1 ∧ nextTick f f.maxTicks = f.maxTicks :=
  ⟨nextTick_exact (space_zero f), nextTick_exact (space_one f), nextTick_exact (space_max f)⟩

/-- Spacing first increases from one tick to two. -/
theorem first_gap (f : Format) :
    nextTick f (2^f.precision - 1) = 2^f.precision - 1 ∧
    nextTick f (2^f.precision) = 2^f.precision ∧
    nextTick f (2^f.precision + 1) = 2^f.precision + 2 := by
  cases f <;> decide

theorem no_first_interior (f : Format) :
    ¬ ∃ t : Int, space f (.finite t) ∧
      2^f.precision + 1 ≤ t.natAbs ∧ t.natAbs ≤ 2^f.precision + 1 := by
  rw [nextTick_interval, (first_gap f).2.2]
  omega

/-- A carry into a new exponent changes the spacing again. -/
theorem carry (f : Format) :
    nextTick f (2^(f.precision+2) - 1) = 2^(f.precision+2) ∧
    nextTick f (2^(f.precision+2) + 1) = 2^(f.precision+2) + 8 := by
  cases f <;> decide

/-- Once spacing reaches 512 ticks all 511 intervening integers are
absent, on the negative side as well as the positive side. -/
theorem wider_gap (f : Format) :
    ¬ ∃ t : Int, space f (.finite t) ∧
      2^(f.precision+8) + 1 ≤ t.natAbs ∧ t.natAbs ≤ 2^(f.precision+8) + 511 := by
  have first : nextTick f (2^(f.precision+8) + 1) = 2^(f.precision+8) + 512 := by
    cases f <;> decide
  rw [nextTick_interval, first]
  omega

section UpperRange
set_option exponentiation.threshold 2098

theorem includes_next (f : Format) :
    ∃ t : Int, space f (.finite t) ∧
      2^(f.precision+8) + 1 ≤ t.natAbs ∧ t.natAbs ≤ 2^(f.precision+8) + 512 := by
  rw [nextTick_interval]
  cases f <;> decide

/-- At the largest exponent the gap before maxTicks spans 2^steps - 1
missing tick counts. -/
theorem last_spacing (f : Format) :
    nextTick f (f.maxTicks - 2^f.steps + 1) = f.maxTicks := by
  have exponent : shift f.precision (f.maxTicks - 2^f.steps + 1) 1 = f.steps := by
    apply (shift_eq_iff (precision_pos f) (by decide)).mpr
    cases f <;> decide
  simp only [nextTick, exponent]
  cases f <;> decide

end UpperRange

theorem past_limit (f : Format) (n : Nat) :
    ¬ ∃ t : Int, space f (.finite t) ∧ f.maxTicks + 1 ≤ t.natAbs ∧ t.natAbs ≤ n := by
  rw [nextTick_interval]
  omega

#print axioms endpoints
#print axioms first_gap
#print axioms no_first_interior
#print axioms carry
#print axioms wider_gap
#print axioms includes_next
#print axioms last_spacing
#print axioms past_limit

end L4Factoidal.OWL.DS.Floating.GridTests

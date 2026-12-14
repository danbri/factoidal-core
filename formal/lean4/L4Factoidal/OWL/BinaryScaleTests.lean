/-
Exact rational controls for XSD 1.1 Part 2 Appendix E, floatingPointRound.
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#f-floatPtRound

All magnitudes are counts of the smallest positive subnormal for the
format in question. The tests concern exponent and coefficient selection.
-/
import L4Factoidal.OWL.BinaryScale

namespace L4Factoidal.OWL.DS.Floating.BinaryScaleTests

theorem half_tick :
    shift 24 1 2 = 0 ∧ nearest 1 2 = 0 ∧ nearest 499 1000 = 0 ∧ nearest 501 1000 = 1 := by
  decide

theorem ties_to_even :
    nearest 3 2 = 2 ∧ nearest 5 2 = 2 ∧ nearest 7 2 = 4 ∧ nearest 9 2 = 4 := by
  decide

theorem odd_denominator :
    nearest 7 3 = 2 ∧ nearest 8 3 = 3 ∧ nearest 9 3 = 3 := by
  decide

/-- The first spacing change. The upper endpoint belongs to the next
interval and the two following midpoints round in opposite directions. -/
theorem first_step :
    shift 24 (2^24*3-1) 3 = 0 ∧ shift 24 (2^24*3) 3 = 1 ∧
    nearest (2^24+1) 2 = 2^23 ∧ nearest (2^24+3) 2 = 2^23+2 := by
  decide

section Carries
set_option exponentiation.threshold 2098

/-- For float the largest shift is 104 - (-149) = 253. Just below
the final midpoint the largest finite coefficient survives. At the
midpoint it carries to 2^24, triggering the final overflow test. -/
theorem float_carry :
    shift 24 (2^277 - 2^252) 1 = 253 ∧
    nearest (2^277 - 2^252 - 1) (2^253) = 2^24 - 1 ∧
    nearest (2^277 - 2^252) (2^253) = 2^24 ∧
    shift 24 (2^277) 1 = 254 := by
  rw [shift_eq_iff (by decide) (by decide), shift_eq_iff (by decide) (by decide)]
  decide

/-- The corresponding double exponents are 971 and -1074. -/
theorem double_carry :
    shift 53 (2^2098 - 2^2044) 1 = 2045 ∧
    nearest (2^2098 - 2^2044 - 1) (2^2045) = 2^53 - 1 ∧
    nearest (2^2098 - 2^2044) (2^2045) = 2^53 ∧
    shift 53 (2^2098) 1 = 2046 := by
  rw [shift_eq_iff (by decide) (by decide), shift_eq_iff (by decide) (by decide)]
  decide

end Carries

#print axioms half_tick
#print axioms ties_to_even
#print axioms odd_denominator
#print axioms first_step
#print axioms float_carry
#print axioms double_carry

end L4Factoidal.OWL.DS.Floating.BinaryScaleTests

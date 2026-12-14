/-
Controls for XSD 1.1 Part 2 §3.3.7 and E.3.2. Dates use the
proleptic Gregorian calendar. No historical calendar switch is applied.
-/
import L4Factoidal.OWL.TimeCalendar

namespace L4Factoidal.OWL.DS.Time.CalendarTests

theorem leap_centuries :
    ¬ calendar 1900 2 29 ∧ calendar 2000 2 29 ∧ ¬ calendar 2100 2 29 ∧
    calendar 0 2 29 ∧ calendar (-4) 2 29 ∧
    ¬ calendar (-100) 2 29 ∧ calendar (-400) 2 29 := by
  decide

theorem month_limits :
    ¬ calendar 2024 0 1 ∧ ¬ calendar 2024 13 1 ∧
    ¬ calendar 2024 1 0 ∧ ¬ calendar 2024 2 30 ∧ ¬ calendar 2024 4 31 ∧
    calendar 2024 7 31 ∧ calendar 2024 8 31 := by
  decide

theorem february :
    midnight 1900 2 28 none = ⟨1900, 3, 1, 0, 0, 0, none⟩ ∧
    midnight 2000 2 28 none = ⟨2000, 2, 29, 0, 0, 0, none⟩ ∧
    midnight 2000 2 29 none = ⟨2000, 3, 1, 0, 0, 0, none⟩ := by
  decide

theorem era :
    midnight (-1) 12 31 (some 840) = ⟨0, 1, 1, 0, 0, 0, some 840⟩ ∧
    midnight 0 12 31 (some (-840)) = ⟨1, 1, 1, 0, 0, 0, some (-840)⟩ := by
  decide

theorem offset_optional :
    midnight 2024 12 31 none ≠ midnight 2024 12 31 (some 0) := by
  decide

theorem offset_range (z : Int) :
    valid (midnight 2024 6 30 (some z)) ↔ -840 ≤ z ∧ z ≤ 840 := by
  constructor
  · intro h
    exact h.2.2.2.2.2.2 z (midnight_zone _ _ _ _)
  · intro hz
    apply midnight_valid (by decide)
    intro i eq
    cases eq
    exact hz

theorem offset_endpoints :
    valid (midnight 2024 6 30 (some 840)) ∧ valid (midnight 2024 6 30 (some (-840))) ∧
    ¬ valid (midnight 2024 6 30 (some 841)) ∧ ¬ valid (midnight 2024 6 30 (some (-841))) := by
  simp only [offset_range]
  decide

/-- Arbitrarily large year fields and arbitrarily fine decimal
fractions remain available in the value space. -/
theorem decimal_precision (y : Int) (k : Nat) :
    valid ⟨y, 1, 1, 23, 59, 1 / ((10^k : Nat) : Rat), none⟩ := by
  have den : 0 < (10 : Nat)^k := Nat.pow_pos (by decide)
  have pos := Rat.natCast_pos.mpr den
  dsimp only [valid]
  refine ⟨?_, by decide, by decide, ?_, ?_, ⟨1, k, rfl⟩, ?_⟩
  · simp [calendar, daysInMonth]
  · exact Rat.mul_nonneg (by decide : (0 : Rat) ≤ 1) (Rat.le_of_lt (Rat.inv_pos.mpr pos))
  · rw [Rat.div_lt_iff pos]
    have h : 1 < 60 * (10 : Nat)^k := by omega
    simpa using Rat.natCast_lt_natCast.mpr h
  · simp

theorem no_unadjusted_hour :
    ¬ valid ⟨2024, 12, 31, 24, 0, 0, none⟩ :=
  fun h => Nat.lt_irrefl 24 h.2.1

theorem no_leap_second :
    ¬ valid ⟨2016, 12, 31, 23, 59, 60, some 0⟩ :=
  fun h => (by decide : ¬ (60 : Rat) < 60) h.2.2.2.2.1

#print axioms leap_centuries
#print axioms february
#print axioms era
#print axioms offset_range
#print axioms decimal_precision
#print axioms no_leap_second

end L4Factoidal.OWL.DS.Time.CalendarTests

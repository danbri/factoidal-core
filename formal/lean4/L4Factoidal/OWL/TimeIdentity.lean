/-
OWL 2 Structural Specification §4.7 and XSD 1.1 Part 2 §§3.3.7, D.2.1.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Time_Instants
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#dateTime

A valid dateTime value is determined by its exact timeline position
and timezone offset, including the case in which the offset is absent.
-/
import L4Factoidal.OWL.TimeOrder

namespace L4Factoidal.OWL.DS.Time

private theorem years_mono {y z : Int} (h : y ≤ z) :
    daysBeforeYear y ≤ daysBeforeYear z := by
  dsimp only [daysBeforeYear]
  omega

private theorem months_mono (y : Int) {m n : Nat} (h : m ≤ n) :
    daysInFirstMonths y m ≤ daysInFirstMonths y n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [daysInFirstMonths]
    omega

private theorem add_month {y : Int} {m : Nat} (h : 1 ≤ m) :
    daysInFirstMonths y m = daysInFirstMonths y (m - 1) + daysInMonth y m := by
  cases m
  · omega
  · rfl

private theorem in_year {y : Int} {m d : Nat} (h : calendar y m d) :
    daysBeforeYear y ≤ dayNumber y m d ∧ dayNumber y m d < daysBeforeYear (y+1) := by
  obtain ⟨m1, m12, d1, dend⟩ := h
  rw [daysBeforeYear_succ, dayNumber, Nat.min_eq_right (by omega)]
  have endMonth := months_mono y m12
  rw [add_month m1] at endMonth
  omega

private theorem month_lt {y : Int} {m n d a : Nat}
    (hx : calendar y m d) (hy : calendar y n a) (h : m < n) :
    dayNumber y m d < dayNumber y n a := by
  obtain ⟨m1, m12, _, dend⟩ := hx
  obtain ⟨_, n12, a1, _⟩ := hy
  unfold dayNumber
  rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
  have sep := months_mono y (show m ≤ n - 1 by omega)
  rw [add_month m1] at sep
  omega

theorem dayNumber_injective {y z : Int} {m n d a : Nat}
    (hx : calendar y m d) (hy : calendar z n a) (eq : dayNumber y m d = dayNumber z n a) :
    y = z ∧ m = n ∧ d = a := by
  have year : y = z := by
    have x := in_year hx
    have w := in_year hy
    rcases Int.lt_trichotomy y z with lt | same | gt
    · have := years_mono (show y + 1 ≤ z by omega)
      omega
    · exact same
    · have := years_mono (show z + 1 ≤ y by omega)
      omega
  subst z
  have month : m = n := by
    rcases Nat.lt_trichotomy m n with lt | same | gt
    · have := month_lt hx hy lt
      omega
    · exact same
    · have := month_lt hy hx gt
      omega
  subst n
  unfold dayNumber at eq
  exact ⟨rfl, rfl, by omega⟩

private theorem second_bounds {x : Value} (h : valid x) :
    0 ≤ x.second.floor ∧ x.second.floor < 60 :=
  ⟨Rat.le_floor_iff.mpr h.2.2.2.1, Rat.floor_lt_iff.mpr h.2.2.2.2.1⟩

/-- The integral day, hour and minute can be recovered by flooring
the timeline position. No fractional second is discarded in the final
step, which uses equality of the full rational values. -/
theorem timeOnTimeline_injective {x y : Value} (hx : valid x) (hy : valid y)
    (hz : x.zone = y.zone) (h : timeOnTimeline x = timeOnTimeline y) : x = y := by
  have xs := second_bounds hx
  have ys := second_bounds hy
  obtain ⟨xc, xh, xm, _⟩ := hx
  obtain ⟨yc, yh, ym, _⟩ := hy
  simp only [timeOnTimeline, hz] at h
  have hf := congrArg Rat.floor h
  rw [Rat.add_comm _ x.second, Rat.add_comm _ y.second, Rat.floor_add_intCast,
    Rat.floor_add_intCast] at hf
  have day : dayNumber x.year x.month x.day = dayNumber y.year y.month y.day := by omega
  have hr : x.hour = y.hour := by omega
  have mi : x.minute = y.minute := by omega
  rw [day, hr, mi] at h
  have sec := Rat.add_left_cancel _ h
  obtain ⟨year, month, date⟩ := dayNumber_injective xc yc day
  cases x
  cases y
  simp only [Value.mk.injEq] at *
  exact ⟨year, month, date, hr, mi, sec, hz⟩

theorem equal_same_zone_iff {x y : Value} (hx : valid x) (hy : valid y)
    (hz : x.zone = y.zone) : equal x y ↔ x = y :=
  ⟨fun h => timeOnTimeline_injective hx hy hz h.2, fun h => h ▸ equal_refl _⟩

theorem identity_iff {x y : Value} (hx : valid x) (hy : valid y) :
    x = y ↔ equal x y ∧ x.zone = y.zone :=
  ⟨fun h => h ▸ ⟨equal_refl _, rfl⟩, fun h => (equal_same_zone_iff hx hy h.2).mp h.1⟩

#print axioms dayNumber_injective
#print axioms timeOnTimeline_injective
#print axioms identity_iff

end L4Factoidal.OWL.DS.Time

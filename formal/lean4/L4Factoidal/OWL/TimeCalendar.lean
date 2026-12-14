/-
XSD 1.1 Part 2 §§3.3.7, 3.4.28, D.2.1 and E.3.
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#dateTime

Calendar fields of dateTime and dateTimeStamp. The proleptic Gregorian
calendar uses year zero for 1 BCE. The offset counts minutes east of UTC.
Equality of these records is identity of the seven fields. Comparison
on the timeline is a separate relation.
-/
import L4Factoidal.OWL.NumericSpaces

namespace L4Factoidal.OWL.DS.Time

structure Value where
  year : Int
  month : Nat
  day : Nat
  hour : Nat
  minute : Nat
  second : Rat
  zone : Option Int
  deriving DecidableEq, Repr

def leap (y : Int) : Prop := y % 400 = 0 ∨ (y % 4 = 0 ∧ y % 100 ≠ 0)

instance (y : Int) : Decidable (leap y) := by unfold leap; infer_instance

/-- E.3.2, daysInMonth with the year present. -/
def daysInMonth (y : Int) (m : Nat) : Nat :=
  if m = 2 then if leap y then 29 else 28
  else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30
  else 31

abbrev calendar (y : Int) (m d : Nat) : Prop :=
  1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ daysInMonth y m

def valid (x : Value) : Prop :=
  calendar x.year x.month x.day ∧ x.hour < 24 ∧ x.minute < 60 ∧
  0 ≤ x.second ∧ x.second < 60 ∧ Numeric.FiniteDecimal x.second ∧
  (∀ z, x.zone = some z → -840 ≤ z ∧ z ≤ 840)

/-- E.3, dateTimeLexicalMap on endOfDayFrag. Normalisation advances
the local date before any timeline calculation. -/
def midnight (y : Int) (m d : Nat) (z : Option Int) : Value :=
  if d < daysInMonth y m then ⟨y, m, d+1, 0, 0, 0, z⟩
  else if m < 12 then ⟨y, m+1, 1, 0, 0, 0, z⟩
  else ⟨y+1, 1, 1, 0, 0, 0, z⟩

theorem daysInMonth_bounds (y : Int) (m : Nat) :
    28 ≤ daysInMonth y m ∧ daysInMonth y m ≤ 31 := by
  unfold daysInMonth
  split <;> split <;> decide

variable {y : Int} {m d : Nat} {z : Option Int}

theorem calendar.day_bound (h : calendar y m d) : d ≤ 31 :=
  Nat.le_trans h.2.2.2 (daysInMonth_bounds y m).2

theorem february29_iff (y : Int) : calendar y 2 29 ↔ leap y := by
  by_cases h : leap y <;> simp [calendar, daysInMonth, h]

/-- The 400-year cycle holds across the common-era boundary as well. -/
theorem leap_period (y : Int) : leap (y + 400) ↔ leap y := by
  unfold leap
  omega

theorem daysInMonth_period (y : Int) (m : Nat) :
    daysInMonth (y + 400) m = daysInMonth y m := by
  simp only [daysInMonth, leap_period]

theorem calendar_period (y : Int) (m d : Nat) :
    calendar (y + 400) m d ↔ calendar y m d := by
  simp only [calendar, daysInMonth_period]

theorem midnight_day (h : d < daysInMonth y m) (z : Option Int) :
    midnight y m d z = ⟨y, m, d+1, 0, 0, 0, z⟩ := if_pos h

theorem midnight_month (h : m < 12) (y : Int) (z : Option Int) :
    midnight y m (daysInMonth y m) z = ⟨y, m+1, 1, 0, 0, 0, z⟩ := by
  simp [midnight, h]

theorem midnight_year (y : Int) (z : Option Int) :
    midnight y 12 31 z = ⟨y+1, 1, 1, 0, 0, 0, z⟩ := by
  simp [midnight, daysInMonth]

private theorem at_start (h : calendar y m d)
    (hz : ∀ i, z = some i → -840 ≤ i ∧ i ≤ 840) :
    valid ⟨y, m, d, 0, 0, 0, z⟩ := by
  dsimp only [valid]
  exact ⟨h, by decide, by decide, by decide, by decide, Numeric.integer_is_finite_decimal 0, hz⟩

theorem midnight_valid (h : calendar y m d)
    (hz : ∀ i, z = some i → -840 ≤ i ∧ i ≤ 840) : valid (midnight y m d z) := by
  obtain ⟨h₁, h₂, _, _⟩ := h
  unfold midnight
  split
  · exact at_start ⟨h₁, h₂, Nat.succ_pos _, by assumption⟩ hz
  split
  · exact at_start ⟨Nat.succ_pos _, by assumption, Nat.le_refl _,
      Nat.le_trans (by decide) (daysInMonth_bounds _ _).1⟩ hz
  · exact at_start ⟨by decide, by decide, by decide,
      Nat.le_trans (by decide) (daysInMonth_bounds _ _).1⟩ hz

@[simp] theorem midnight_zone (y : Int) (m d : Nat) (z : Option Int) :
    (midnight y m d z).zone = z := by
  unfold midnight
  split
  · rfl
  split <;> rfl

#print axioms february29_iff
#print axioms calendar_period
#print axioms midnight_year
#print axioms midnight_valid
#print axioms midnight_zone

end L4Factoidal.OWL.DS.Time

/-
XML Schema 1.1 Part 2 §§3.3.7, 3.4.28, D.2.1 and E.3.4.
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/
OWL 2 Structural Specification §4.7, second edition.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Time_Instants

This model covers dateTime and dateTimeStamp, where all calendar and
clock fields are present. Only the timezone offset may be absent.
Calendar validity and end-of-day normalisation are in TimeCalendar.
-/
import L4Factoidal.OWL.TimeCalendar
import L4Factoidal.OWL.DatatypeVocabulary

namespace L4Factoidal.OWL.DS.Time
open L4Factoidal.RDF Struct.DL.DatatypeVocabulary

/-- E.3.4 uses floor division, including for years before year one. -/
def daysBeforeYear (y : Int) : Int :=
  let yr := y - 1
  365 * yr + yr / 400 - yr / 100 + yr / 4

def daysInFirstMonths (y : Int) : Nat → Nat
  | 0 => 0
  | n+1 => daysInFirstMonths y n + daysInMonth y (n+1)

/-- Day zero is January 1 of year one. The sum contains each complete
month before the given date, at most eleven on a valid input. -/
def dayNumber (y : Int) (m d : Nat) : Int :=
  daysBeforeYear y + daysInFirstMonths y (min 12 (m - 1)) + d - 1

/-- E.3.4. Subtract the offset in minutes east of UTC. If it is
absent, no subtraction occurs. The exact fraction of a second is
added after the integral computation, with no precision limit. -/
def timeOnTimeline (x : Value) : Rat :=
  let days := dayNumber x.year x.month x.day
  let minutes := (x.minute : Int) - x.zone.getD 0
  ((86400 * days + 3600 * (x.hour : Int) + 60 * minutes : Int) : Rat) + x.second

/-- Comparison equality is distinct from the identity of the full
record. Offsets may differ but must agree in presence or absence. -/
def equal (x y : Value) : Prop :=
  x.zone.isSome = y.zone.isSome ∧ timeOnTimeline x = timeOnTimeline y

/-- D.2.1. With just one offset absent, strict order must survive
both imputations. Fourteen hours is 50400 seconds. -/
def less (x y : Value) : Prop :=
  if x.zone.isSome = y.zone.isSome then timeOnTimeline x < timeOnTimeline y
  else timeOnTimeline x + 50400 < timeOnTimeline y

instance (x y : Value) : Decidable (equal x y) := by unfold equal; infer_instance
instance (x y : Value) : Decidable (less x y) := by unfold less; infer_instance

/-- Inclusive bounds require comparison equality or a strict ordering.
Incomparable points are excluded even by inclusive bounds. -/
def facet (g : WfIri) (b x : Value) : Prop :=
  (g.val = xsd "minInclusive" ∧ (less b x ∨ equal b x)) ∨
  (g.val = xsd "maxInclusive" ∧ (less x b ∨ equal x b)) ∨
  (g.val = xsd "minExclusive" ∧ less b x) ∨
  (g.val = xsd "maxExclusive" ∧ less x b)

instance (g : WfIri) (b x : Value) : Decidable (facet g b x) := by
  unfold facet
  infer_instance

/-! ## Calendar arithmetic -/

theorem daysBeforeYear_succ (y : Int) : daysBeforeYear (y+1) = daysBeforeYear y + daysInFirstMonths y 12 := by
  have full : daysInFirstMonths y 12 = if leap y then 366 else 365 := by
    by_cases h : leap y <;> simp [daysInFirstMonths, daysInMonth, h]
  rw [full]
  by_cases h : leap y <;> simp only [daysBeforeYear, h, if_true, if_false] <;> unfold leap at h <;> omega

/-- The normalisation of a 24:00:00 lexical form always advances the
local date by exactly one day, including across a year boundary. -/
theorem dayNumber_midnight {y : Int} {m d : Nat} (h : calendar y m d) (z : Option Int) :
    let x := midnight y m d z
    dayNumber x.year x.month x.day = dayNumber y m d + 1 := by
  obtain ⟨m1, m12, _, last⟩ := h
  unfold midnight
  split
  · dsimp only [dayNumber]
    omega
  split
  · have inc : daysInFirstMonths y m = daysInFirstMonths y (m-1) + daysInMonth y m := by
      cases m
      · omega
      · rfl
    dsimp only [dayNumber]
    rw [show min 12 (m+1-1) = m by omega, show min 12 (m-1) = m-1 by omega]
    omega
  · have eq : m = 12 := by omega
    subst m
    dsimp only [dayNumber]
    rw [daysBeforeYear_succ, show daysInFirstMonths y 12 = daysInFirstMonths y 11 + daysInMonth y 12 from rfl]
    change _ + (0 : Nat) + 1 - 1 = _ + (daysInFirstMonths y 11 : Int) + d - 1 + 1
    omega

/-- A decimal second component gives a decimal timeline position even
for a year outside the range of machine calendar types. -/
theorem timeline_decimal {x : Value} (hx : valid x) :
    Numeric.FiniteDecimal (timeOnTimeline x) := by
  have add (a : Int) : Numeric.FiniteDecimal ((a : Rat) + x.second) := by
    obtain ⟨z, k, form⟩ := hx.2.2.2.2.2.1
    have ne : ((10^k : Nat) : Rat) ≠ 0 :=
      (Rat.lt_iff_le_and_ne.mp (Rat.natCast_pos.mpr (Nat.pow_pos (by decide : 0 < 10)))).2.symm
    refine ⟨a * ↑(10^k : Nat) + z, k, ?_⟩
    rw [form, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast]
    simp only [Rat.div_def, Rat.add_mul]
    simp only [← Rat.div_def, Rat.mul_div_cancel ne]
  exact add _

private theorem impute {x : Value} (h : x.zone = none) (z : Int) :
    timeOnTimeline {x with zone := some z} = timeOnTimeline x + ((-60*z : Int) : Rat) := by
  simp only [timeOnTimeline, h, Option.getD_none, Option.getD_some]
  rw [show 86400 * dayNumber x.year x.month x.day + 3600 * (x.hour : Int) +
    60 * (x.minute - z : Int) = 86400 * dayNumber x.year x.month x.day +
    3600 * (x.hour : Int) + 60 * (x.minute - 0 : Int) + (-60*z) by omega]
  rw [Rat.intCast_add, Rat.add_assoc, Rat.add_comm _ x.second, Rat.add_assoc]

/-- Structural Specification §4.7. The earliest instant imputed to an
unzoned value uses the largest positive timezone offset. -/
theorem less_before_unzoned {x y : Value} {z : Int} (hx : x.zone = some z) (hy : y.zone = none) :
    less x y ↔ timeOnTimeline x < timeOnTimeline {y with zone := some 840} := by
  rw [impute hy, show ((-60*840 : Int) : Rat) = -50400 by decide +kernel,
    ← Rat.sub_eq_add_neg, Rat.lt_sub_right_iff_add_lt]
  simp [less, hx, hy]

/-- The latest instant imputed to an unzoned value uses −14:00. -/
theorem less_after_unzoned {x y : Value} {z : Int} (hx : x.zone = none) (hy : y.zone = some z) :
    less x y ↔ timeOnTimeline {x with zone := some (-840)} < timeOnTimeline y := by
  rw [impute hx, show ((-60 * -840 : Int) : Rat) = 50400 by decide +kernel]
  simp [less, hx, hy]

/-! ## Equal instants and the partial order -/

variable {x y z : Value}

theorem equal_refl (x : Value) : equal x x := ⟨rfl, rfl⟩

theorem equal_symm (h : equal x y) : equal y x := ⟨h.1.symm, h.2.symm⟩

theorem equal_trans (h : equal x y) (k : equal y z) : equal x z :=
  ⟨h.1.trans k.1, h.2.trans k.2⟩

theorem less_irrefl (x : Value) : ¬ less x x := by simp [less, Rat.lt_irrefl]

private theorem lt_chain {a b c : Rat} (h : a < b) (k : b < c) : a < c :=
  Rat.lt_iff_le_and_not_ge.mpr ⟨Rat.le_trans (Rat.le_of_lt h) (Rat.le_of_lt k),
    fun ge => (Rat.lt_iff_le_and_not_ge.mp h).2 (Rat.le_trans (Rat.le_of_lt k) ge)⟩

theorem less_timeline (h : less x y) : timeOnTimeline x < timeOnTimeline y := by
  unfold less at h
  split at h
  · exact h
  · refine lt_chain ?_ h
    simpa only [Rat.add_zero] using (Rat.add_lt_add_left (c := timeOnTimeline x)).mpr
      (by decide +kernel : (0 : Rat) < 50400)

theorem less_trans (h : less x y) (k : less y z) : less x z := by
  have xy := less_timeline h
  have yz := less_timeline k
  unfold less
  split
  · exact lt_chain xy yz
  · next mixed =>
    by_cases same : x.zone.isSome = y.zone.isSome
    · have diff := fun eq => mixed (same.trans eq)
      rw [less, if_neg diff] at k
      exact lt_chain (Rat.add_lt_add_right.mpr xy) k
    · rw [less, if_neg same] at h
      exact lt_chain h yz

theorem less_asymm (h : less x y) : ¬ less y x := fun k => less_irrefl x (less_trans h k)

theorem not_less_of_equal (h : equal x y) : ¬ less x y := by
  intro k
  have lt := less_timeline k
  rw [h.2] at lt
  exact Rat.lt_irrefl lt

/-- Subsets with a fixed choice of offset presence (including
dateTimeStamp) are totally ordered up to comparison equality. -/
theorem comparable_same (h : x.zone.isSome = y.zone.isSome) :
    less x y ∨ equal x y ∨ less y x := by
  rw [less, less, if_pos h, if_pos h.symm]
  rcases Rat.le_total (a := timeOnTimeline x) (b := timeOnTimeline y) with le | ge
  · rcases Rat.le_iff_lt_or_eq.mp le with lt | eq
    · exact .inl lt
    · exact .inr (.inl ⟨h, eq⟩)
  · rcases Rat.le_iff_lt_or_eq.mp ge with gt | eq
    · exact .inr (.inr gt)
    · exact .inr (.inl ⟨h, eq.symm⟩)

theorem stamps_comparable (hx : x.zone.isSome) (hy : y.zone.isSome) :
    less x y ∨ equal x y ∨ less y x :=
  comparable_same (hx.trans hy.symm)

/-- Both endpoints of the 28-hour window are included. At either
endpoint one imputation gives equality, so strict order fails. -/
theorem incomparable_iff (x y : Value) :
    ¬ (less x y ∨ equal x y ∨ less y x) ↔
      x.zone.isSome ≠ y.zone.isSome ∧ timeOnTimeline y ≤ timeOnTimeline x + 50400 ∧
      timeOnTimeline x ≤ timeOnTimeline y + 50400 := by
  by_cases h : x.zone.isSome = y.zone.isSome
  · simp [comparable_same h, h]
  · simp [equal, less, h, Ne.symm h, Rat.not_lt]

theorem facet_congr (g : WfIri) {b b' x x' : Value} (hb : equal b b') (hx : equal x x') :
    facet g b x ↔ facet g b' x' := by
  simp only [facet, less, equal, hb.1, hb.2, hx.1, hx.2]

theorem no_facet_of_incomparable (g : WfIri) (h : ¬ (less x y ∨ equal x y ∨ less y x)) :
    ¬ facet g x y := by
  rintro (⟨_, lt | eq⟩ | ⟨_, gt | eq⟩ | ⟨_, lt⟩ | ⟨_, gt⟩)
  · exact h (.inl lt)
  · exact h (.inr (.inl eq))
  · exact h (.inr (.inr gt))
  · exact h (.inr (.inl (equal_symm eq)))
  · exact h (.inl lt)
  · exact h (.inr (.inr gt))

theorem facet_normative {g dt : WfIri} (ht : Instant dt.val) (h : facet g x y) :
    Struct.DL.NormativeFacet dt g := by
  refine .inl ⟨.inr (.inr ht), ?_⟩
  rcases h with h | h | h | h
  · exact .inl h.1
  · exact .inr (.inl h.1)
  · exact .inr (.inr (.inl h.1))
  · exact .inr (.inr (.inr h.1))

#print axioms dayNumber_midnight
#print axioms timeline_decimal
#print axioms less_before_unzoned
#print axioms less_after_unzoned
#print axioms less_trans
#print axioms incomparable_iff
#print axioms stamps_comparable
#print axioms facet_congr

end L4Factoidal.OWL.DS.Time

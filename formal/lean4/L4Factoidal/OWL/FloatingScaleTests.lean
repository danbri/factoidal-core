/-
Endpoint and identity controls for XML Schema 1.1 Part 2 §§3.3.4.1 and
3.3.5.1. The arguments hold for both float and double.
-/
import L4Factoidal.OWL.FloatingScale

namespace L4Factoidal.OWL.DS.Floating.ScaleTests

private abbrev allowed (f : Format) :=
  ExponentValue f.precision (-(f.scale : Int)) ((f.steps : Int) - f.scale)

private theorem one_tick (f : Format) :
    magnitude 1 f = (2 : Rat) ^ (-(f.scale : Int)) := by
  simpa using magnitude_shift 1 0 f

/-- The lower exponent bound is attained by the least positive
subnormal. No allowed positive rational lies below it. -/
theorem least_positive (f : Format) :
    allowed f ((2 : Rat) ^ (-(f.scale : Int))) ∧
      ∀ q, allowed f q → 0 < q → (2 : Rat) ^ (-(f.scale : Int)) ≤ q := by
  rw [← one_tick f]
  refine ⟨(space_iff_exponent (by decide : (1 : Int) ≠ 0)).mp (space_one f), ?_⟩
  intro q h
  obtain ⟨t, _, _, rfl⟩ := (exponent_iff _ _).mp h
  intro pos
  rw [← magnitude_zero f, magnitude_lt] at pos
  rw [← Rat.not_lt, magnitude_lt]
  omega

private theorem max_tick (f : Format) :
    magnitude f.maxTicks f =
      ((2 ^ f.precision - 1 : Nat) : Rat) * (2 : Rat) ^ ((f.steps : Int) - f.scale) := by
  rw [Format.maxTicks, Int.natCast_mul, magnitude_shift, Rat.intCast_natCast]

/-- The largest significand and the upper exponent are attained
together. No greater rational has a representation. -/
theorem greatest (f : Format) :
    let top := ((2 ^ f.precision - 1 : Nat) : Rat) * (2 : Rat) ^ ((f.steps : Int) - f.scale)
    allowed f top ∧ ∀ q, allowed f q → q ≤ top := by
  dsimp only
  rw [← max_tick f]
  have nz : (f.maxTicks : Int) ≠ 0 := by
    apply Int.ofNat_ne_zero.mpr
    exact Nat.ne_of_gt (Nat.mul_pos (by cases f <;> decide) (Nat.pow_pos (by decide)))
  refine ⟨(space_iff_exponent nz).mp (space_max f), ?_⟩
  intro q h
  obtain ⟨t, _, ht, rfl⟩ := (exponent_iff _ _).mp h
  have := finite_bound ht
  rw [← Rat.not_lt, magnitude_lt]
  omega

/-- The nonzero formula excludes both zero values. -/
theorem zeros (f : Format) :
    ¬ allowed f 0 ∧ space f (.finite 0) ∧ space f .negativeZero ∧
      equal (.finite 0) .negativeZero ∧ Value.finite 0 ≠ .negativeZero :=
  ⟨fun h => h.1 rfl, space_zero f, trivial, rfl, by decide⟩

/-- A missing tick beyond the first increase in spacing is still an
exact finite decimal. -/
theorem precision_gap (f : Format) :
    let q := magnitude (↑(2 ^ f.precision : Nat) + 1) f
    Numeric.FiniteDecimal q ∧ ¬ allowed f q := by
  refine ⟨magnitude_decimal .., ?_⟩
  intro h
  have nz : ((2 ^ f.precision : Nat) : Int) + 1 ≠ 0 := by cases f <;> decide
  exact gap_after_precision f ((space_iff_exponent nz).mpr h)

/-- Two distinct allowed significand/exponent presentations name the
same negative value. They cannot supply distinct cardinality witnesses. -/
theorem duplicate_presentations (f : Format) :
    allowed f (magnitude (-2) f) ∧
    magnitude (-2) f = (-2 : Rat) * (2 : Rat) ^ (-(f.scale : Int)) ∧
    magnitude (-2) f = (-1 : Rat) * (2 : Rat) ^ (1 - (f.scale : Int)) := by
  refine ⟨(space_iff_exponent (by decide : (-2 : Int) ≠ 0)).mp ?_, ?_, ?_⟩
  · exact ⟨0, Nat.zero_le _, -2, by cases f <;> decide, rfl⟩
  · simpa using magnitude_shift (-2) 0 f
  · simpa using magnitude_shift (-1) 1 f

#print axioms least_positive
#print axioms greatest
#print axioms zeros
#print axioms precision_gap
#print axioms duplicate_presentations

end L4Factoidal.OWL.DS.Floating.ScaleTests

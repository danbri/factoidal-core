/-
OWL 2 Structural Specification §4.2, XML Schema 1.1 Part 2 §§3.3.4.1, 3.3.5.1.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Floating-Point_Numbers
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#float
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#double

Exact rational coordinates of the integer ticks in FloatingValues. The
formats retain their own value identities. These coordinates compare
numbers without merging either datatype into the OWL real family.
-/
import L4Factoidal.OWL.FloatingValues
import L4Factoidal.OWL.NumericSpaces

namespace L4Factoidal.OWL.DS.Floating

/-- The signed value of a count of least subnormal units. The origin
represents positive zero. Negative zero has its own constructor. -/
def magnitude (t : Int) (f : Format) : Rat := (t : Rat) / ((2 ^ f.scale : Nat) : Rat)

private theorem denom_pos (f : Format) : 0 < (2 ^ f.scale : Nat) :=
  Nat.pow_pos (by decide)

theorem magnitude_eq {t : Int} {f : Format} :
    (magnitude t f).num.natAbs * 2 ^ f.scale = t.natAbs * (magnitude t f).den := by
  let q := magnitude t f
  have eq : Rat.divInt q.num (q.den : Int) = Rat.divInt t ((2 ^ f.scale : Nat) : Int) := by
    rw [Rat.num_divInt_den, Rat.divInt_eq_div, Rat.intCast_natCast]
    rfl
  have cross := (Rat.divInt_eq_divInt_iff (Int.ofNat_ne_zero.mpr q.den_nz)
    (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (denom_pos f)))).mp eq
  simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs cross

/-- Tick order agrees with numerical order within each format. -/
theorem magnitude_lt {s t : Int} {f : Format} : magnitude s f < magnitude t f ↔ s < t := by
  have nz := mt Rat.natCast_eq_zero_iff.mp (Nat.ne_of_gt (denom_pos f))
  rw [magnitude, magnitude, Rat.div_lt_iff (Rat.natCast_pos.mpr (denom_pos f)),
    Rat.div_mul_cancel nz, Rat.intCast_lt_intCast]

theorem magnitude_neg {t : Int} {f : Format} : magnitude t f < 0 ↔ t < 0 := by
  rw [magnitude, Rat.div_lt_iff (Rat.natCast_pos.mpr (denom_pos f)), Rat.zero_mul,
    Rat.intCast_neg_iff]

theorem magnitude_inj {s t : Int} {f : Format} : magnitude s f = magnitude t f ↔ s = t := by
  refine ⟨fun h => ?_, fun e => e ▸ rfl⟩
  have nz := mt Rat.natCast_eq_zero_iff.mp (Nat.ne_of_gt (denom_pos f))
  have eq := congrArg (fun q : Rat => q * ((2 ^ f.scale : Nat) : Rat)) h
  simpa only [magnitude, Rat.div_mul_cancel nz, Rat.intCast_inj] using eq

@[simp] theorem magnitude_zero (f : Format) : magnitude 0 f = 0 := by
  rw [magnitude, Rat.intCast_zero, Rat.div_def, Rat.zero_mul]

@[simp] theorem magnitude_eq_zero {t : Int} {f : Format} : magnitude t f = 0 ↔ t = 0 := by
  rw [← magnitude_zero f, magnitude_inj]

/-- Multiplying numerator and denominator by 5^scale makes the
denominator a power of ten. No precision bound is imposed on decimal. -/
theorem magnitude_decimal (t : Int) (f : Format) : Numeric.FiniteDecimal (magnitude t f) := by
  refine ⟨t * ((5 ^ f.scale : Nat) : Int), f.scale, ?_⟩
  have ten : (10 : Nat) ^ f.scale = 2 ^ f.scale * 5 ^ f.scale := by
    rw [← Nat.mul_pow]
  rw [magnitude, ← Rat.mkRat_eq_div, ← Rat.mkRat_eq_div, ten,
    Rat.mkRat_mul_right (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 5)))]

/-- Subtracting the scale from the nonnegative shift gives the signed
binary exponent of XML Schema. -/
theorem magnitude_shift (m : Int) (k : Nat) (f : Format) :
    magnitude (m * (2 ^ k : Nat)) f = (m : Rat) * (2 : Rat) ^ ((k : Int) - f.scale) := by
  rw [magnitude, Rat.intCast_mul, Rat.intCast_natCast, Rat.natCast_pow,
    Rat.natCast_pow, Rat.div_def, Rat.mul_assoc, Int.sub_eq_add_neg,
    Rat.zpow_add (by decide : (2 : Rat) ≠ 0), Rat.zpow_neg, Rat.zpow_natCast,
    Rat.zpow_natCast]
  rfl

/-- The nonzero clause of the XML Schema value space. The exponent
bounds are inclusive. Several pairs can denote the same rational. -/
def ExponentValue (precision : Nat) (lo hi : Int) (q : Rat) : Prop :=
  q ≠ 0 ∧ ∃ m : Int, m.natAbs < 2 ^ precision ∧
    ∃ e : Int, lo ≤ e ∧ e ≤ hi ∧ q = (m : Rat) * (2 : Rat) ^ e

/-- Exact correspondence in both directions, including the existence
of a tick count for every allowed mantissa/exponent product. -/
theorem exponent_iff (q : Rat) (f : Format) :
    ExponentValue f.precision (-(f.scale : Int)) ((f.steps : Int) - f.scale) q ↔
      ∃ t : Int, t ≠ 0 ∧ space f (.finite t) ∧ magnitude t f = q := by
  constructor
  · rintro ⟨nz, m, hm, e, lo, hi, eq⟩
    let k := (e + (f.scale : Int)).toNat
    have shift : (k : Int) - f.scale = e := by unfold k; omega
    have val : magnitude (m * (2 ^ k : Nat)) f = q := by
      rw [magnitude_shift, shift, ← eq]
    refine ⟨_, ?_, ⟨k, by omega, m, hm, rfl⟩, val⟩
    intro h
    exact nz (val.symm.trans (magnitude_eq_zero.mpr h))
  · rintro ⟨t, nz, ⟨k, hk, m, hm, rfl⟩, rfl⟩
    exact ⟨fun h => nz (magnitude_eq_zero.mp h), m, hm,
      (k : Int) - f.scale, by omega, by omega, magnitude_shift ..⟩

theorem space_iff_exponent {t : Int} {f : Format} (ht : t ≠ 0) :
    space f (.finite t) ↔
      ExponentValue f.precision (-(f.scale : Int)) ((f.steps : Int) - f.scale) (magnitude t f) := by
  rw [exponent_iff]
  refine ⟨fun h => ⟨t, ht, h, rfl⟩, ?_⟩
  rintro ⟨s, _, hs, eq⟩
  exact magnitude_inj.mp eq ▸ hs

theorem float_exponents (q : Rat) :
    ExponentValue 24 (-149) 104 q ↔
      ∃ t : Int, t ≠ 0 ∧ space .single (.finite t) ∧ magnitude t .single = q :=
  exponent_iff q .single

theorem double_exponents (q : Rat) :
    ExponentValue 53 (-1074) 971 q ↔
      ∃ t : Int, t ≠ 0 ∧ space .double (.finite t) ∧ magnitude t .double = q :=
  exponent_iff q .double

#print axioms magnitude_eq
#print axioms magnitude_lt
#print axioms magnitude_neg
#print axioms magnitude_inj
#print axioms magnitude_decimal
#print axioms space_iff_exponent
#print axioms float_exponents
#print axioms double_exponents

end L4Factoidal.OWL.DS.Floating

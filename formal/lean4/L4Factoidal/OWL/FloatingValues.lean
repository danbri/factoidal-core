/-
OWL 2 Structural Specification §4.2, second edition.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Floating-Point_Numbers
XML Schema 1.1 Part 2 §§3.3.4.1 and 3.3.5.1.
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/

Each format has its own copy of these values, disjoint from the real
family. A value is interpreted relative to a fixed format. Comparisons
and facets below apply within one such copy. Lexical mapping is separate.
-/
import L4Factoidal.OWL.DatatypeVocabulary

namespace L4Factoidal.OWL.DS.Floating
open L4Factoidal.RDF Struct.DL.DatatypeVocabulary

inductive Format where
  | single | double
  deriving DecidableEq, Repr

def Format.iri : Format → WfIri
  | .single => ⟨xsd "float", rfl⟩
  | .double => ⟨xsd "double", rfl⟩

def format (dt : WfIri) : Option Format :=
  if dt = Format.single.iri then some .single
  else if dt = Format.double.iri then some .double
  else none

@[simp] theorem format_iri (f : Format) : format f.iri = some f := by
  cases f <;> decide

theorem format_eq_some {dt : WfIri} {f : Format} : format dt = some f ↔ dt = f.iri := by
  refine ⟨?_, fun h => h ▸ format_iri f⟩
  unfold format
  split
  · intro h
    cases h
    assumption
  split
  · intro h
    cases h
    assumption
  · intro h
    contradiction

def Format.precision : Format → Nat
  | .single => 24
  | .double => 53

/-- The smallest positive number is 2^(-scale). -/
def Format.scale : Format → Nat
  | .single => 149
  | .double => 1074

/-- The possible exponents are k − scale for 0 ≤ k ≤ steps.
The upper endpoints are 104 and 971, respectively. -/
def Format.steps : Format → Nat
  | .single => 253
  | .double => 2045

/-- A tick represents the least positive subnormal of the format.
Identical products from distinct mantissa/exponent pairs give the same
integer count. The value `.finite 0` denotes positive zero. -/
inductive Value where
  | finite (ticks : Int)
  | negativeZero | posInf | negInf | nan
  deriving DecidableEq, Repr

def space (f : Format) : Value → Prop
  | .finite t => ∃ k : Nat, k ≤ f.steps ∧ ∃ m : Int,
      m.natAbs < 2^f.precision ∧ t = m * (2^k : Nat)
  | .negativeZero | .posInf | .negInf | .nan => True

theorem space_zero (f : Format) : space f (.finite 0) :=
  ⟨0, Nat.zero_le _, 0, by cases f <;> decide, rfl⟩

theorem space_one (f : Format) : space f (.finite 1) :=
  ⟨0, Nat.zero_le _, 1, by cases f <;> decide, rfl⟩

/-- XSD equality is used for facet tests. OWL counting and functionality
use the identity relation on values, including the two distinct zeros. -/
def equal : Value → Value → Prop
  | .nan, _ | _, .nan => False
  | .negativeZero, .finite y => 0 = y
  | .finite x, .negativeZero => x = 0
  | x, y => x = y

def less : Value → Value → Prop
  | .nan, _ | _, .nan => False
  | .negInf, .negInf | .posInf, .posInf => False
  | .negInf, _ | _, .posInf => True
  | .finite x, .finite y => x < y
  | .negativeZero, .finite y => 0 < y
  | .finite x, .negativeZero => x < 0
  | _, _ => False

instance (x y : Value) : Decidable (equal x y) := by
  cases x <;> cases y <;> unfold equal <;> infer_instance

instance (x y : Value) : Decidable (less x y) := by
  cases x <;> cases y <;> unfold less <;> infer_instance

/-- Both arguments must already belong to the relevant value space.
A NaN threshold excludes every value, even for an inclusive bound. -/
def facet (g : WfIri) (b x : Value) : Prop :=
  (g.val = xsd "minInclusive" ∧ (less b x ∨ equal b x)) ∨
  (g.val = xsd "maxInclusive" ∧ (less x b ∨ equal x b)) ∨
  (g.val = xsd "minExclusive" ∧ less b x) ∨
  (g.val = xsd "maxExclusive" ∧ less x b)

instance (g : WfIri) (b x : Value) : Decidable (facet g b x) := by
  unfold facet
  infer_instance

theorem no_between_zero_one (x : Value) : ¬ (less (.finite 0) x ∧ less x (.finite 1)) := by
  cases x <;> simp [less] <;> omega

/-! ## Bounds on representable finite values -/

def Format.maxTicks (f : Format) : Nat := (2^f.precision - 1) * 2^f.steps

theorem finite_bound {f : Format} {t : Int} (h : space f (.finite t)) :
    t.natAbs ≤ f.maxTicks := by
  obtain ⟨k, hk, m, hm, rfl⟩ := h
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) hk)

theorem space_max (f : Format) : space f (.finite ↑f.maxTicks) := by
  refine ⟨f.steps, Nat.le_refl _, ↑(2^f.precision - 1 : Nat), ?_, ?_⟩
  · rw [Int.natAbs_natCast]
    exact Nat.sub_one_lt (Nat.ne_of_gt (Nat.pow_pos (by decide)))
  · simp [Format.maxTicks]

theorem space_opposite_ticks {f : Format} {t : Int} (h : space f (.finite t)) :
    space f (.finite (-t)) := by
  obtain ⟨k, hk, m, hm, rfl⟩ := h
  exact ⟨k, hk, -m, by simpa using hm, by rw [Int.neg_mul]⟩

/-- At 2^precision ticks the spacing increases to two ticks.
A bound on absolute magnitude alone would admit this spurious value. -/
theorem gap_after_precision (f : Format) :
    ¬ space f (.finite (↑(2^f.precision : Nat) + 1)) := by
  rintro ⟨k, _, m, hm, eq⟩
  cases k with
  | zero =>
    simp only [Nat.pow_zero, Int.natCast_one, Int.mul_one] at eq
    omega
  | succ k =>
    rw [Nat.pow_succ, Int.natCast_mul, ← Int.mul_assoc] at eq
    have even : 2^f.precision = 2^(f.precision - 1) * 2 := by cases f <;> decide
    omega

/-! ## Comparison and facets -/

theorem equal_iff (x y : Value) :
    equal x y ↔ x ≠ .nan ∧
      (x = y ∨ (x = .finite 0 ∧ y = .negativeZero) ∨
       (x = .negativeZero ∧ y = .finite 0)) := by
  cases x <;> cases y <;> simp [equal, eq_comm]

theorem equal_symm {x y : Value} (h : equal x y) : equal y x := by
  cases x <;> cases y <;> simp [equal, eq_comm] at h ⊢ <;> assumption

theorem equal_congr {x y : Value} (h : equal x y) (z : Value) :
    (equal x z ↔ equal y z) ∧ (equal z x ↔ equal z y) ∧
    (less x z ↔ less y z) ∧ (less z x ↔ less z y) := by
  rcases ((equal_iff _ _).mp h).2 with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp
  all_goals cases z <;> simp [equal, less]

theorem equal_trans {x y z : Value} (h : equal x y) (k : equal y z) : equal x z :=
  (equal_congr h z).1.mpr k

theorem less_irrefl (x : Value) : ¬ less x x := by cases x <;> simp [less]

theorem less_trans {x y z : Value} (h : less x y) (k : less y z) : less x z := by
  cases y <;> cases x <;> cases z <;> simp [less] at h k ⊢ <;> omega

theorem less_asymm {x y : Value} (h : less x y) : ¬ less y x :=
  fun k => less_irrefl x (less_trans h k)

theorem not_less_of_equal {x y : Value} (h : equal x y) : ¬ less x y :=
  fun k => less_irrefl y ((equal_congr h y).2.2.1.mp k)

theorem comparable_iff (x y : Value) :
    less x y ∨ equal x y ∨ less y x ↔ x ≠ .nan ∧ y ≠ .nan := by
  cases x <;> cases y <;> simp [less, equal] <;> omega

/-- The interval from zero inclusive to the least positive subnormal
exclusive has precisely the two distinct zero values. -/
theorem zero_interval (x : Value) :
    (less (.finite 0) x ∨ equal (.finite 0) x) ∧ less x (.finite 1) ↔
      x = .finite 0 ∨ x = .negativeZero := by
  cases x <;> simp [less, equal] <;> omega

theorem facet_congr (g : WfIri) {b b' x x' : Value} (hb : equal b b') (hx : equal x x') :
    facet g b x ↔ facet g b' x' := by
  obtain ⟨e, e', l, l'⟩ := equal_congr hb x
  obtain ⟨f, f', k, k'⟩ := equal_congr hx b'
  simp only [facet, e, e', l, l', f, f', k, k']

theorem nan_bound (g : WfIri) (x : Value) : ¬ facet g .nan x := by
  cases x <;> simp [facet, less, equal]

theorem nan_value (g : WfIri) (b : Value) : ¬ facet g b .nan := by
  cases b <;> simp [facet, less, equal]

theorem facet_normative {g : WfIri} {b x : Value} (f : Format) (h : facet g b x) :
    Struct.DL.NormativeFacet f.iri g := by
  have name : Struct.DL.DatatypeVocabulary.Floating f.iri.val := by cases f <;> decide
  refine .inl ⟨.inr (.inl name), ?_⟩
  rcases h with h | h | h | h
  · exact .inl h.1
  · exact .inr (.inl h.1)
  · exact .inr (.inr (.inl h.1))
  · exact .inr (.inr (.inr h.1))

#print axioms no_between_zero_one
#print axioms finite_bound
#print axioms gap_after_precision
#print axioms less_trans
#print axioms facet_congr

end L4Factoidal.OWL.DS.Floating

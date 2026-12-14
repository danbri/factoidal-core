/-
OWL 2 Structural Specification §4.1, second edition, Table 4.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/
XSD 1.1 Part 2 §§3.3.3, 3.4.13–25 and 4.3.7–10.
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/

All sixteen real-family datatypes share one value domain. A decimal
is any integer divided by a nonnegative power of ten, with no fixed
precision. The floating-point datatypes have separate value spaces.
-/
import L4Factoidal.OWL.RealValues
import L4Factoidal.OWL.IntegerTypes

namespace L4Factoidal.OWL.DS.Numeric
open L4Factoidal.RDF Struct.DL.DatatypeVocabulary RealValue

def realIRI : WfIri := ⟨owl "real", rfl⟩
def rationalIRI : WfIri := ⟨owl "rational", rfl⟩

def FiniteDecimal (q : Rat) : Prop :=
  ∃ z : Int, ∃ k : Nat, q = (z : Rat) / ((10^k : Nat) : Rat)

theorem integer_is_finite_decimal (z : Int) : FiniteDecimal (z : Rat) := by
  refine ⟨z, 0, ?_⟩
  change (z : Rat) = _ / 1
  rw [Rat.div_def, show (1 : Rat)⁻¹ = 1 by decide +kernel, Rat.mul_one]

def space (dt : WfIri) (v : RealValue) : Prop :=
  dt = realIRI ∨
  (dt = rationalIRI ∧ ∃ q, v = ofRat q) ∨
  (dt = xsdDecimal ∧ ∃ q, FiniteDecimal q ∧ v = ofRat q) ∨
  ∃ z, inBounds dt z ∧ v = ofRat ↑z

theorem space_name {dt : WfIri} {v : RealValue} (h : space dt v) :
    RealFamily dt.val := by
  rw [realFamily_iff]
  rcases h with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨z, hz, _⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr (inBounds_type hz)))

theorem space_real (v : RealValue) : space realIRI v := .inl rfl

theorem space_rational (v : RealValue) :
    space rationalIRI v ↔ ∃ q, v = ofRat q := by
  refine ⟨?_, fun h => .inr (.inl ⟨rfl, h⟩)⟩
  rintro (h | ⟨_, h⟩ | ⟨_, q, _, e⟩ | ⟨z, _, e⟩)
  · exact False.elim ((by decide : rationalIRI ≠ realIRI) h)
  · exact h
  · exact ⟨q, e⟩
  · exact ⟨z, e⟩

theorem space_decimal (v : RealValue) :
    space xsdDecimal v ↔ ∃ q, FiniteDecimal q ∧ v = ofRat q := by
  refine ⟨?_, fun h => .inr (.inr (.inl ⟨rfl, h⟩))⟩
  rintro (h | ⟨h, _⟩ | ⟨_, h⟩ | ⟨z, _, e⟩)
  · exact False.elim ((by decide : xsdDecimal ≠ realIRI) h)
  · exact False.elim ((by decide : xsdDecimal ≠ rationalIRI) h)
  · exact h
  · exact ⟨z, integer_is_finite_decimal z, e⟩

theorem space_integer {dt : WfIri} (t : integerType dt) (v : RealValue) :
    space dt v ↔ ∃ z, inBounds dt z ∧ v = ofRat ↑z := by
  refine ⟨?_, fun h => .inr (.inr (.inr h))⟩
  rintro (rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ | h)
  · exact False.elim ((by decide : ¬ integerType realIRI) t)
  · exact False.elim ((by decide : ¬ integerType rationalIRI) t)
  · exact False.elim ((by decide : ¬ integerType xsdDecimal) t)
  · exact h

theorem integer_space_iff {dt : WfIri} (t : integerType dt) (z : Int) :
    space dt (ofRat ↑z) ↔ inBounds dt z := by
  rw [space_integer t]
  simp [Rat.intCast_inj]

theorem integer_subset_decimal {dt : WfIri} (t : integerType dt) {v : RealValue}
    (h : space dt v) : space xsdDecimal v := by
  obtain ⟨z, _, rfl⟩ := (space_integer t _).mp h
  exact (space_decimal _).mpr ⟨z, integer_is_finite_decimal z, rfl⟩

theorem decimal_subset_rational {v : RealValue}
    (h : space xsdDecimal v) : space rationalIRI v := by
  obtain ⟨q, _, e⟩ := (space_decimal _).mp h
  exact (space_rational _).mpr ⟨q, e⟩

/-- The four normative bounds. For XSD types the constraining value
must belong to the base value space. Table 4 for owl:rational permits
*any* real threshold, including irrational ones. -/
def facetSpace (dt f : WfIri) (b : RealValue) : Prop :=
  RealFamily dt.val ∧ Bound f.val ∧ (dt = rationalIRI ∨ space dt b)

def facet (f : WfIri) (b x : RealValue) : Prop :=
  (f.val = xsd "minInclusive" ∧ b ≤ x) ∨
  (f.val = xsd "maxInclusive" ∧ x ≤ b) ∨
  (f.val = xsd "minExclusive" ∧ b < x) ∨
  (f.val = xsd "maxExclusive" ∧ x < b)

theorem facet_normative {dt f : WfIri} {b : RealValue} (h : facetSpace dt f b) :
    Struct.DL.NormativeFacet dt f := .inl ⟨.inl h.1, h.2.1⟩

theorem rational_bound {f : WfIri} (h : Bound f.val) (b : RealValue) :
    facetSpace rationalIRI f b := ⟨.inr (.inl rfl), h, .inl rfl⟩

#print axioms integer_space_iff
#print axioms integer_subset_decimal
#print axioms decimal_subset_rational
#print axioms facet_normative
#print axioms rational_bound

end L4Factoidal.OWL.DS.Numeric

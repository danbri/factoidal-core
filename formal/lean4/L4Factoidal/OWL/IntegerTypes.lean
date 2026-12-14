/-
OWL 2 Structural Specification §4.1, second edition, 11 December 2012.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Real_Numbers.2C_Decimal_Numbers.2C_and_Integers
XSD 1.1 Part 2, §§3.4.13–3.4.25, 5 April 2012.
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#integer

The integer value spaces are subsets of the mathematical integers.
Membership is independent of a particular spelling or machine width.
The names owl:real, owl:rational and xsd:decimal have their own clauses
in the datatype map because they admit nonintegral values as well.
-/
import L4Factoidal.OWL.DatatypeVocabulary

namespace L4Factoidal.OWL.DS.Numeric
open L4Factoidal.RDF Struct.DL.DatatypeVocabulary

/-- Exactly the integer datatype names in the OWL 2 datatype map. -/
def integerType (dt : WfIri) : Prop :=
  dt.val = xsd "integer" ∨ dt.val = xsd "nonNegativeInteger" ∨
  dt.val = xsd "nonPositiveInteger" ∨ dt.val = xsd "positiveInteger" ∨
  dt.val = xsd "negativeInteger" ∨
  dt.val = xsd "long" ∨ dt.val = xsd "int" ∨ dt.val = xsd "short" ∨ dt.val = xsd "byte" ∨
  dt.val = xsd "unsignedLong" ∨ dt.val = xsd "unsignedInt" ∨
  dt.val = xsd "unsignedShort" ∨ dt.val = xsd "unsignedByte"

instance (dt : WfIri) : Decidable (integerType dt) := by
  unfold integerType
  infer_instance

theorem realFamily_iff (dt : WfIri) :
    RealFamily dt.val ↔ dt.val = owl "real" ∨ dt.val = owl "rational" ∨
      dt.val = xsd "decimal" ∨ integerType dt := Iff.rfl

/-- Inclusive endpoints from the XSD restrictions on integer.
The sign restrictions have no finite bound in the other direction. -/
def inBounds (dt : WfIri) (z : Int) : Prop :=
  dt.val = xsd "integer" ∨
  (dt.val = xsd "nonNegativeInteger" ∧ 0 ≤ z) ∨
  (dt.val = xsd "nonPositiveInteger" ∧ z ≤ 0) ∨
  (dt.val = xsd "positiveInteger" ∧ 0 < z) ∨
  (dt.val = xsd "negativeInteger" ∧ z < 0) ∨
  (dt.val = xsd "long" ∧ -9223372036854775808 ≤ z ∧ z ≤ 9223372036854775807) ∨
  (dt.val = xsd "int" ∧ -2147483648 ≤ z ∧ z ≤ 2147483647) ∨
  (dt.val = xsd "short" ∧ -32768 ≤ z ∧ z ≤ 32767) ∨
  (dt.val = xsd "byte" ∧ -128 ≤ z ∧ z ≤ 127) ∨
  (dt.val = xsd "unsignedLong" ∧ 0 ≤ z ∧ z ≤ 18446744073709551615) ∨
  (dt.val = xsd "unsignedInt" ∧ 0 ≤ z ∧ z ≤ 4294967295) ∨
  (dt.val = xsd "unsignedShort" ∧ 0 ≤ z ∧ z ≤ 65535) ∨
  (dt.val = xsd "unsignedByte" ∧ 0 ≤ z ∧ z ≤ 255)

instance (dt : WfIri) (z : Int) : Decidable (inBounds dt z) := by
  unfold inBounds
  infer_instance

theorem inBounds_type {dt : WfIri} {z : Int} (h : inBounds dt z) : integerType dt := by
  unfold integerType
  rcases h with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
    ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]

theorem integerType.standard {dt : WfIri} (h : integerType dt) : Struct.DL.StandardDatatype dt :=
  Or.inl ((realFamily_iff dt).mpr (.inr (.inr (.inr h))))

theorem integer_unbounded (z : Int) : inBounds xsdInteger z := Or.inl rfl

/-- Each of the thirteen integer types has a member. Only the strictly
positive and strictly negative types exclude zero. -/
theorem integerType_iff (dt : WfIri) : integerType dt ↔ ∃ z, inBounds dt z := by
  constructor
  · intro h
    unfold inBounds
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      first | exact ⟨0, by rw [h]; decide⟩
            | exact ⟨1, by rw [h]; decide⟩
            | exact ⟨-1, by rw [h]; decide⟩
  · rintro ⟨_, h⟩
    exact inBounds_type h

/-- The immediate XSD base-type relation within the integer family.
Its root xsd:integer is itself a restriction of xsd:decimal. -/
inductive IntegerBase : WfIri → WfIri → Prop where
  | nonPositive : IntegerBase ⟨xsd "nonPositiveInteger", rfl⟩ xsdInteger
  | negative : IntegerBase ⟨xsd "negativeInteger", rfl⟩ ⟨xsd "nonPositiveInteger", rfl⟩
  | long : IntegerBase ⟨xsd "long", rfl⟩ xsdInteger
  | int : IntegerBase ⟨xsd "int", rfl⟩ ⟨xsd "long", rfl⟩
  | short : IntegerBase ⟨xsd "short", rfl⟩ ⟨xsd "int", rfl⟩
  | byte : IntegerBase ⟨xsd "byte", rfl⟩ ⟨xsd "short", rfl⟩
  | nonNegative : IntegerBase ⟨xsd "nonNegativeInteger", rfl⟩ xsdInteger
  | unsignedLong : IntegerBase ⟨xsd "unsignedLong", rfl⟩ ⟨xsd "nonNegativeInteger", rfl⟩
  | unsignedInt : IntegerBase ⟨xsd "unsignedInt", rfl⟩ ⟨xsd "unsignedLong", rfl⟩
  | unsignedShort : IntegerBase ⟨xsd "unsignedShort", rfl⟩ ⟨xsd "unsignedInt", rfl⟩
  | unsignedByte : IntegerBase ⟨xsd "unsignedByte", rfl⟩ ⟨xsd "unsignedShort", rfl⟩
  | positive : IntegerBase ⟨xsd "positiveInteger", rfl⟩ ⟨xsd "nonNegativeInteger", rfl⟩

/-- The value-space inclusions follow from the bounds. -/
theorem IntegerBase.subset {child parent : WfIri} (h : IntegerBase child parent) (z : Int) :
    inBounds child z → inBounds parent z := by
  cases h <;> simp +decide [inBounds] <;> omega

/-- Every immediate base has a value missing from its derived type. -/
theorem IntegerBase.strict {child parent : WfIri} (h : IntegerBase child parent) :
    ∃ z, inBounds parent z ∧ ¬ inBounds child z := by
  cases h with
  | nonPositive => exact ⟨1, by decide⟩
  | negative | positive => exact ⟨0, by decide⟩
  | nonNegative => exact ⟨-1, by decide⟩
  | long => exact ⟨2^63, by decide⟩
  | int => exact ⟨2^31, by decide⟩
  | short => exact ⟨2^15, by decide⟩
  | byte => exact ⟨2^7, by decide⟩
  | unsignedLong => exact ⟨2^64, by decide⟩
  | unsignedInt => exact ⟨2^32, by decide⟩
  | unsignedShort => exact ⟨2^16, by decide⟩
  | unsignedByte => exact ⟨2^8, by decide⟩

#print axioms integerType_iff
#print axioms IntegerBase.subset
#print axioms IntegerBase.strict
#print axioms realFamily_iff
#print axioms inBounds_type
#print axioms integerType.standard

end L4Factoidal.OWL.DS.Numeric

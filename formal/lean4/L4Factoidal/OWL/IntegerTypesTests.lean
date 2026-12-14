/-
OWL 2 Structural Specification §4.1 and XSD 1.1 Part 2 §§3.4.13–3.4.25.
Check the decimal endpoint clauses against powers of two, and the
unbounded clauses on both sides of zero and outside 64-bit storage.
-/
import L4Factoidal.OWL.IntegerTypes

namespace L4Factoidal.OWL.DS.Numeric.Tests
open L4Factoidal.RDF Struct.DL.DatatypeVocabulary

private def t (s : String) (h : isIri (xsd s) = true := by decide) : WfIri := ⟨xsd s, h⟩

example : inBounds xsdInteger (2^256) ∧ inBounds xsdInteger (-(2^256)) := by decide

example (z : Int) : inBounds (t "nonNegativeInteger") z ↔ 0 ≤ z := by simp +decide [inBounds]
example (z : Int) : inBounds (t "nonPositiveInteger") z ↔ z ≤ 0 := by simp +decide [inBounds]
example (z : Int) : inBounds (t "positiveInteger") z ↔ 0 < z := by simp +decide [inBounds]
example (z : Int) : inBounds (t "negativeInteger") z ↔ z < 0 := by simp +decide [inBounds]

/-- Both endpoints belong to the value space and both neighbours lie outside. -/
private abbrev Endpoints (dt : WfIri) (lo hi : Int) : Prop :=
  inBounds dt lo ∧ inBounds dt hi ∧ ¬ inBounds dt (lo - 1) ∧ ¬ inBounds dt (hi + 1)

example : Endpoints (t "long") (-(2^63)) (2^63 - 1) := by decide
example : Endpoints (t "int") (-(2^31)) (2^31 - 1) := by decide
example : Endpoints (t "short") (-(2^15)) (2^15 - 1) := by decide
example : Endpoints (t "byte") (-(2^7)) (2^7 - 1) := by decide
example : Endpoints (t "unsignedLong") 0 (2^64 - 1) := by decide
example : Endpoints (t "unsignedInt") 0 (2^32 - 1) := by decide
example : Endpoints (t "unsignedShort") 0 (2^16 - 1) := by decide
example : Endpoints (t "unsignedByte") 0 (2^8 - 1) := by decide

-- Being a member of the larger real family does not make a type integral.
example : ¬ integerType xsdDecimal ∧ ¬ integerType ⟨owl "rational", rfl⟩ ∧
    ¬ integerType ⟨owl "real", rfl⟩ := by decide
example : ¬ integerType (t "unsignedInteger") ∧ ¬ integerType xsdDouble := by decide

end L4Factoidal.OWL.DS.Numeric.Tests

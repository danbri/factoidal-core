/-
Value-level controls for the RDF 2004 typed literals of the W3C
functionality-clash, Plus and Minus Zero are Distinct, and
string-integer-clash premises. A literal test alone establishes
neither the RDF graph nor the interpretation of its properties.
-/
import L4Factoidal.OWL.RdfBased.JointValueClashCheck

namespace L4Factoidal.OWL.RdfBased.JointValueClash.Tests
open L4Factoidal.RDF Spec2004 DS JointDatatypes
open Struct.DL.DatatypeVocabulary (xsd)

private def single := Floating.Format.single.iri
private def double := Floating.Format.double.iri
private def byte : WfIri := ⟨xsd "byte",rfl⟩

/-- Positive control.
Says: the two integers have different values under every joint map.
Does not say: any two integer spellings have different values. -/
theorem ages (o : Options) :
    ∃ x y, (direct o).lexical xsdInteger "18" = some x ∧
      (direct o).lexical xsdInteger "19" = some y ∧ x ≠ y :=
  (different o (a := ⟨"18",xsdInteger⟩) (b := ⟨"19",xsdInteger⟩) (by decide +kernel)).2.2

/-- Positive control.
Says: the signs of zero distinguish floating values in both formats.
Does not say: a facet can distinguish those values. -/
theorem signed_zero (o : Options) (f : Floating.Format) :
    ∃ x y, (direct o).lexical f.iri "+0.0" = some x ∧
      (direct o).lexical f.iri "-0.0" = some y ∧ x ≠ y :=
  (different o (a := ⟨"+0.0",f.iri⟩) (b := ⟨"-0.0",f.iri⟩)
    (by cases f <;> decide +kernel)).2.2

/-- Negative control.
Says: both signed integer zeros are defined and denote one value.
Does not say: the RDF terms coincide. -/
theorem integer_zero :
    Denotes ⟨"+0",xsdInteger⟩ (.rational 0) ∧
    Denotes ⟨"-0",xsdInteger⟩ (.rational 0) :=
  ⟨read_sound (by decide +kernel),read_sound (by decide +kernel)⟩

/-- Positive control.
Says: a string value cannot lie in the integer range.
Does not say: its lexical form fails the integer grammar. -/
theorem string_integer (o : Options) :
    ∃ x, (direct o).lexical xsdString "aString" = some x ∧
      ¬ (direct o).space xsdInteger x :=
  (outside o (a := ⟨"aString",xsdString⟩) (u := xsdInteger) (by decide +kernel)).2.2

-- The value spaces of the real family overlap. Spelling and datatype
-- differences alone cannot produce a clash.
#guard ¬ Different ⟨"+0",xsdInteger⟩ ⟨"-0",xsdInteger⟩
#guard ¬ Different ⟨"+018",xsdInteger⟩ ⟨"18.0",xsdDecimal⟩
#guard ¬ Different ⟨"18",xsdInteger⟩ ⟨"36/2",Numeric.rationalIRI⟩
#guard ¬ Different ⟨"0",single⟩ ⟨"+0.0",single⟩
#guard Different ⟨"0",single⟩ ⟨"0",double⟩
#guard Different ⟨"18",xsdInteger⟩ ⟨"18",xsdString⟩
#guard Outside ⟨"18",xsdString⟩ xsdInteger
#guard Outside ⟨"-INF",single⟩ Numeric.realIRI
#guard Outside ⟨"6542145",xsdInteger⟩ byte
#guard Outside ⟨"127.1",xsdDecimal⟩ byte
#guard ¬ Outside ⟨"-128",xsdInteger⟩ byte
#guard ¬ Outside ⟨"127.0",xsdDecimal⟩ byte

-- A refused reading cannot be evidence for a difference or exclusion.
#guard ¬ Different ⟨"bad",xsdInteger⟩ ⟨"0",xsdInteger⟩
#guard ¬ Different ⟨"0",single⟩ ⟨"1E4097",single⟩
#guard ¬ Outside ⟨"1E4097",single⟩ Numeric.realIRI
#guard ¬ Outside ⟨"128",byte⟩ byte

#print axioms ages
#print axioms signed_zero
#print axioms integer_zero
#print axioms string_integer
end L4Factoidal.OWL.RdfBased.JointValueClash.Tests

/-
Structural transcriptions of five OWL 2 Approved Functional Syntax
premises. The proofs start at the structural boundary. The catalogue
reader and prefix checks are exercised separately.
-/
import L4Factoidal.OWL.RdfBased.ForwardCheck
import L4Factoidal.OWL.MappingForwardInputs

namespace L4Factoidal.OWL.RdfBased.ForwardCheck.Tests
open L4Factoidal.RDF Spec2004 Struct Mapping.ForwardData JointDatatypes

open Mapping.ForwardData.Examples

/-- All translations, including different fresh label choices. -/
def Refuted (u : Ontology) : Prop :=
  (∃ g, Maps u.written g) ∧ ∀ (o : Options) iri tag r multiple g, Maps u.written g →
    ¬ Rdf2004.Consistent (rdf o iri tag r) multiple (· = g)

/-- Document transfer.
Says: A successful structural check gives a nonempty family of inconsistent
graphs.
Does not say: The test file has a valid prefix header. -/
private theorem proved {u : Ontology} {reason : Reason} (ok : check u reason = true) :
    Refuted u := by
  have valid : Check.supported u = true := by
    simp only [check,Bool.and_eq_true] at ok
    exact ok.1
  exact ⟨Check.exists_map valid,fun o iri tag r multiple => (sound o iri tag r multiple ok).2⟩

-- functionality-clash
/-- Functionality control.
Says: The two required integer fillers are incompatible with functionality.
Does not say: Nonfunctional properties have at most one filler. -/
theorem distinct_ages : Refuted ages :=
  proved (reason := .functional) (by decide +kernel)

-- Plus and Minus Zero are Distinct
/-- Signed-zero control.
Says: The two float values clash under functionality.
Does not say: Signed integer zero has the same distinction. -/
theorem float_zero : Refuted (zeros single "+0.0" "-0.0") :=
  proved (reason := .functional) (by decide +kernel)

-- string-integer-clash
/-- Range control.
Says: A required string value violates the integer range.
Does not say: Its datatype must be inferred from the spelling. -/
theorem string_integer : Refuted wrongRange :=
  proved (reason := .range) (by decide +kernel)

-- inconsistent-integer-filler
/-- Complement control.
Says: The property forces membership in the excluded class.
Does not say: The two restriction nodes are equal. -/
theorem excluded_member : Refuted (exclusion ageClass) :=
  proved (reason := .excluded) (by decide +kernel)

-- inconsistent_datatypes
/-- Restriction control.
Says: The required witness would inhabit disjoint value spaces.
Does not say: The corresponding RL rules require a witness. -/
theorem incompatible : Refuted (restrictions dp) :=
  proved (reason := .fillers) (by decide +kernel)

-- Equal values with different lexical forms cannot justify the clash.
#guard !check (zeros integer "+0" "-0") .functional
#guard !check (zeros single "0" "+0.0") .functional
#guard !check (input a p [.functionalDataProperty [] p,age (integer "18"),
  age (integer "+018")]) .functional
#guard !check (input a p [age (integer "18"),age (integer "19")]) .functional
#guard !check (input a p [.dataPropertyRange [] p (.datatype xsdString),
  age (Literal.string "aString")]) .range
#guard !check (exclusion c) .excluded
#guard !check (restrictions p) .fillers

-- Adding unrelated unsupported syntax blocks the entire translation.
#guard !check { ages with imports := [c] } .functional
#guard !check { ages with axioms := .sameIndividual [] [.named a,.named c] ::
  ages.axioms } .functional
#guard !check { ages with axioms := age ⟨⟨"x",rdfLangString,some "en",none⟩,rfl⟩ ::
  ages.axioms } .functional
#guard !check { ages with axioms := age ⟨⟨"x@",DS.rdfPlainLiteral,none,none⟩,rfl⟩ ::
  ages.axioms } .functional

-- Repetition of an axiom changes neither the scope nor the result.
/-- Extensionality.
Says: Repeating all axioms preserves every answer.
Does not say: Labels chosen by different enumerations must agree. -/
theorem repeated (u : Ontology) (reason : Reason) :
    check { u with axioms := u.axioms ++ u.axioms } reason = check u reason :=
  check_congr (by simp [Ontology.written]) reason

#print axioms distinct_ages
#print axioms float_zero
#print axioms string_integer
#print axioms excluded_member
#print axioms incompatible
#print axioms repeated
end L4Factoidal.OWL.RdfBased.ForwardCheck.Tests

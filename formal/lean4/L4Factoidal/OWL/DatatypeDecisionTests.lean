/-
OWL 2 Structural Specification §11.2, second edition, 11 December 2012.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#The_Restrictions_on_the_Axiom_Closure

These controls isolate datatype classification and ordering. Other
rules, including lexical spaces and facet admissibility, are separate.
-/
import L4Factoidal.OWL.DatatypeDefinitionCheck
import L4Factoidal.OWL.DatatypeOrderCheck

namespace L4Factoidal.OWL.DatatypeDecisionTests
open Struct Struct.Structural Struct.DL L4Factoidal.RDF

/-- The first result checks definitions. The second checks acyclicity. -/
private def results (xs : List Axiom) : Bool × Bool :=
  let o : Ontology := { axioms := xs }
  (DatatypeDefinitionCheck.check o, DatatypeOrderCheck.check o)

private def ssn : WfIri := ⟨"urn:a:SSN", rfl⟩
private def tin : WfIri := ⟨"urn:a:TIN", rfl⟩
private def tax : WfIri := ⟨"urn:a:TaxNumber", rfl⟩
private def pattern : WfIri := ⟨"http://www.w3.org/2001/XMLSchema#pattern", rfl⟩
private def note : WfIri := ⟨"urn:a:note", rfl⟩

private def aliasOf (x y : WfIri) := Axiom.datatypeDefinition [] x (.datatype y)
private def declared (x : WfIri) := Axiom.declaration [] .datatype x

/-! ## Built-ins and missing definitions -/

#guard results [] == (true, true)
#guard results [declared DS.rdfsLiteral, declared xsdString, declared DS.rdfPlainLiteral,
  declared rdfXMLLiteral] == (true, true)
#guard results [aliasOf DS.rdfsLiteral xsdString] == (false, true)
#guard results [aliasOf xsdString xsdInteger] == (false, true)
#guard results [aliasOf xsdString xsdInteger, aliasOf xsdString xsdBoolean] == (false, true)
#guard results [declared tax] == (false, true)
#guard results [aliasOf tax ssn] == (false, true)
#guard results [declared tax, aliasOf tax xsdString] == (true, true)
#guard results [.declaration [] .cls tax, .annotationAssertion [] note (.named ssn) (.iri tin)]
  == (true, true)

/-! ## The TaxNumber example of §11.2 -/

-- Bare string literals expand under §5.7 to rdf:PlainLiteral with an
-- empty language tag. Both SSN and TIN can precede TaxNumber.
private def restricted (t : WfIri) (s : String) : Axiom :=
  let l : WfLiteral := ⟨⟨s ++ "@", DS.rdfPlainLiteral, none, none⟩, rfl⟩
  .datatypeDefinition [] t (.restriction xsdString [(pattern, l)])

private def social := restricted ssn "[0-9]{3}-[0-9]{2}-[0-9]{4}"
private def identification := restricted tin "[0-9]{11}"
private def number := Axiom.datatypeDefinition [] tax (.union [.datatype ssn, .datatype tin])
private def exampleAxioms := [declared ssn, declared tin, declared tax, social, identification, number]

#guard results exampleAxioms == (true, true)
private def above (d : WfIri) :=
  DatatypeOrderCheck.reachable (DatatypeOrderCheck.dependencies { axioms := exampleAxioms }) d

#guard (above xsdString).contains tax
#guard (above DS.rdfPlainLiteral).contains tax
#guard !(above ssn).contains tin && !(above tin).contains ssn
#guard !(above tax).contains tax && !(above tax).contains xsdString

-- Adding a reverse reference creates two failures. Replacing SSN's
-- original definition instead isolates the cycle.
private def reverseRef := Axiom.datatypeDefinition [] ssn (.union [.datatype tin, .datatype tax])
#guard results (reverseRef :: exampleAxioms) == (false, false)
#guard results [number, identification, reverseRef] == (true, false)
#guard results [aliasOf ssn tax, aliasOf tin ssn, aliasOf tax tin] == (true, false)
#guard results [aliasOf tax tax] == (true, false)

/-! ## Structural identity of definitions -/

theorem repeated_operands (x y : DataRange) (t : WfIri) (anns : List Annotation) :
    sameAxiom (.datatypeDefinition anns t (.union [x, y, y]))
      (.datatypeDefinition anns t (.union [y, x])) = true := by
  rw [sameAxiom_iff]
  simp only [axiomId, AxiomId.datatypeDefinition.injEq, true_and]
  rw [rangeId_eq_iff]
  refine ⟨rfl, ?_⟩
  funext z
  simp [rangeView, image, members, or_comm]

private def reordered := Axiom.datatypeDefinition [] tax
  (.union [.datatype tin, .datatype ssn, .datatype ssn])
private def annotated (as : List Annotation) :=
  Axiom.datatypeDefinition as tax (.datatype xsdString)
private def a := Annotation.mk [] note (.iri ssn)
private def b := Annotation.mk [] note (.iri tin)

#guard results (number :: reordered :: exampleAxioms.reverse) == (true, true)
#guard results [annotated [a, b, b], annotated [b, a]] == (true, true)
#guard results [annotated [a], annotated [b]] == (false, true)
#guard results [annotated [], annotated [a]] == (false, true)
#guard results [aliasOf tax xsdInteger, aliasOf tax xsdString] == (false, true)

/-! ## Literal occurrences and dependency edges -/

private def ssnValue : WfLiteral := ⟨⟨"123-45-6789", ssn, none, none⟩, rfl⟩
private def taxValue : WfLiteral := ⟨⟨"12345678901", tax, none, none⟩, rfl⟩
private def tag : WfLiteral := ⟨⟨"hola", rdfLangString, some "es", none⟩, rfl⟩
private def nested (l : WfLiteral) := Annotation.mk [.mk [] note (.lit l)] note (.iri tin)
private def facet (l : WfLiteral) := Axiom.datatypeDefinition [] tax
  (.complement (.restriction xsdString [(pattern, l)]))

-- A literal in an annotation contributes to classification without
-- introducing a dependency in the defining range.
#guard results [annotated [nested ssnValue]] == (false, true)
#guard results [annotated [nested taxValue]] == (true, true)
#guard results [.classAssertion [] (.complement (.dataHasValue note tag)) (.named tin)]
  == (true, true)
#guard results [.classAssertion [] (.complement (.dataHasValue note taxValue)) (.named tin)]
  == (false, true)

-- A literal in an enumeration or facet has both effects.
#guard results [.datatypeDefinition [] tax (.oneOf [taxValue])] == (true, false)
#guard results [facet ssnValue] == (false, true)
#guard results [facet ssnValue, social] == (true, true)
#guard results [facet taxValue] == (true, false)

theorem self_reference (d : WfIri) :
    DatatypeOrderCheck.check { axioms := [aliasOf d d] } = false := by
  rw [Bool.eq_false_iff, ne_eq, DatatypeOrderCheck.check_iff, Datatype.ordered_iff_acyclic]
  intro acyclic
  exact acyclic d (.edge ⟨_, _, ⟨aliasOf d d, List.mem_cons_self, rfl⟩,
    Datatype.inRange_datatype.mpr rfl⟩)

#print axioms repeated_operands
#print axioms self_reference
end L4Factoidal.OWL.DatatypeDecisionTests

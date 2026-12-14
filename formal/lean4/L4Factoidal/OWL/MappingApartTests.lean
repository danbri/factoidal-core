/-
Finite controls for document-level standardisation apart. The tests
exercise occurrence, independently of OWL 2 DL position restrictions.
-/
import L4Factoidal.OWL.MappingApartCheck

namespace L4Factoidal.OWL.Mapping.ApartTests
open L4Factoidal.RDF Struct

private def left : WfIri := ⟨"urn:left", rfl⟩
private def right : WfIri := ⟨"urn:right", rfl⟩
private def p : WfIri := ⟨"urn:p", rfl⟩
private def i : WfIri := ⟨"urn:i", rfl⟩

private def nested : Axiom :=
  .declaration [.mk [.mk [.mk [] p (.anon "deep")] p (.iri i)] p (.lit (Literal.string "text"))]
    .cls i
private def filler : ClassExpr :=
  .intersection [.cls i, .someValuesFrom (.inverse p)
    (.allValuesFrom (.prop p) (.complement (.union [
      .minCard 1 (.prop p) (some (.oneOf [.named i, .anon "one"])),
      .maxCard 2 (.prop p) (some (.hasValue (.prop p) (.anon "value"))),
      .exactCard 1 (.prop p) (some (.oneOf [.anon "exact"])),
      .minCard 1 (.prop p) none])))]
private def assertion : Axiom :=
  .annotationAssertion [.mk [] p (.anon "note")] p (.anon "subject") (.anon "object")
private def original : Ontology where
  annotations := [.mk [] p (.anon "header")]
  axioms := [nested, assertion, .hasKey [] filler [.prop p] [],
    .negativeObjectPropertyAssertion [] (.prop p) (.anon "from") (.anon "to"),
    .negativeDataPropertyAssertion [] p (.anon "source") (Literal.string "deep"),
    .sameIndividual [] [.named i, .anon "same"],
    .differentIndividuals [] [.named i, .anon "different"]]

private def family (one other : Ontology) (key : WfIri) : Ontology :=
  if key = left then one else if key = right then other else {}

private def pair := family original

private def sharing (b : String) : Ontology where
  axioms := [.classAssertion [] (.cls i) (.anon b)]

private def keys := [left, right]

#guard Anonymous.labels nested == ["deep"]
#guard Anonymous.labels assertion == ["note", "subject", "object"]
#guard Anonymous.labels (.subClassOf [] (.cls i) filler) == ["one", "value", "exact"]
#guard ["deep", "one", "value", "exact", "note", "subject", "object", "from", "to",
  "source", "same", "different"].all fun b => !apart keys (pair (sharing b))

-- The text of a literal or an IRI is not a node ID. A header-only
-- annotation also lies outside the written axiom set of this check.
#guard ["text", "urn:i", "header", "fresh"].all fun b => apart keys (pair (sharing b))
#guard apart [right, left, right, left] (pair (sharing "fresh"))
#guard !apart [right, left, right, left] (pair (sharing "deep"))
#guard apart [left, left] (pair original)
#guard !apart keys (pair original)
#guard apart [] (pair original)

-- Neither repeated uses inside one axiom nor repeated axioms in one
-- document require distinct node IDs.
private def repeated : Ontology :=
  let a := Axiom.objectPropertyAssertion [] (.prop p) (.anon "local") (.anon "local")
  { axioms := [a, a] }

#guard apart keys (pair repeated)
#guard !apart keys (pair { axioms := [.dataPropertyAssertion [] p (.anon "one")
  (Literal.string "v")] })

private theorem off_keys (one other : Ontology) (k : WfIri) (outside : k ∉ keys) :
    (family one other k).axioms = [] := by
  simp [keys] at outside
  simp only [family, if_neg outside.1, if_neg outside.2]

private def subject (b : String) : Ontology where
  axioms := [.annotationAssertion [] p (.anon b) (.iri i)]

theorem separated :
    Imports.Apart DL.uses (fun k => (family repeated (subject "fresh") k).written.axioms) :=
  apart_sound (docs := family repeated (subject "fresh")) (off_keys _ _) rfl

theorem shared_subject :
    ¬ Imports.Apart DL.uses (fun k => (family repeated (subject "local") k).written.axioms) := by
  intro h
  have rejected : apart keys (family repeated (subject "local")) = false := rfl
  exact Bool.false_ne_true (rejected.symm.trans
    (apart_complete (docs := family repeated (subject "local")) keys h))

#print axioms separated
#print axioms shared_subject

end L4Factoidal.OWL.Mapping.ApartTests

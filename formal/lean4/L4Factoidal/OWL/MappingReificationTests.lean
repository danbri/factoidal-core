/-
OWL 2 Mapping §§3.1.2, 3.2.2 and 3.2.5. These examples check only
the four links and the Table 8 classification. A complete Table 10
match also needs the main triple and, for nesting, an isolation test.
-/
import L4Factoidal.OWL.MappingReificationCheck

namespace L4Factoidal.OWL.Mapping.ReificationTests
open L4Factoidal.RDF

private def i : WfIri := ⟨"urn:example:i", rfl⟩
private def j : WfIri := ⟨"urn:example:j", rfl⟩
private def k : WfIri := ⟨"urn:example:k", rfl⟩
private def node := Subject.bnode "x"
private def typed (kind : WfIri) : Triple := ⟨node, rdfType, .iri kind⟩

-- Table 8 counts the type alone, on blank nodes only.
#guard isRIND [typed owlAxiom] node
#guard isRIND [typed owlAnnotation] node
#guard isRIND [typed owlAllDisjointClasses] node
#guard isRIND [typed owlAllDisjointProperties] node
#guard isRIND [typed owlAllDifferent] node
#guard isRIND [typed owlNegativePropertyAssertion] node
#guard !isRIND [typed owlRestriction] node
#guard !isRIND [typed owlOntology] node
#guard !isRIND [⟨.iri i, rdfType, .iri owlAxiom⟩] (.iri i)
#guard !isRIND [typed owlAxiom] (.bnode "other")

private def main : Triple := ⟨.iri i, rdfsSubClassOf, .iri j⟩
private def source : Triple := ⟨node, owlAnnotatedSource, .iri i⟩
private def property : Triple := ⟨node, owlAnnotatedProperty, .iri rdfsSubClassOf⟩
private def target : Triple := ⟨node, owlAnnotatedTarget, .iri j⟩
private def links := [typed owlAxiom, source, property, target]
private def note : Triple := ⟨node, rdfsComment, .literal (Literal.string "note")⟩

-- The reifier is still identifiable after one removes the main triple.
#guard reifiers links owlAxiom main == ["x"]
#guard reifiers (note :: main :: links) owlAxiom main == ["x"]
#guard reifiers (links.reverse ++ links) owlAxiom main == ["x"]
#guard reifiers links owlAnnotation main == []
#guard reifiers [source, property, target] owlAxiom main == []
#guard reifiers [typed owlAxiom, property, target] owlAxiom main == []
#guard reifiers [typed owlAxiom, source, target] owlAxiom main == []
#guard reifiers [typed owlAxiom, source, property] owlAxiom main == []
#guard reifiers links owlAxiom {main with s := .iri k} == []
#guard reifiers links owlAxiom {main with p := rdfType} == []
#guard reifiers links owlAxiom {main with o := .iri k} == []

-- No first-value policy. Two complete candidates remain visible.
private def both := links ++ frameList owlAxiom "y" main
#guard (reifiers both owlAxiom main).length == 2
#guard (reifiers both.reverse owlAxiom main).contains "x"
#guard (reifiers both.reverse owlAxiom main).contains "y"
#guard (reifiers (⟨node, owlAnnotatedTarget, .iri k⟩ :: links) owlAxiom main).contains "x"

-- A nested annotation can have a blank source and a literal target.
private def w := Subject.bnode "w"
private def nested : List Triple :=
  [⟨w, rdfType, .iri owlAnnotation⟩,
   ⟨w, owlAnnotatedSource, .bnode "x"⟩,
   ⟨w, owlAnnotatedProperty, .iri rdfsComment⟩,
   ⟨w, owlAnnotatedTarget, .literal (Literal.string "note")⟩]

#guard reifiers nested owlAnnotation note == ["w"]
#guard reifiers nested owlAxiom note == []
#guard reifiers nested owlAnnotation {note with o := .literal (Literal.string "NOTE")} == []
#guard reifiers (links ++ nested) owlAnnotation note == ["w"]
#guard reifiers (links ++ nested) owlAxiom main == ["x"]

theorem links_identify : Reifies (GraphDen.ofList links) owlAxiom "x" main :=
  (mem_reifiers_iff ..).mp (by decide +kernel)

theorem nested_identify : Reifies (GraphDen.ofList nested) owlAnnotation "w" note :=
  (mem_reifiers_iff ..).mp (by decide +kernel)

theorem duplicate (xs : List Triple) (kind : WfIri) (t : Triple) :
    (reifiers (xs.reverse ++ xs) kind t).Perm (reifiers xs kind t) := by
  apply reifiers_perm
  apply GraphDen.ext
  intro u
  simp

#print axioms links_identify
#print axioms nested_identify
#print axioms duplicate

end L4Factoidal.OWL.Mapping.ReificationTests

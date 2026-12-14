/-
Controls on axiom annotation sources, OWL 2 Mapping §3.2.5.
These exercise candidate output, independently of graph acceptance.
-/
import L4Factoidal.OWL.MappingAxiomCheck

namespace L4Factoidal.OWL.Mapping.Axioms.Tests
open L4Factoidal.RDF Struct Struct.Structural

private def i : WfIri := ⟨"urn:i", rfl⟩
private def j : WfIri := ⟨"urn:j", rfl⟩
private def k : WfIri := ⟨"urn:k", rfl⟩
private def u := Subject.bnode "u"
private def v := Subject.bnode "v"
private def typed (kind : WfIri) : Triple := ⟨u, rdfType, .iri kind⟩
private def comment : Annotation := .mk [] rdfsComment (.iri i)
private def labelAnn : Annotation := .mk [comment] rdfsLabel (.iri j)

-- The four direct carriers are a strict subset of the Table 8 kinds.
#guard sources [] (typed owlAllDisjointClasses) == [some u]
#guard sources [] (typed owlAllDisjointProperties) == [some u]
#guard sources [] (typed owlAllDifferent) == [some u]
#guard sources [] (typed owlNegativePropertyAssertion) == [some u]
#guard sources [] (typed owlAnnotation) == [none]
#guard sources [] (typed owlAxiom) == [none]
#guard sources [] ⟨.iri i, rdfType, .iri owlAllDifferent⟩ == [none]
#guard sources [] ⟨u, rdfsLabel, .iri owlAllDifferent⟩ == [none]

-- An extra reifier of a carrier's type triple does not override
-- the direct carrier. Its disposition is a separate graph-level check.
private def neg : Triple := typed owlNegativePropertyAssertion
private def negSide : List Triple :=
  [⟨u, ⟨"http://www.w3.org/2002/07/owl#sourceIndividual", rfl⟩, .iri i⟩,
   ⟨u, ⟨"http://www.w3.org/2002/07/owl#assertionProperty", rfl⟩, .iri k⟩,
   ⟨u, ⟨"http://www.w3.org/2002/07/owl#targetIndividual", rfl⟩, .iri j⟩]
private def direct : ANN.Rows :=
  ⟨neg :: negSide ++ frameList owlAxiom "v" neg, [(u, labelAnn), (v, comment)]⟩

example : attach direct [⟨neg, .negativeObjectPropertyAssertion [] (.prop k) (.named i) (.named j)⟩] =
    [.negativeObjectPropertyAssertion [labelAnn] (.prop k) (.named i) (.named j)] := rfl

private def main : Triple := ⟨.iri i, rdfsSubClassOf, .iri j⟩
private def plain : Occurrence := ⟨main, .subClassOf [] (.cls i) (.cls j)⟩
private def first := frameList owlAxiom "u" main
private def second := frameList owlAxiom "v" main

-- The subject's own annotations are not annotations of its SubClassOf
-- axiom. Incomplete, wrong-kind or wrong-target frames cannot supply them.
example : attach ⟨[main], [(.iri i, comment)]⟩ [plain] = [plain.body] := rfl
#guard sources (main :: first.tail) main == [none]
#guard sources (main :: frameList owlAnnotation "u" main) main == [none]
#guard sources (main :: frameList owlAxiom "u" {main with o := .iri k}) main == [none]
#guard sources (main :: first ++ first) main == [some u]

private def both : ANN.Rows := ⟨main :: first ++ second, [(u, labelAnn), (v, comment)]⟩
private def annotatedBy (p : WfIri) : Axiom → Bool
  | .subClassOf [.mk _ q _] (.cls x) (.cls y) => p == q && x == i && y == j
  | _ => false

-- Two complete Table 17 frames supply two candidates. Neither a
-- third plain candidate nor a union of their annotations is emitted.
#guard (attach both [plain]).length == 2
#guard (attach both [plain]).any (annotatedBy rdfsLabel)
#guard (attach both [plain]).any (annotatedBy rdfsComment)
#guard !(sources both.rest main).contains none
#guard (attach both []).isEmpty

theorem row_order (s : ANN.Rows) (a b : Occurrence) :
    images axiomId (attach s [a, b, a]) = images axiomId (attach s [b, a]) := by
  apply attach_congr rfl
  intro r
  simp [or_comm]

theorem same_models {V O D : Type} {M : DS.DatatypeMap V} {vocab : DS.Vocabulary M}
    (I : DS.Interpretation vocab O D) :
    I.Model (fun a => a = plain.body) ↔ I.Model (fun a => a ∈ attach both [plain]) := by
  simpa using (correspond_attach both [plain]).model I

#print axioms row_order
#print axioms same_models

end L4Factoidal.OWL.Mapping.Axioms.Tests

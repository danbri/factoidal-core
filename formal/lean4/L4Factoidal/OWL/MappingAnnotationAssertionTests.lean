/-
Controls for OWL 2 Mapping to RDF Graphs §3.2.5 annotation assertions.
-/
import L4Factoidal.OWL.MappingAnnotationAssertions

namespace L4Factoidal.OWL.Mapping.ANN.AssertionTests
open L4Factoidal.RDF Struct Struct.Structural

private def i : WfIri := ⟨"urn:i", rfl⟩
private def j : WfIri := ⟨"urn:j", rfl⟩
private def note : Annotation := .mk [] rdfsComment (.iri j)
private def ap (p : WfIri) : Bool := p == rdfsComment || p == rdfsLabel

/-- An ontology header is eligible. The same row can supply an
ontology annotation and a separate annotation assertion. -/
private def header : List Triple :=
  [⟨.iri i, rdfType, .iri owlOntology⟩, ⟨.iri i, rdfsComment, .iri j⟩]

example : OntologyAnnotations (read ap header).den (.iri i) (annotationId note) :=
  ⟨note, List.Mem.head _, rfl⟩

example : (read ap header).assertions header =
    [.annotationAssertion [] rdfsComment (.named i) (.iri j)] := rfl

private def main : Triple := ⟨.iri i, rdfsLabel, .literal (Literal.string "label")⟩
private def child : Triple := ⟨.bnode "r", rdfsComment, .iri j⟩
private def nested := main :: child :: frameList owlAnnotation "r" main
private def rows := read ap nested

-- The reification node is excluded even after its identifying triples
-- have been consumed. Passing the residual graph would add a spurious axiom.
#guard rows.rest.isEmpty
#guard rows.entries.length == 2
#guard (rows.assertions rows.rest).length == 2
#guard (rows.assertions nested).length == 1
#guard (rows.assertions nested).all fun a =>
  match a with
  | .annotationAssertion [.mk [] p (.iri q)] prop (.named x) (.lit v) =>
    p == rdfsComment && q == j && prop == rdfsLabel && x == i && v == Literal.string "label"
  | _ => false

-- Typing alone excludes the matching blank node. No general exclusion
-- of blank subjects, restriction subjects or IRIs follows from Table 8.
private def candidates : Rows := ⟨[], [
  (.bnode "r", note), (.bnode "s", note), (.iri i, note)]⟩
private def classified : List Triple :=
  [⟨.bnode "r", rdfType, .iri owlAllDifferent⟩,
   ⟨.bnode "s", rdfType, .iri owlRestriction⟩,
   ⟨.iri i, rdfType, .iri owlAxiom⟩]

example : candidates.assertions classified =
    [.annotationAssertion [] rdfsComment (.anon "s") (.iri j),
     .annotationAssertion [] rdfsComment (.named i) (.iri j)] := rfl

private def repeated : Rows :=
  ⟨[], [(.iri i, .mk [note, note] rdfsLabel (.anon "a"))]⟩

/-- A different representative of the nested annotation set
also witnesses the assertion in the mathematical relation. -/
theorem duplicate_children : Assertion (.ofList []) repeated.den
    (axiomId (.annotationAssertion [note] rdfsLabel (.named i) (.anon "a"))) := by
  apply (repeated.assertions_iff [] _).mp
  refine ⟨.annotationAssertion [note, note] rdfsLabel (.named i) (.anon "a"),
    List.Mem.head _, ?_⟩
  have eq : images annotationId [note, note] = images annotationId [note] := by
    funext a
    simp [images, image, members]
  simp only [axiomId, eq]

example {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D) (P : DS.Ontology) :
    DS.Equivalent v P (fun a => P a ∨ a ∈ rows.assertions nested) :=
  (rows.correspond_assertions nested P).equivalent v

#print axioms duplicate_children

end L4Factoidal.OWL.Mapping.ANN.AssertionTests

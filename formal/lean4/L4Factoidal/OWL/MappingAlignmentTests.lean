import L4Factoidal.OWL.MappingAlignment

/-! Standalone graph and axiom comparison, with no imports or byte parsers. -/
namespace L4Factoidal.OWL.Mapping.Alignment.Tests
open L4Factoidal.RDF Struct

private def u : WfIri := ⟨"urn:u", rfl⟩
private def v : WfIri := ⟨"urn:v", rfl⟩
private def x : WfIri := ⟨"urn:x", rfl⟩
private def header := typeTriple (.iri u) owlOntology
private def property := typeTriple (.iri v) owlObjectProperty
private def edge : Triple := ⟨.iri x, v, .iri x⟩
private def ax := Axiom.objectPropertyAssertion [] (.prop v) (.named x) (.named x)
private def graph := FiniteGraph.ofList [header,property,edge]

private def agrees (g : FiniteGraph) (other : Ontology) : Bool :=
  ((Alignment.compare g other).bind (·.answer)) == some true

#guard agrees graph {axioms := [ax]}
#guard agrees (.ofList [edge,property,edge,header]) {axioms := [ax,ax]}
#guard !agrees graph {}
#guard !agrees graph {imports := [u], axioms := [ax]}
#guard !agrees graph {axioms := [.negativeObjectPropertyAssertion [] (.prop v) (.named x) (.named x)]}
#guard !agrees (.ofList [edge]) {axioms := [ax]}
#guard agrees (.ofList [header]) {}
#guard !agrees (.ofList []) {}

end L4Factoidal.OWL.Mapping.Alignment.Tests

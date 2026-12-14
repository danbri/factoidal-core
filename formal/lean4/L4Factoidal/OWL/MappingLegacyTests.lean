import L4Factoidal.OWL.MappingLegacyCheck
import L4Factoidal.OWL.MappingDeclarationCheck

/-! Tests for the transition from Tables 16 and 17 to Table 18. -/
namespace L4Factoidal.OWL.Mapping.Match.LegacyTests
open L4Factoidal.RDF

private def c : WfIri := ⟨"urn:test:C", rfl⟩
private def i : WfIri := ⟨"urn:test:i", rfl⟩
private def maps := initialMaps [] [(.cls, c)]
private def head : Triple := ⟨.iri c, owlOneOf, .bnode "xs"⟩
private def first : Triple := ⟨.bnode "xs", rdfFirst, .iri i⟩
private def rest : Triple := ⟨.bnode "xs", rdfRest, .iri rdfNil⟩

#guard legacyOnly maps []
#guard legacyOnly maps [head, first, rest]
#guard legacyOnly maps [rest, first, head, rest]
#guard legacyOnly maps [⟨.iri c, owlComplementOf, .iri owlThing⟩,
  ⟨.iri c, owlUnionOf, .iri rdfNil⟩, ⟨.iri c, owlIntersectionOf, .iri rdfNil⟩]
#guard [rdfType, rdfsSubClassOf, owlSameAs, owlHasKey, owlPropertyChainAxiom, i].all
  fun p => !legacyOnly maps [head, first, ⟨.iri c, p, .iri i⟩, rest]

-- Even an orphan list edge can pass the phase check. A successful
-- Table 18 derivation would additionally have to consume that edge.
#guard legacyOnly maps [first]
theorem exhausted : ∀ m, ¬ Axioms.Matches maps (.ofList [head, first, rest]) m :=
  legacyOnly_sound rfl

-- Without checking the maps, both assertion shapes could be missed.
private def op := initialMaps [] [(.objectProperty, rdfFirst)]
private def dp := initialMaps [] [(.dataProperty, rdfFirst)]
private def value := Literal.string "v"
private def edge : Triple := ⟨.bnode "xs", rdfFirst, .literal value⟩

#guard !legacyOnly op [head, first, rest]
#guard !legacyOnly dp [edge]

theorem assertion_edges :
    Axioms.Binary op ⟨first, .objectPropertyAssertion [] (.prop rdfFirst) (.anon "xs") (.named i)⟩ ∧
    Axioms.Binary dp ⟨edge, .dataPropertyAssertion [] rdfFirst (.anon "xs") value⟩ :=
  ⟨.objectPropertyAssertion (.bnode "xs") (.iri i) rfl,
   .dataPropertyAssertion (.bnode "xs") value rfl rfl⟩

#print axioms exhausted
#print axioms assertion_edges

end L4Factoidal.OWL.Mapping.Match.LegacyTests

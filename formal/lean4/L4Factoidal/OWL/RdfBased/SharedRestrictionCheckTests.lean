import L4Factoidal.OWL.RdfBased.SharedRestrictionTransfer

namespace L4Factoidal.OWL.RdfBased.SharedRestrictionCheck.Tests
open L4Factoidal.RDF RL

private def p : WfIri := ⟨"urn:p",rfl⟩
private def q : WfIri := ⟨"urn:q",rfl⟩
private def value : WfIri := ⟨"urn:v",rfl⟩
private def root : Subject := .bnode "restriction"
private def fixed : Triple := ⟨root,owlHasValue,.iri value⟩
private def side (r : WfIri) (d : Subject) : List Triple :=
  [⟨.iri r,rdfType,.iri owlFunctionalProperty⟩,⟨.iri r,rdfsDomain,d.toTerm⟩,⟨d,owlOnProperty,.iri r⟩]
private def premise := fixed :: (side p root ++ side q root)
private def goal : List Triple := [⟨.iri p,owlEquivalentProperty,.iri q⟩]

#guard check premise goal
#guard check (premise.reverse ++ premise) (goal ++ goal)
#guard check premise [⟨.iri q,owlEquivalentProperty,.iri p⟩]
#guard !check (premise.erase fixed) goal
#guard !check (premise.erase ⟨.iri p,rdfType,.iri owlFunctionalProperty⟩) goal
#guard !check (premise.erase ⟨.iri q,rdfsDomain,root.toTerm⟩) goal
#guard !check (premise.erase ⟨root,owlOnProperty,.iri q⟩) goal
#guard !check (fixed :: (side p root ++ side q (.bnode "other"))) goal
#guard !check premise (goal ++ [⟨.iri p,owlSameAs,.iri q⟩])
#guard !check premise [⟨.iri p,owlEquivalentProperty,.bnode "other"⟩]

/-- Kernel reduction on this presentation, with an arbitrary further
restriction on the underlying datatype interpretation. -/
theorem example_entailment (base : (i : RDF.Interp) → Parameters i → Prop) :
    GraphDen.EntailsUnder (UnderTables base) (.ofList premise) (.ofList goal) :=
  shared_under_tables base (sound (by decide))

theorem for_datatype_map {D V : Type} (b : Background D V) (d : D) (multiple : Bool)
    (scope : b.CoversGoal d multiple (.ofList premise) (.ofList goal)) :
    b.Entails d multiple (· = .ofList premise) (· = .ofList goal) :=
  (b.entails_singletons d _ _).mpr ⟨scope,example_entailment _⟩

#guard !resourceOnly [⟨root,owlHasValue,.literal (Literal.string "x")⟩]

theorem for_rdf2004 {A : Type} (D : Rdf2004.Specification A) (multiple : Bool) :
    Rdf2004.Entails D multiple (· = graph2004 premise (by decide)) (· = graph2004 goal (by decide)) :=
  entails_resources D multiple (by decide) _ _

example : graph2004 (premise.reverse ++ premise) (by decide) = graph2004 premise (by decide) :=
  graph2004_congr (by intro t; simp)

#print axioms for_rdf2004
#print axioms example_entailment
#print axioms for_datatype_map
end L4Factoidal.OWL.RdfBased.SharedRestrictionCheck.Tests

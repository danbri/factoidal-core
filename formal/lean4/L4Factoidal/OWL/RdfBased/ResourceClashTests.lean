/-
Controls for the resource fragment of the OWL 2 RL clash detector.
Every positive control exercises one of the cases discharged by the
RDF-Based semantic tables. A failed check supplies no model.
-/
import L4Factoidal.OWL.RdfBased.ResourceClash

namespace L4Factoidal.OWL.RdfBased.ResourceClash.Tests
open L4Factoidal.RDF RL
open SharedRestrictionCheck (graph2004)

private def p : WfIri := ⟨"urn:p",rfl⟩
private def q : WfIri := ⟨"urn:q",rfl⟩
private def edge : Triple := ⟨.bnode "x",p,.bnode "y"⟩
private def other : Triple := ⟨.bnode "x",q,.bnode "y"⟩
private def same : Triple := ⟨.bnode "x",owlSameAs,.bnode "y"⟩
private def different : Triple := ⟨.bnode "x",owlDifferentFrom,.bnode "y"⟩

#guard !check []
#guard !check [different]
#guard check [same,different]
#guard check [⟨.iri p,rdfType,.iri owlIrreflexiveProperty⟩,⟨.bnode "x",p,.bnode "x"⟩]
#guard !check [⟨.iri p,rdfType,.iri owlIrreflexiveProperty⟩,edge]
#guard check [⟨.iri p,rdfType,.iri owlAsymmetricProperty⟩,edge,⟨.bnode "y",p,.bnode "x"⟩]
#guard check [⟨.iri p,owlPropertyDisjointWith,.iri q⟩,edge,other]
#guard !check [⟨.iri p,owlPropertyDisjointWith,.iri q⟩,edge,⟨.bnode "x",q,.bnode "z"⟩]

-- Table 5.15 uses all three links with the same assertion resource.
-- Neither version requires an explicit rdf:type on that resource.
private def negative (link : WfIri) (assertion : BNodeId) : List Triple :=
  [⟨.bnode "n",owlSourceIndividual,.bnode "x"⟩, ⟨.bnode "n",owlAssertionProperty,.iri p⟩,
   ⟨.bnode assertion,link,.bnode "y"⟩,edge]

#guard check (negative owlTargetIndividual "n")
#guard check (negative owlTargetValue "n")
#guard !check (negative owlTargetIndividual "another")

private def memberships : List Triple :=
  [⟨.bnode "z",rdfType,.bnode "x"⟩,⟨.bnode "z",rdfType,.bnode "y"⟩]
private def impossible : Triple := ⟨.bnode "z",rdfType,.iri owlNothing⟩

#guard check [impossible]
#guard check (⟨.bnode "x",owlComplementOf,.bnode "y"⟩ :: memberships)
#guard check (⟨.bnode "x",owlDisjointWith,.bnode "y"⟩ :: memberships)

private def header (kind link : WfIri) : List Triple :=
  [⟨.bnode "w",rdfType,.iri kind⟩,⟨.bnode "w",link,.bnode "a"⟩]
private def two (x y : Term) : List Triple :=
  [⟨.bnode "a",rdfFirst,x⟩,⟨.bnode "a",rdfRest,.bnode "b"⟩,
   ⟨.bnode "b",rdfFirst,y⟩,⟨.bnode "b",rdfRest,.iri rdfNil⟩]
private def xy := two (.bnode "x") (.bnode "y")
private def differentList (link : WfIri) := header owlAllDifferent link ++ xy
private def classes := header owlAllDisjointClasses owlMembers
private def properties := header owlAllDisjointProperties owlMembers

#guard check (classes ++ xy ++ memberships)
#guard check (properties ++ two (.iri p) (.iri q) ++ [edge,other])
#guard check (same :: differentList owlMembers)
#guard check (same :: differentList owlDistinctMembers)
#guard !check (differentList owlMembers)
#guard check ((same :: differentList owlMembers).reverse ++ [same])

-- Two positions can repeat a class. Two alternative first elements at
-- a single position do not provide a pair in any one sequence.
#guard check (classes ++ two (.bnode "x") (.bnode "x") ++ [⟨.bnode "z",rdfType,.bnode "x"⟩])
#guard !check (classes ++ memberships ++ [⟨.bnode "a",rdfFirst,.bnode "x"⟩,
  ⟨.bnode "a",rdfFirst,.bnode "y"⟩,⟨.bnode "a",rdfRest,.iri rdfNil⟩])
#guard !check (classes ++ memberships ++ xy.dropLast)

-- Even a detectable resource clash is left outside this client's
-- domain if a literal occurs elsewhere in the input.
#guard !check [impossible,⟨.bnode "r",owlMaxCardinality,.literal litNni0⟩]

example (xs : List Triple) : check (xs.reverse ++ xs) = check xs :=
  check_congr (fun _ => by simp)

theorem either_mode {A : Type} (D : Rdf2004.Specification A) (multiple : Bool) :
    ¬ Rdf2004.Consistent D multiple (· = graph2004 [impossible] (by decide)) :=
  inconsistent D multiple (xs := [impossible]) (by decide +kernel) (by decide)

#print axioms either_mode
end L4Factoidal.OWL.RdfBased.ResourceClash.Tests

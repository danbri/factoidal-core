import L4Factoidal.OWL.RdfBased.PointClauses

/-! Regression tests for bounded refutation at one resource.
A negative check only records that this search found no refutation. -/
namespace L4Factoidal.OWL.RdfBased.PointClauses.Tests
open L4Factoidal.RDF RL ClauseCheck

-- Units propagate even at zero fuel. The square needs one split.
private def square : List (Clause Nat) :=
  [[(0,true),(1,true)], [(0,true),(1,false)], [(0,false),(1,true)], [(0,false),(1,false)]]

example : refute 0 [[(0,true)],[(0,false),(1,true)],[(1,false)]] = true := by decide +kernel
#guard !refute 0 square
example : refute 1 square = true := by decide +kernel
-- Removing the first clause admits the all-false assignment.
#guard !refute 1 square.tail

private def a : WfIri := ⟨"urn:a",rfl⟩
private def b : WfIri := ⟨"urn:b",rfl⟩
private def c : WfIri := ⟨"urn:c",rfl⟩
private def u : WfIri := ⟨"urn:u",rfl⟩
private def v : WfIri := ⟨"urn:v",rfl⟩
private def edge (s p o : WfIri) : Triple := ⟨.iri s,p,.iri o⟩

private def clash (xs : List Triple) :=
  refute 1 ([((Term.iri a,false),true)] :: clauses xs)

-- At a, equality with b propagates its type.
#guard clash [edge a owlSameAs b,edge b rdfType owlNothing]
#guard !clash [edge a owlSameAs b,edge b rdfType owlThing]

-- Complete readings include the empty list. A prefix alone supplies no equation.
#guard clash [edge owlNothing owlIntersectionOf rdfNil]
private def prefixList := [edge owlThing owlUnionOf c,edge c rdfFirst owlNothing]
#guard clash (prefixList ++ [edge c rdfRest rdfNil])
#guard !clash prefixList
#guard !clash (prefixList ++ [edge c rdfRest c])

private def pair (s t : String) (x y : WfIri) : List Triple :=
  [⟨.iri c,owlOneOf,.bnode s⟩,⟨.bnode s,rdfFirst,.iri x⟩,⟨.bnode s,rdfRest,.bnode t⟩,
   ⟨.bnode t,rdfFirst,.iri y⟩,⟨.bnode t,rdfRest,.iri rdfNil⟩]

-- The two readings enumerate the same class. Different spellings
-- alone cannot exclude a = b. An asserted difference inside the
-- other enumeration forces both pairs to have distinct members.
private def readings := edge a owlSameAs b :: (pair "s" "t" a b ++ pair "x" "y" u v)
#guard !clash readings
#guard !clash (edge u owlDifferentFrom owlNothing :: readings)
#guard clash (edge v owlDifferentFrom u :: readings)
#guard !clash (edge v owlDifferentFrom u :: readings.dropLast)

end L4Factoidal.OWL.RdfBased.PointClauses.Tests

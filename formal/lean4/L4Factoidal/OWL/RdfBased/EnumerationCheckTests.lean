import L4Factoidal.OWL.RdfBased.EnumerationCheck

namespace L4Factoidal.OWL.RdfBased.EnumerationCheck.Tests
open L4Factoidal.RDF RL
open L4Factoidal.RDFS (rdfsResource)
open SharedRestrictionCheck (graph2004)

private def root : Triple := ⟨.iri owlThing,owlOneOf,.bnode "A"⟩
private def firstA : Triple := ⟨.bnode "A",rdfFirst,.iri owlThing⟩
private def firstB : Triple := ⟨.bnode "B",rdfFirst,.iri owlThing⟩
private def next : Triple := ⟨.bnode "A",rdfRest,.bnode "B"⟩
private def exitEdge : Triple := ⟨.bnode "B",rdfRest,.iri rdfNil⟩
private def back : Triple := ⟨.bnode "B",rdfRest,.bnode "A"⟩
private def otherB : Triple := ⟨.bnode "B",rdfFirst,.iri owlNothing⟩
private def two := [next,exitEdge,firstA,firstB]
private def closed := [root,firstA,next,firstB,back]
private def subclass : Triple := ⟨.iri owlThing,rdfsSubClassOf,.bnode "c"⟩
private def enumeration : Triple := ⟨.bnode "c",owlOneOf,.bnode "A"⟩

#guard check [⟨.iri owlThing,owlOneOf,.iri rdfNil⟩]
#guard check [⟨.iri rdfsResource,owlOneOf,.iri rdfNil⟩]
#guard check (root :: two)
#guard check (root :: root :: two.reverse)
#guard check (subclass :: enumeration :: two)
#guard !check (enumeration :: two)
#guard !check []
#guard !check [root]
#guard !check [root,firstA,next,exitEdge]
#guard !check [root,next,firstB,exitEdge]
#guard !check (⟨.bnode "A",rdfFirst,.literal (Literal.string "x")⟩ :: root :: two)

-- Arbitrary walks around the cycle never reach rdf:nil. A second
-- rdf:rest edge at B provides a finite reading, even when there is
-- a second choice of rdf:first there as well.
#guard !check closed
#guard check (exitEdge :: closed)
#guard check (otherB :: exitEdge :: closed)

/-- Both modes of the optional tuple conditions, for every supplied
datatype interpretation. The sequence may repeat an element. -/
theorem repeated {A : Type} (D : Rdf2004.Specification A) (multiple : Bool) :
    ¬ Rdf2004.Consistent D multiple (· = graph2004 (root :: two) (by decide)) := by
  apply inconsistent D multiple
  apply (check_iff _).mpr
  exact ⟨by decide,root,by simp,rfl,.inl (.inl rfl), (hasReading_iff _ _).mp (by decide +kernel)⟩

#print axioms repeated
end L4Factoidal.OWL.RdfBased.EnumerationCheck.Tests

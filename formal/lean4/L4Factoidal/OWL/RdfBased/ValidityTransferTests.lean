/-
A proof of a sequent and evidence of a well-formed semantic test
have different obligations under OWL 2 Conformance §3.1.2.
-/
import L4Factoidal.OWL.RdfBased.ValidityTransfer

namespace L4Factoidal.OWL.RdfBased.ValidityTransfer.Tests
open L4Factoidal.RDF Spec2004 RL SharedRestrictionCheck

private def top : Triple := ⟨.iri owlThing,rdfType,.iri owlClass⟩
private def bottom : Triple := ⟨.iri owlThing,rdfType,.iri owlNothing⟩
private def link : Triple := ⟨.bnode "r",owlOnProperty,.iri rdfType⟩
private def first : Triple := ⟨.bnode "s",rdfFirst,.iri owlThing⟩

#guard positive [] []
#guard positive [top] [top]
#guard positive [top,top] [top]
#guard !negative [top] [top]
-- Any graph entails itself, even one without a model.
#guard (ResourceEvidence.consequence [bottom] [bottom]).isSome
#guard !positive [bottom] [bottom]
-- A countermodel already satisfies the premise. The conclusion
-- must have an independent model.
#guard AliasJoint.counter [] [first,bottom]
#guard !negative [] [first,bottom]
#guard !negative [] [link,bottom]

theorem presentation (xs ys : List Triple) :
    positive (xs ++ xs.reverse) ys.reverse = positive xs ys ∧
    negative (xs ++ xs.reverse) ys.reverse = negative xs ys :=
  ValidityTransfer.congr (by simp) (by simp)

#print axioms presentation
end L4Factoidal.OWL.RdfBased.ValidityTransfer.Tests

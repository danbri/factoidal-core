/-
Controls for inference of resource links from numeric restrictions.
A false check makes no consistency assertion.
-/
import L4Factoidal.OWL.RdfBased.CardinalityAugment

namespace L4Factoidal.OWL.RdfBased.CardinalityAugment.Tests
open L4Factoidal.RDF RL

private def q : WfIri := ⟨"urn:q",rfl⟩
private def r : WfIri := ⟨"urn:r",rfl⟩
private def num (n : String) : Term := .literal ⟨⟨n,xsdNonNegativeInteger,none,none⟩,rfl⟩
private def both : List Triple :=
  [⟨.bnode "x",rdfType,.bnode "L"⟩,⟨.bnode "x",rdfType,.bnode "U"⟩]
private def bounds (n m : String) (prop := q) (pred := owlMaxCardinality) : List Triple :=
  [⟨.bnode "L",owlOnProperty,.iri q⟩,⟨.bnode "L",owlMinCardinality,num n⟩,
   ⟨.bnode "U",owlOnProperty,.iri prop⟩,⟨.bnode "U",pred,num m⟩]
private def comp : Triple := ⟨.bnode "L",owlComplementOf,.bnode "U"⟩
private def excl : Triple := ⟨.bnode "L",owlDisjointWith,.bnode "U"⟩
private def overflow := both ++ bounds "2" "+0001"
private def inc (a b : WfIri) : Triple := ⟨.iri a,rdfsSubPropertyOf,.iri b⟩

#guard links overflow == [comp]
#guard clash overflow
#guard clash (overflow.reverse ++ overflow)
#guard links (bounds "1" "0" q owlCardinality) == [comp]
#guard links (bounds "2" "1" q owlCardinality) == [excl]
#guard links (bounds "3" "1") == [excl]
#guard links (inc q r :: bounds "2" "1" r) == [excl]
#guard clash (inc q r :: both ++ bounds "2" "1" r)
#guard !clash (inc r q :: both ++ bounds "2" "1" r)
#guard !clash (both ++ bounds "1" "1")
#guard !clash (both ++ bounds "2" "-1")
#guard !clash (both ++ bounds "2" "1x")
#guard !clash (bounds "2" "1")

private def globalBound : List Triple :=
  [⟨.iri owlThing,rdfsSubClassOf,.bnode "U"⟩,⟨.bnode "U",owlOnProperty,.iri q⟩,
   ⟨.bnode "U",owlMaxCardinality,num "1"⟩]
#guard links globalBound == [⟨.iri q,rdfType,.iri owlFunctionalProperty⟩]
#guard (links (both ++ globalBound.tail)).isEmpty

end L4Factoidal.OWL.RdfBased.CardinalityAugment.Tests

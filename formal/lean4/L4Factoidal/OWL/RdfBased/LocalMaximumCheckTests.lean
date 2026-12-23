/-
Local upper bounds in the RDF-Based search. A negative guard only
records the absence of a refutation by this method.
-/
import L4Factoidal.OWL.RdfBased.LocalMaximumCheck

namespace L4Factoidal.OWL.RdfBased.LocalMaximumCheck.Tests
open L4Factoidal.RDF RL

private def p : WfIri := ⟨"urn:p",rfl⟩
private def q : WfIri := ⟨"urn:q",rfl⟩
private def someEdge (name filler : String) (role : WfIri) : List Triple :=
  [⟨.bnode name,owlOnProperty,.iri role⟩,⟨.bnode name,owlSomeValuesFrom,.bnode filler⟩]
private def bound (role pred : WfIri) (n : String) : List Triple :=
  [⟨.bnode "lim",owlOnProperty,.iri role⟩,
   ⟨.bnode "lim",pred,.literal ⟨⟨n,xsdNonNegativeInteger,none,none⟩,rfl⟩⟩]
private def atLimit (x : String) : Triple := ⟨.bnode x,rdfType,.bnode "lim"⟩
private def demands : List Triple :=
  [⟨.bnode "x",rdfType,.bnode "r"⟩,⟨.bnode "x",rdfType,.bnode "s"⟩] ++
  someEdge "r" "C" p ++ someEdge "s" "D" q
private def apart : Triple := ⟨.bnode "C",owlDisjointWith,.bnode "D"⟩
private def inclusion : Triple := ⟨.iri q,rdfsSubPropertyOf,.iri p⟩
private def base := inclusion :: apart :: demands
private def maxOne := bound p owlMaxCardinality "1"
private def exampleGraph := atLimit "x" :: base ++ maxOne

#guard clash exampleGraph
#guard clash (exampleGraph ++ exampleGraph.reverse)
#guard clash (atLimit "x" :: base ++ bound p owlCardinality "1")
#guard !clash (atLimit "y" :: base ++ maxOne)
#guard !clash (atLimit "x" :: base ++ bound p owlMaxCardinality "2")
#guard !clash (atLimit "x" :: base ++ bound p owlMinCardinality "2")
#guard !clash (atLimit "x" :: inclusion :: demands ++ maxOne)
#guard !clash (atLimit "x" :: apart :: demands ++ maxOne)

-- Nonmembership in a minimum of two gives a local maximum of one.
#guard clash ([⟨.bnode "x",rdfType,.bnode "neg"⟩,
  ⟨.bnode "neg",owlComplementOf,.bnode "lim"⟩] ++ base ++ bound p owlMinCardinality "2")

-- A successor already has the parent as an inverse neighbour.
private def back : List Triple :=
  [⟨.bnode "x",rdfType,.bnode "C"⟩,⟨.bnode "x",rdfType,.bnode "r"⟩,apart,
   ⟨.bnode "s",rdfsSubClassOf,.bnode "lim"⟩] ++ someEdge "r" "s" p ++
  someEdge "s" "D" q ++ bound q owlMaxCardinality "1"
#guard clash (⟨.iri p,owlInverseOf,.iri q⟩ :: back)
#guard !clash back

end L4Factoidal.OWL.RdfBased.LocalMaximumCheck.Tests

/-
Finite extensions and disjoint growth, including a smaller instance
of the OWL 2 test one=two. The enumeration can repeat a name.
-/
import L4Factoidal.OWL.RdfBased.FiniteGrowthCheck

namespace L4Factoidal.OWL.RdfBased.FiniteGrowthCheck.Tests
open L4Factoidal.RDF RL

private def p : WfIri := ⟨"urn:p",rfl⟩
private def q : WfIri := ⟨"urn:q",rfl⟩
private def inverse (role : WfIri) : Triple :=
  ⟨.iri role,rdfType,.iri owlInverseFunctionalProperty⟩
private def step (x y z : String) (role : WfIri) : List Triple :=
  [⟨.bnode x,rdfsSubClassOf,.bnode z⟩,⟨.bnode z,owlOnProperty,.iri role⟩,
   ⟨.bnode z,owlSomeValuesFrom,.bnode y⟩]
private def twice (a b c x : String) : List Triple :=
  [⟨.bnode a,rdfFirst,.bnode x⟩,⟨.bnode a,rdfRest,.bnode b⟩,
   ⟨.bnode b,rdfFirst,.bnode c⟩,⟨.bnode b,rdfRest,.iri rdfNil⟩]
private def union : List Triple :=
  ⟨.bnode "U",owlUnionOf,.bnode "u"⟩ :: twice "u" "v" "C" "B"
private def enumeration : List Triple :=
  ⟨.bnode "E",owlOneOf,.bnode "s"⟩ :: twice "s" "t" "i" "i"
private def paths : List Triple :=
  [⟨.bnode "A",owlEquivalentClass,.bnode "E"⟩,⟨.bnode "U",rdfsSubClassOf,.bnode "A"⟩] ++
  step "A" "B" "r" p ++ step "B" "C" "s2" q
private def apart : Triple := ⟨.bnode "B",owlDisjointWith,.bnode "C"⟩
private def fixed := [apart,inverse p,inverse q] ++ paths ++ union
private def graph := fixed ++ enumeration

#guard clash graph
#guard clash (graph.reverse ++ graph)
#guard !clash graph.tail
#guard !clash (graph.filter fun t => t != inverse q)
#guard !clash (⟨.iri q,rdfType,.iri owlFunctionalProperty⟩ ::
  graph.filter fun t => t != inverse q)
#guard !clash (graph.filter fun t => t.p != owlEquivalentClass)
#guard !clash (graph.filter fun t => t.s != .bnode "U" || t.p != rdfsSubClassOf)
#guard !clash (graph.filter fun t => t.s != .bnode "t" || t.p != rdfRest)
#guard !clash (⟨.bnode "E",owlOneOf,.iri rdfNil⟩ :: fixed)

end L4Factoidal.OWL.RdfBased.FiniteGrowthCheck.Tests

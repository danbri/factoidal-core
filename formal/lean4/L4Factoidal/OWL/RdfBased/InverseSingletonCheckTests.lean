/-
WebOnt-description-logic-035. These ten triples are a subgraph of
the RDF/XML premise up to the choice of blank labels. The additional
lower bound of three on another property is unnecessary under the
RDF-Based Semantics.
-/
import L4Factoidal.OWL.RdfBased.InverseSingletonCheck

namespace L4Factoidal.OWL.RdfBased.InverseSingletonCheck.Tests
open L4Factoidal.RDF Spec2004 RL

private def q : WfIri := ⟨"http://oiled.man.example.net/test#p",rfl⟩
private def f : WfIri := ⟨"http://oiled.man.example.net/test#invP",rfl⟩
private def x : WfIri := ⟨"http://oiled.man.example.net/test#spy",rfl⟩

private def inv : Triple := ⟨.iri q,owlInverseOf,.iri f⟩
private def allU : Triple := ⟨.iri owlThing,rdfsSubClassOf,.bnode "u"⟩
private def onU : Triple := ⟨.bnode "u",owlOnProperty,.iri q⟩
private def someC : Triple := ⟨.bnode "u",owlSomeValuesFrom,.bnode "c"⟩
private def enum : Triple := ⟨.bnode "c",owlOneOf,.bnode "s"⟩
private def first : Triple := ⟨.bnode "s",rdfFirst,.iri x⟩
private def rest : Triple := ⟨.bnode "s",rdfRest,.iri rdfNil⟩
private def hit : Triple := ⟨.iri x,rdfType,.bnode "v"⟩
private def onV : Triple := ⟨.bnode "v",owlOnProperty,.iri f⟩
private def bound (k : WfIri) (n : String) : Triple :=
  ⟨.bnode "v",k,.literal ⟨⟨n,xsdNonNegativeInteger,none,none⟩,rfl⟩⟩
private def cap := bound owlMaxCardinality "2"
private def body := [inv,allU,onU,someC,enum,first,rest,hit,onV]
private def core := cap :: body

#guard clash core
#guard clash (core.reverse ++ core)
#guard core.all fun t => !clash (core.erase t)
#guard clash (⟨.iri f,owlInverseOf,.iri q⟩ :: core.erase inv)
#guard clash (bound owlMaxCardinality "1000000000000" :: body)
#guard clash (bound owlCardinality "0" :: body)
#guard !clash (bound owlMinCardinality "2" :: body)
#guard !clash (bound owlMaxQualifiedCardinality "2" :: body)
#guard !clash (bound owlMaxCardinality "-2" :: body)
#guard !clash (⟨.bnode "v",owlMaxCardinality,.literal (Literal.string "2")⟩ :: body)

-- Only an actual singleton reading suffices for this argument.
private def loop : Triple := ⟨.bnode "s",rdfRest,.bnode "s"⟩
#guard !clash (loop :: core.erase rest)
#guard clash (loop :: core)
#guard !clash (⟨.iri q,rdfType,.bnode "v"⟩ :: core.erase hit)
#guard !clash (⟨.bnode "u",owlAllValuesFrom,.bnode "c"⟩ :: core.erase someC)
#guard !clash (⟨.bnode "v",owlOnProperty,.iri q⟩ :: core.erase onV)
#guard !clash (⟨.iri x,rdfsSubClassOf,.bnode "u"⟩ :: core.erase allU)
#guard clash (⟨.iri q,q,.literal (Literal.string "absent")⟩ :: core)
#guard !clash (⟨.iri q,q,.tripleTerm (.iri x) f (.iri x)⟩ :: core)

theorem reorder (xs : List Triple) : clash (xs.reverse ++ xs) = clash xs :=
  clash_congr (by simp)

set_option maxHeartbeats 2000000 in
theorem inconsistent_core (o : JointDatatypes.Options) (iri : WfIri → Prop)
    (tag : String → Prop) (r : Reading) (multiple : Bool) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList core) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList core →
      ¬ Rdf2004.Consistent (JointDatatypes.rdf o iri tag r) multiple (· = g) :=
  clash_sound o iri tag r multiple (by decide +kernel)

#print axioms reorder
#print axioms inconsistent_core
end L4Factoidal.OWL.RdfBased.InverseSingletonCheck.Tests

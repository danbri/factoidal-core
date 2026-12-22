/-
WebOnt-description-logic-909, RDF-Based Semantics.
The eight triples below are a subgraph of the RDF/XML premise, up to
renaming blank nodes. This proof uses no functional property assumptions,
multiplication of cardinalities, or Direct Semantics conformance claim.
-/
import L4Factoidal.OWL.RdfBased.InverseMaximumCheck

namespace L4Factoidal.OWL.RdfBased.InverseMaximumCheck.Tests
open L4Factoidal.RDF Spec2004 RL

private def f : WfIri :=
  ⟨"http://www.w3.org/2002/03owlt/description-logic/inconsistent909#f-K-to-1",rfl⟩
private def g : WfIri :=
  ⟨"http://www.w3.org/2002/03owlt/description-logic/inconsistent909#invF-1-to-K",rfl⟩
private def c : WfIri :=
  ⟨"http://www.w3.org/2002/03owlt/description-logic/inconsistent909#only-d",rfl⟩
private def d : WfIri :=
  ⟨"http://www.w3.org/2002/03owlt/description-logic/inconsistent909#d",rfl⟩

private def inv : Triple := ⟨.iri f,owlInverseOf,.iri g⟩
private def range : Triple := ⟨.iri f,rdfsRange,.iri c⟩
private def equiv : Triple := ⟨.iri c,owlEquivalentClass,.bnode "z"⟩
private def onProp : Triple := ⟨.bnode "z",owlOnProperty,.iri g⟩
private def max (t : Term) : Triple := ⟨.bnode "z",owlMaxCardinality,t⟩
private def bound : Triple := max (.literal ⟨⟨"1000000000",xsdInteger,none,none⟩,rfl⟩)
private def enum : Triple := ⟨.iri c,owlOneOf,.bnode "s"⟩
private def first : Triple := ⟨.bnode "s",rdfFirst,.iri d⟩
private def rest : Triple := ⟨.bnode "s",rdfRest,.iri rdfNil⟩

def core : List Triple := [inv,range,equiv,onProp,bound,enum,first,rest]

#guard clash core
#guard clash (core.reverse ++ core)
#guard core.all fun t => !clash (core.erase t)
#guard clash [⟨.iri g,owlInverseOf,.iri f⟩,range,⟨.bnode "z",owlEquivalentClass,.iri c⟩,
  onProp,bound,enum,first,rest]

-- The head may have a finite reading of any length, including zero.
#guard clash [inv,range,equiv,onProp,bound,⟨.iri c,owlOneOf,.iri rdfNil⟩]
#guard clash [inv,range,equiv,onProp,bound,enum,first,⟨.bnode "s",rdfRest,.bnode "t"⟩,
  ⟨.bnode "t",rdfFirst,.literal (Literal.string "d")⟩,⟨.bnode "t",rdfRest,.iri rdfNil⟩]
#guard !clash [inv,range,equiv,onProp,bound,enum,first,⟨.bnode "s",rdfRest,.bnode "s"⟩]
#guard !clash [inv,range,equiv,onProp,bound,enum,first,⟨.bnode "t",rdfRest,.iri rdfNil⟩]

-- Match the numeric value exactly. A string or fraction supplies no maximum.
private def withBound (t : Term) := [inv,range,equiv,onProp,max t,enum,first,rest]
#guard clash (withBound (.literal ⟨⟨"-0",xsdInteger,none,none⟩,rfl⟩))
#guard clash (withBound (.literal ⟨⟨"+001.0",xsdDecimal,none,none⟩,rfl⟩))
#guard !clash (withBound (.literal ⟨⟨"-1",xsdInteger,none,none⟩,rfl⟩))
#guard !clash (withBound (.literal ⟨⟨"1.5",xsdDecimal,none,none⟩,rfl⟩))
#guard !clash (withBound (.literal (Literal.string "1000000000")))

-- An exact positive cardinality is not satisfied by zero successors.
#guard !clash [inv,range,equiv,onProp,⟨.bnode "z",owlCardinality,bound.o⟩,enum,first,rest]

-- Keep the same property and restriction node throughout.
#guard !clash [inv,range,equiv,⟨.bnode "z",owlOnProperty,.iri f⟩,bound,enum,first,rest]
#guard !clash [inv,range,equiv,⟨.bnode "other",owlOnProperty,.iri g⟩,bound,enum,first,rest]
#guard !clash (⟨.iri f,g,.tripleTerm (.iri f) g (.iri c)⟩ :: core)

/-- The extracted fragment suffices in every projectable graph containing
it. Additional statements need not have a unique RDF 2004 reading. -/
theorem inconsistent_core (o : JointDatatypes.Options) (iri : WfIri → Prop)
    (tag : String → Prop) (r : Reading) (multiple : Bool)
    (graph : Graph2004) (pg : graph.Projectable)
    (included : ∀ t ∈ core, t ∈ graph.project pg) :
    ¬ Rdf2004.Consistent (JointDatatypes.rdf o iri tag r) multiple (· = graph) := by
  intro consistent
  obtain ⟨v,i,l,p,embed,sem,cover,α,sat⟩ := Rdf2004.consistent_singleton.mp consistent
  have link {s a : Subject} {q : WfIri} (hit : (⟨s,q,a.toTerm⟩ : Triple) ∈ graph.project pg) :
      i.iext (i.iIri q) (denotSubject i α s) (denotSubject i α a) := by
    obtain ⟨obj,ok,eq,edge⟩ := ProjectedSequence.edge sat hit
    rw [ProjectedSequence.resource (s := a) eq] at edge
    exact edge
  simp only [core,List.forall_mem_cons] at included
  obtain ⟨hinv,hrange,hequiv,hprop,hmax,henum,hfirst,hrest,_⟩ := included
  have value : i.iext (i.iIri owlMaxCardinality) (α "z") (p.numbers.value 1000000000) := by
    obtain ⟨⟨s,q,obj⟩,ht,eq⟩ := Graph2004.mem_project_iff.mp hmax
    have ⟨es,ep,eo⟩ := Triple.mk.inj eq
    have number : MaximumNumerals.checkTerm bound.o 1000000000 = true := by decide +kernel
    change i.iext (i.iIri owlMaxCardinality) (denotSubject i α (.bnode "z")) _
    rw [← es,← ep,← MaximumNumerals.term (a := α) sem (cover _ ht).2.2 eo number]
    exact (sat _ ht).2
  exact InverseMaximum.singleton sem.tables
    (link (a := .iri g) hinv) (link (a := .iri c) hrange)
    (link (a := .bnode "z") hequiv) (link (a := .iri g) hprop) value
    (link (a := .bnode "s") henum) (link (a := .iri d) hfirst)
    (link (a := .iri rdfNil) hrest)

#print axioms inconsistent_core
end L4Factoidal.OWL.RdfBased.InverseMaximumCheck.Tests

/-
WebOnt-allValuesFrom-002, Approved OWL 2 RDF-Based negative entailment.
The ten and seven statements below are finite presentations of the
RDF 2004 graphs used by the universal criterion. The two presentations
can reuse the label of the ontology declaration independently.
-/
import L4Factoidal.OWL.RdfBased.AllValuesCounter
import L4Factoidal.OWL.RdfBased.UniversalSuccessorTests

namespace L4Factoidal.OWL.RdfBased.AllValuesCounter.Tests
open L4Factoidal.RDF Spec2004 RL SharedRestrictionCheck
open UniversalSuccessor.AllValuesFrom002
open VocabularyTables (owlOntology)

private def restrictions (kind : WfIri) : List Triple :=
  [⟨.bnode m.header,rdfType,.iri owlOntology⟩,
   ⟨.iri q,rdfType,.iri owlObjectProperty⟩,
   ⟨.iri c,rdfType,.iri owlClass⟩,
   ⟨.iri x,rdfType,.iri owlThing⟩,
   ⟨.iri r,rdfType,.iri owlClass⟩,
   ⟨.iri r,rdfsSubClassOf,.bnode m.node⟩,
   ⟨.bnode m.node,rdfType,.iri owlRestriction⟩,
   ⟨.bnode m.node,owlOnProperty,.iri q⟩,
   ⟨.bnode m.node,kind,.iri c⟩,
   ⟨.iri x,rdfType,.iri r⟩]

private def xs := restrictions owlAllValuesFrom

private def ys : List Triple :=
  [⟨.bnode n.header,rdfType,.iri owlOntology⟩,
   ⟨.iri q,rdfType,.iri owlObjectProperty⟩,
   ⟨.iri c,rdfType,.iri owlClass⟩,
   ⟨.iri x,rdfType,.iri owlThing⟩,
   ⟨.iri x,q,.bnode n.node⟩,
   ⟨.bnode n.node,rdfType,.iri c⟩,
   ⟨.bnode n.node,rdfType,.iri owlThing⟩]

#guard check xs ys
#guard check (xs.reverse ++ xs) (ys.reverse ++ ys)
#guard check xs [⟨.iri x,q,.bnode m.node⟩]
#guard check xs [⟨.iri x,q,.iri x⟩]
#guard !check (restrictions owlSomeValuesFrom) ys
#guard !check (⟨.iri x,q,.bnode "witness"⟩ :: xs) ys
#guard !check (⟨.iri x,q,.iri x⟩ :: xs) ys
#guard !check xs [⟨.iri x,rdfType,.iri owlThing⟩]
#guard !check xs [⟨.iri x,⟨"urn:other",rfl⟩,.iri x⟩]
#guard !check xs (⟨.iri x,rdfType,.iri owlNothing⟩ :: ys)
#guard !check xs (⟨.iri x,q,.literal (Literal.string "v")⟩ :: ys)
#guard !check xs (⟨.iri ⟨"urn:bad space",rfl⟩,q,.iri x⟩ :: ys)
#guard !check xs []
#guard !check [] ys

/-- Invariant.
Says: a projected iri object came from the corresponding RDF 2004 object.
Does not say: the same injectivity holds for projected strings. -/
private theorem liftIri (t : Statement) (s : Subject) (p : WfIri) (u : WfIri) :
    (∃ ok : t.o.Projectable, t.project ok = ⟨s,p,.iri u⟩) ↔ t = ⟨s,p,.iri u⟩ := by
  constructor
  · rintro ⟨ok,eq⟩
    obtain ⟨a,z,o⟩ := t
    have obj := congrArg Triple.o eq
    change o.project ok = .iri u at obj
    cases o with
    | iri w =>
      change (⟨a,z,.iri w⟩ : Triple) = ⟨s,p,.iri u⟩ at eq
      cases eq
      rfl
    | bnode | typed => contradiction
    | plain v => obtain ⟨_,_ | _⟩ := v <;> contradiction
  · rintro rfl
    exact ⟨trivial,rfl⟩

/-- Invariant.
Says: a projected bnode object came from the corresponding RDF 2004 object.
Does not say: the same injectivity holds for projected strings. -/
private theorem liftBlank (t : Statement) (s : Subject) (p : WfIri) (u : BNodeId) :
    (∃ ok : t.o.Projectable, t.project ok = ⟨s,p,.bnode u⟩) ↔ t = ⟨s,p,.bnode u⟩ := by
  constructor
  · rintro ⟨ok,eq⟩
    obtain ⟨a,z,o⟩ := t
    have obj := congrArg Triple.o eq
    change o.project ok = .bnode u at obj
    cases o with
    | bnode w =>
      change (⟨a,z,.bnode w⟩ : Triple) = ⟨s,p,.bnode u⟩ at eq
      cases eq
      rfl
    | iri | typed => contradiction
    | plain v => obtain ⟨_,_ | _⟩ := v <;> contradiction
  · rintro rfl
    exact ⟨trivial,rfl⟩

/-- Invariant.
Says: the checker sees precisely the premise used in the criterion.
Does not say: an arbitrary RDF/XML document has been parsed correctly. -/
private theorem input : graph2004 xs (by decide +kernel) = source := by
  apply Graph2004.ext
  intro t
  simp only [graph2004,xs,restrictions,List.mem_cons,List.not_mem_nil,or_false,
    exists_or,liftIri,liftBlank,source,UniversalSuccessor.premise]

/-- Invariant.
Says: the non-conclusion uses the same successor blank in all three statements.
Does not say: that blank must denote a name in the premise. -/
private theorem output : graph2004 ys (by decide +kernel) = goal := by
  apply Graph2004.ext
  intro t
  simp only [graph2004,ys,List.mem_cons,List.not_mem_nil,or_false,
    exists_or,liftIri,liftBlank,goal,UniversalSuccessor.conclusion,Graph2004.union,
    OntologyHeader.anonymous,Graph2004.singleton,UniversalSuccessor.body]

/-- Bridge, OWL 2 Conformance §3.1.2.2.
Says: this premise does not entail the goal, which has its own model.
Does not say: the premise forces the property to be empty. -/
theorem case002 {o : JointDatatypes.Options} (xml : Model.Expanded.XmlPair o)
    (tag : String → Prop) (reading : Reading) (multiple : Bool) :
    let d := JointDatatypes.rdf o AliasJoint.admitted tag reading
    (¬ Rdf2004.Entails d multiple (· = source) (· = goal)) ∧
      Rdf2004.Consistent d multiple (· = goal) := by
  have ok : check xs ys = true := by decide +kernel
  have h := negative xml tag reading multiple (by decide +kernel) (by decide +kernel) ok
  rw [input,output] at h
  exact h

#print axioms liftIri
#print axioms liftBlank
#print axioms input
#print axioms output
#print axioms case002
end L4Factoidal.OWL.RdfBased.AllValuesCounter.Tests

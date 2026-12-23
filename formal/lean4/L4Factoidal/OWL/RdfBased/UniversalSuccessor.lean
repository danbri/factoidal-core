/-
OWL 2 RDF-Based Semantics (2012), Definitions 4.2–4.5, Tables 5.2,
5.6 and 5.8.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/
RDF Semantics (2004), §§1.4–1.5.
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/

A subclass assertion makes a named individual an instance of a
restriction. The universal restriction controls the type of any
successor. The existential restriction supplies a successor too.
-/
import L4Factoidal.OWL.RdfBased.OntologyHeader

namespace L4Factoidal.OWL.RdfBased.UniversalSuccessor
open L4Factoidal.RDF Spec2004 RL
open VocabularyTables (owlOntology)

/-- The restriction or successor is a separate blank node from the
ontology declaration. Their denotations may still coincide. -/
structure Labels where
  header : BNodeId
  node : BNodeId
  fresh : node ≠ header

variable (m n : Labels) (r q c x : WfIri)

/-- The quantifier is the predicate of the statement with object c. -/
def premise (kind : WfIri) : Graph2004 := fun t =>
  t = ⟨.bnode m.header,rdfType,.iri owlOntology⟩ ∨
  t = ⟨.iri q,rdfType,.iri owlObjectProperty⟩ ∨
  t = ⟨.iri c,rdfType,.iri owlClass⟩ ∨
  t = ⟨.iri x,rdfType,.iri owlThing⟩ ∨
  t = ⟨.iri r,rdfType,.iri owlClass⟩ ∨
  t = ⟨.iri r,rdfsSubClassOf,.bnode m.node⟩ ∨
  t = ⟨.bnode m.node,rdfType,.iri owlRestriction⟩ ∨
  t = ⟨.bnode m.node,owlOnProperty,.iri q⟩ ∨
  t = ⟨.bnode m.node,kind,.iri c⟩ ∨
  t = ⟨.iri x,rdfType,.iri r⟩

/-- Both type assertions concern the very same successor. -/
def body : Graph2004 := fun t =>
  t = ⟨.iri q,rdfType,.iri owlObjectProperty⟩ ∨
  t = ⟨.iri c,rdfType,.iri owlClass⟩ ∨
  t = ⟨.iri x,rdfType,.iri owlThing⟩ ∨
  t = ⟨.iri x,q,.bnode n.node⟩ ∨
  t = ⟨.bnode n.node,rdfType,.iri c⟩ ∨
  t = ⟨.bnode n.node,rdfType,.iri owlThing⟩

def conclusion : Graph2004 :=
  (OntologyHeader.anonymous n.header).union (body n q c x)

variable {A : Type} {D : Rdf2004.Specification A} {multiple : Bool}
    {v : Vocabulary} {i : RDF.Interp} {l : Assignment i} {p : Parameters i}
    {e : A → i.idom} {kind : WfIri}

/-- Interpretation lemma.
Says: the individual belongs to the restriction bearing both property and filler.
Does not say: the restriction node is uniquely determined. -/
theorem restriction (sem : Rdf2004.Interpretation D multiple v l p e)
    (sat : Spec2004.Satisfies v l (premise m r q c x kind)) :
    ∃ z, icext i (i.iIri x) z ∧ i.iext (i.iIri kind) z (i.iIri c) ∧
      i.iext (i.iIri owlOnProperty) z (i.iIri q) := by
  obtain ⟨_,a,h⟩ := sat
  simp only [premise,or_imp,forall_and,forall_eq] at h
  obtain ⟨_,_,_,_,_,sub,_,prop,filler,member⟩ := h
  have inc := ((sem.tables.relations.subClassOf (i.iIri r) (a m.node)).mp sub.2).2.2
  exact ⟨a m.node,inc _ member.2,filler.2,prop.2⟩

/-- Interpretation criterion.
Says: in a premise model the whole conclusion asks for one successor in c.
Does not say: its blank node needs a name in the vocabulary. -/
theorem typed_iff (sem : Rdf2004.Interpretation D multiple v l p e)
    (sat : Spec2004.Satisfies v l (premise m r q c x kind)) :
    Spec2004.Satisfies v l (conclusion n q c x) ↔
      ∃ y, i.iext (i.iIri q) (i.iIri x) y ∧ icext i y (i.iIri c) := by
  have fresh : ¬ (body n q c x).Uses n.header := by
    rintro ⟨t,mem,use⟩
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Statement.Uses,n.fresh] at use
  refine (OntologyHeader.adjoin_iff sem fresh).trans ?_
  constructor
  · rintro ⟨_,_,b,h⟩
    simp only [body,or_imp,forall_and,forall_eq] at h
    obtain ⟨_,_,_,edge,member,_⟩ := h
    exact ⟨b n.node,edge.2,member.2⟩
  · rintro ⟨y,edge,member⟩
    obtain ⟨cov,a,h⟩ := sat
    simp only [Vocabulary.Covers,premise,or_imp,forall_and,forall_eq] at cov h
    obtain ⟨_,cq,cc,cx,_⟩ := cov
    obtain ⟨header,hq,hc,hx,_⟩ := h
    refine ⟨⟨a m.header,header.2⟩,?_,fun _ => y,?_⟩
    · rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact cq
      · exact cc
      · exact cx
      · exact ⟨cx.1,cq.1,trivial⟩
      · exact ⟨trivial,cx.2.1,cc.1⟩
      · exact ⟨trivial,cx.2⟩
    · rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact hq
      · exact hc
      · exact hx
      · exact ⟨sem.rdf.properties _ _ _ edge,edge⟩
      · exact ⟨hx.1,member⟩
      · exact ⟨hx.1,sem.tables.vocabulary.classes.thing.2 y⟩

/-- Interpretation criterion.
Says: under the universal restriction any successor suffices for the conclusion.
Does not say: a successor exists. -/
theorem witness_iff (sem : Rdf2004.Interpretation D multiple v l p e)
    (sat : Spec2004.Satisfies v l (premise m r q c x owlAllValuesFrom)) :
    Spec2004.Satisfies v l (conclusion n q c x) ↔
      ∃ y, i.iext (i.iIri q) (i.iIri x) y := by
  obtain ⟨z,member,allC,onQ⟩ := restriction m r q c x sem sat
  have every := (sem.tables.restrictions.allValues z _ _ allC onQ _).mp member
  refine (typed_iff m n r q c x sem sat).trans ?_
  exact ⟨fun ⟨y,edge,_⟩ => ⟨y,edge⟩,fun ⟨y,edge⟩ => ⟨y,edge,every y edge⟩⟩

/-- Entailment criterion.
Says: all premise models must supply a successor of the named individual.
Does not say: a premise model without one has been exhibited. -/
theorem entails_iff :
    Rdf2004.Entails D multiple (· = premise m r q c x owlAllValuesFrom)
      (· = conclusion n q c x) ↔
      ∀ v (i : RDF.Interp) (l : Assignment i) p e,
        Rdf2004.Satisfies D multiple v l p e (premise m r q c x owlAllValuesFrom) →
          ∃ y, i.iext (i.iIri q) (i.iIri x) y := by
  constructor
  · rintro ent v i l p e ⟨sem,sat⟩
    exact (witness_iff m n r q c x sem sat).mp
      (ent v i l p e sem (by rintro _ rfl; exact sat) _ rfl)
  · rintro all v i l p e sem sat _ rfl
    exact (witness_iff m n r q c x sem (sat _ rfl)).mpr
      (all v i l p e ⟨sem,sat _ rfl⟩)

/-- Semantic consequence.
Says: replacing the universal restriction by an existential one entails the goal.
Does not say: the witness is a named resource. -/
theorem some_entails :
    Rdf2004.Entails D multiple (· = premise m r q c x owlSomeValuesFrom)
      (· = conclusion n q c x) := by
  rintro v i l p e sem sat _ rfl
  obtain ⟨z,member,someC,onQ⟩ := restriction m r q c x sem (sat _ rfl)
  exact (typed_iff m n r q c x sem (sat _ rfl)).mpr
    ((sem.tables.restrictions.someValues z _ _ someC onQ _).mp member)

#print axioms restriction
#print axioms typed_iff
#print axioms witness_iff
#print axioms entails_iff
#print axioms some_entails
end L4Factoidal.OWL.RdfBased.UniversalSuccessor

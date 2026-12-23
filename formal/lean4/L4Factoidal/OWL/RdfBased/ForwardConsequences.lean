/-
OWL 2 Mapping to RDF Graphs §2.1 Table 1 and RDF-Based Semantics
Tables 5.4, 5.6, 5.8 and 5.13 (second editions).
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The statements below hold for every choice of fresh blank nodes. They
use one interpretation and one assignment for the entire graph. No
unique name assumption or optional comprehension condition is needed.
-/
import L4Factoidal.OWL.MappingForwardData
import L4Factoidal.OWL.RdfBased.Rdf2004

namespace L4Factoidal.OWL.RdfBased.Forward
open L4Factoidal.RDF Spec2004 RL Mapping.ForwardData

variable {A : Type} {D : Rdf2004.Specification A} {multiple : Bool}
  {v : Vocabulary} {i : RDF.Interp} {l : Assignment i} {p : Parameters i}
  {e : A → i.idom} {d : Document} {g : Graph2004} {q x c a b : WfIri}
  {s t : Typed}

/-- The generated statements have vocabulary coverage and truth under
a common assignment, also for nested class expressions. -/
def Realises (d : Document) (v : Vocabulary) (l : Assignment i) : Prop :=
  ∃ f : BnodeAssignment i.idom, ∀ k, Has d k →
    ∃ z, ∀ u, triples z k u → v.CoversStatement u ∧ Holds l f u

/-- Mapping consequence.
Says: One assignment satisfies every generated row with vocabulary coverage.
Does not say: Each axiom may choose its own assignment. -/
theorem realise (m : Maps d g) (h : Satisfies v l g) : Realises d v l := by
  obtain ⟨cover,f,sat⟩ := h
  refine ⟨f,fun k hk => ?_⟩
  obtain ⟨z,sub⟩ := image m hk
  exact ⟨z,fun u hu => ⟨cover u (sub _ hu),sat u (sub _ hu)⟩⟩

variable (sem : Rdf2004.Interpretation D multiple v l p e) (h : Realises d v l)
include sem h

/-- Necessary edge.
Says: A direct data assertion and membership in a has-value restriction both
require the edge.
Does not say: The RDF 2004 object can be replaced by another lexical
spelling. -/
theorem link (edge : Link d q x t) :
    v.typed t ∧ i.iext (i.iIri q) (i.iIri x) (l.typed t) := by
  obtain ⟨f,all⟩ := h
  rcases edge with edge | edge
  · obtain ⟨_,ok⟩ := all _ edge
    have hit := ok ⟨.iri x,q,.typed t⟩ rfl
    exact ⟨hit.1.2.2,hit.2.2⟩
  · obtain ⟨z,ok⟩ := all _ edge
    have mem := (ok ⟨.iri x,rdfType,.bnode z⟩ (.inl rfl)).2.2
    have onP := (ok ⟨.bnode z,owlOnProperty,.iri q⟩ (.inr (.inr (.inl rfl)))).2.2
    have val := ok ⟨.bnode z,owlHasValue,.typed t⟩ (.inr (.inr (.inr rfl)))
    exact ⟨val.1.2.2,(sem.tables.restrictions.hasValue (f z) (l.typed t) (i.iIri q)
      val.2.2 onP (i.iIri x)).mp mem⟩

/-- Functionality.
Says: Two targets of the same functional property from one individual have
equal denotations.
Does not say: The literal terms coincide. -/
theorem functional (func : Has d (.functional q))
    (left : Link d q x s) (right : Link d q x t) :
    v.typed s ∧ v.typed t ∧ l.typed s = l.typed t := by
  obtain ⟨cs,ls⟩ := link sem h left
  obtain ⟨ct,rt⟩ := link sem h right
  obtain ⟨_,all⟩ := h
  obtain ⟨_,ok⟩ := all _ func
  have typ := (ok ⟨.iri q,rdfType,.iri owlFunctionalProperty⟩ rfl).2.2
  exact ⟨cs,ct,((sem.tables.properties.functional (i.iIri q)).mp typ).2 _ _ _ ls rt⟩

/-- Range inclusion.
Says: A declared range contains the asserted value.
Does not say: The literal must use the range IRI as its datatype. -/
theorem range (rng : Has d (.range q a)) (val : Link d q x t) :
    v.typed t ∧ icext i (l.typed t) (i.iIri a) := by
  obtain ⟨ct,edge⟩ := link sem h val
  obtain ⟨_,all⟩ := h
  obtain ⟨_,ok⟩ := all _ rng
  have hit := (ok ⟨.iri q,rdfsRange,.iri a⟩ rfl).2.2
  exact ⟨ct,((sem.tables.relations.range (i.iIri q) (i.iIri a)).mp hit).2.2 _ _ edge⟩

/-- Contradiction.
Says: The property edge supplies membership at the second occurrence of the
restriction, contrary to the complement.
Does not say: The two anonymous restriction nodes must be identical. -/
theorem excluded (val : Link d q x t) (sub : Has d (.valueSub q c t))
    (neg : Has d (.outside x c)) : False := by
  have edge := (link sem h val).2
  obtain ⟨f,all⟩ := h
  obtain ⟨u,left⟩ := all _ sub
  obtain ⟨w,right⟩ := all _ neg
  have incl := (left ⟨.bnode u,rdfsSubClassOf,.iri c⟩ (.inl rfl)).2.2
  have onP := (left ⟨.bnode u,owlOnProperty,.iri q⟩ (.inr (.inr (.inl rfl)))).2.2
  have hv := (left ⟨.bnode u,owlHasValue,.typed t⟩ (.inr (.inr (.inr rfl)))).2.2
  have mem := (sem.tables.restrictions.hasValue (f u) (l.typed t) (i.iIri q)
    hv onP (i.iIri x)).mpr edge
  have pos := ((sem.tables.relations.subClassOf (f u) (i.iIri c)).mp incl).2.2 _ mem
  have outside := (right ⟨.iri x,rdfType,.bnode w⟩ (.inl rfl)).2.2
  have compl := (right ⟨.bnode w,owlComplementOf,.iri c⟩ (.inr (.inr rfl))).2.2
  exact (((sem.tables.boolean.complementOf (f w) (i.iIri c)).mp compl).2.2
    (i.iIri x)).mp outside pos

/-- Existence.
Says: A witness required by the existential also meets the universal
restriction.
Does not say: The universal alone requires an edge. -/
theorem common (mem : Has d (.member x c)) (existence : Has d (.someData c q a))
    (universal : Has d (.allData c q b)) :
    ∃ y, icext i y (i.iIri a) ∧ icext i y (i.iIri b) := by
  obtain ⟨f,all⟩ := h
  obtain ⟨_,fact⟩ := all _ mem
  obtain ⟨u,left⟩ := all _ existence
  obtain ⟨w,right⟩ := all _ universal
  have member : icext i (i.iIri x) (i.iIri c) := (fact ⟨.iri x,rdfType,.iri c⟩ rfl).2.2
  have ls := (left ⟨.iri c,rdfsSubClassOf,.bnode u⟩ (.inl rfl)).2.2
  have lp := (left ⟨.bnode u,owlOnProperty,.iri q⟩ (.inr (.inr (.inl rfl)))).2.2
  have lv := (left ⟨.bnode u,owlSomeValuesFrom,.iri a⟩ (.inr (.inr (.inr rfl)))).2.2
  have sub := ((sem.tables.relations.subClassOf (i.iIri c) (f u)).mp ls).2.2 _ member
  obtain ⟨y,edge,hit⟩ := (sem.tables.restrictions.someValues (f u) (i.iIri a)
    (i.iIri q) lv lp (i.iIri x)).mp sub
  have rs := (right ⟨.iri c,rdfsSubClassOf,.bnode w⟩ (.inl rfl)).2.2
  have rp := (right ⟨.bnode w,owlOnProperty,.iri q⟩ (.inr (.inr (.inl rfl)))).2.2
  have rv := (right ⟨.bnode w,owlAllValuesFrom,.iri b⟩ (.inr (.inr (.inr rfl)))).2.2
  have sup := ((sem.tables.relations.subClassOf (i.iIri c) (f w)).mp rs).2.2 _ member
  exact ⟨y,hit,(sem.tables.restrictions.allValues (f w) (i.iIri b) (i.iIri q)
    rv rp (i.iIri x)).mp sup y edge⟩

#print axioms realise
#print axioms link
#print axioms functional
#print axioms range
#print axioms excluded
#print axioms common
end L4Factoidal.OWL.RdfBased.Forward

/-
OWL 2 RDF-Based Semantics (2012), Tables 5.4, 5.6, 5.8 and 5.9.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The same target must meet all applicable restrictions. In particular
the existential property may be a subproperty of the universal one.
There is no distinct-names assumption, choice of model or finite
graph representation in these laws.
-/
import L4Factoidal.OWL.RdfBased.SemanticTables

namespace L4Factoidal.OWL.RdfBased.IntersectionRestrictions
open L4Factoidal.RDF RL

variable {i : RDF.Interp} {params : Parameters i} (h : SemanticTables i params)
    {z s u v p q a b x : i.idom} {cs : List i.idom}

include h

/-- One witness for the whole collection.
Says: For each existential operand, a single successor meets every
universal operand whose property contains that edge. This holds for
every sequence reading of the head.
Does not say: two existential operands must use the same successor. -/
theorem witness (meet : i.iext (i.iIri owlIntersectionOf) z s) (seq : SeqIs i s cs)
    (hv : v ∈ cs) (onV : i.iext (i.iIri owlOnProperty) v q)
    (someV : i.iext (i.iIri owlSomeValuesFrom) v b) (member : icext i x z) :
    ∃ y, i.iext q x y ∧ icext i y b ∧
      ∀ u ∈ cs, ∀ p a, i.iext (i.iIri owlOnProperty) u p →
        i.iext (i.iIri owlAllValuesFrom) u a → i.iext p x y → icext i y a := by
  have each := (((h.boolean.intersectionOf _ _ _ seq).mp meet).2.2 x).mp member
  obtain ⟨y,edge,hit⟩ := (h.restrictions.someValues _ _ _ someV onV x).mp (each v hv)
  exact ⟨y,edge,hit,fun u hu _ _ onU allU =>
    (h.restrictions.allValues _ _ _ allU onU x).mp (each u hu) y⟩

/-- An intersection containing the two indicated restrictions.
The list can have other members. Either the restriction nodes or
the properties may denote the same resource. -/
structure Pair (i : RDF.Interp) (z s : i.idom) (cs : List i.idom)
    (u v p q a b : i.idom) : Prop where
  meet : i.iext (i.iIri owlIntersectionOf) z s
  seq : SeqIs i s cs
  left : u ∈ cs
  right : v ∈ cs
  onU : i.iext (i.iIri owlOnProperty) u p
  allU : i.iext (i.iIri owlAllValuesFrom) u a
  onV : i.iext (i.iIri owlOnProperty) v q
  someV : i.iext (i.iIri owlSomeValuesFrom) v b

variable (d : Pair i z s cs u v p q a b)
include d

/-- Exact extension.
Says: If these two operands exhaust a reading, their conditions
characterise membership even with repetitions or either order.
Does not say: a universal restriction by itself forces a successor. -/
theorem extension (only : ∀ c ∈ cs, c = u ∨ c = v) (x : i.idom) :
    icext i x z ↔ (∀ y, i.iext p x y → icext i y a) ∧
      ∃ y, i.iext q x y ∧ icext i y b := by
  rw [← h.restrictions.allValues _ _ _ d.allU d.onU,
    ← h.restrictions.someValues _ _ _ d.someV d.onV,
    ((h.boolean.intersectionOf _ _ _ d.seq).mp d.meet).2.2 x]
  constructor
  · exact fun each => ⟨each u d.left,each v d.right⟩
  · rintro ⟨hu,hv⟩ c hc
    rcases only c hc with rfl | rfl <;> assumption

theorem common (member : icext i x z) (sub : ∀ y, i.iext q x y → i.iext p x y) :
    ∃ y, i.iext q x y ∧ icext i y a ∧ icext i y b := by
  obtain ⟨y,edge,hit,all⟩ := witness h d.meet d.seq d.right d.onV d.someV member
  exact ⟨y,edge,all u d.left p a d.onU d.allU (sub y edge),hit⟩

/-- Separation.
Says: Disjoint fillers in an inhabited intersection force an edge of
the existential property outside the universal one, and hence force
the two property denotations to differ.
Does not say: the full property extensions must be disjoint. -/
theorem separate (member : icext i x z) (apart : i.iext (i.iIri owlDisjointWith) a b) :
    (∃ y, i.iext q x y ∧ ¬ i.iext p x y) ∧ i.iext (i.iIri owlDifferentFrom) q p ∧
      ¬ i.iext (i.iIri rdfsSubPropertyOf) q p := by
  obtain ⟨y,edge,hit,all⟩ := witness h d.meet d.seq d.right d.onV d.someV member
  have miss : ¬ i.iext p x y := fun e =>
    ((h.relations.disjointWith _ _).mp apart).2.2 y (all u d.left p a d.onU d.allU e) hit
  refine ⟨⟨y,edge,miss⟩,(h.relations.differentFrom _ _).mpr ?_,?_⟩
  · exact fun eq => miss (eq ▸ edge)
  · exact fun sub => miss (((h.relations.subPropertyOf _ _).mp sub).2.2 _ _ edge)

/-- The intersection is equivalent to the empty class if the
existential property is included in the universal one and the fillers
are disjoint. Equality of the properties is a special case. -/
theorem empty (apart : i.iext (i.iIri owlDisjointWith) a b)
    (sub : ∀ x y, i.iext q x y → i.iext p x y) :
    i.iext (i.iIri owlEquivalentClass) z (i.iIri owlNothing) := by
  have bot := h.vocabulary.classes.nothing
  refine (h.relations.equivalentClass _ _).mpr
    ⟨((h.boolean.intersectionOf _ _ _ d.seq).mp d.meet).1,bot.1,fun x => iff_of_false ?_ (bot.2 x)⟩
  intro hx
  obtain ⟨y,edge,miss⟩ := (separate h d hx apart).1
  exact miss (sub x y edge)

#print axioms witness
#print axioms extension
#print axioms common
#print axioms separate
#print axioms empty
end L4Factoidal.OWL.RdfBased.IntersectionRestrictions

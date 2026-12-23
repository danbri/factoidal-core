/-
OWL 2 RDF-Based Semantics (2012), Tables 5.3, 5.4, 5.6, 5.8 and 5.9.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The lower bounds count distinct resources, including unnamed ones.
All hypotheses below concern an arbitrary interpretation. In particular
the additive law requires the list and the restrictions to exist.
-/
import L4Factoidal.OWL.RdfBased.SemanticTables
import L4Factoidal.OWL.DirectDisjointBounds

namespace L4Factoidal.OWL.RdfBased.MinimumLaws
open L4Factoidal.RDF RL RestrictionTables

variable {i : RDF.Interp}

/-- The nonnegative integer value space supplies arbitrarily many
distinct resources, even when the ontology mentions no numerals. -/
theorem universal (ns : NonnegativeValues i) {r : i.idom}
    (all : ∀ x y, i.iext r x y) (x : i.idom) (n : Nat) :
    Bound.minimum.holds n (i.iext r x) :=
  ⟨fun j => ns.value j.val,fun _ _ e => Fin.ext (ns.distinct e),fun _ => all _ _⟩

variable {params : Parameters i} (h : SemanticTables i params)
    {r z p q a b u v w s : i.idom} {n m : Nat}
include h

theorem top (onR : i.iext (i.iIri owlOnProperty) w (i.iIri VocabularyTables.owlTopObjectProperty))
    (minR : i.iext (i.iIri owlMinCardinality) w (params.numbers.value n)) (x : i.idom) :
    icext i x w :=
  (h.restrictions.cardinality .minimum w n _ minR onR x).mpr
    (universal params.numbers h.vocabulary.properties.topObjectProperty.2 x n)

/-- If both restrictions are present, minimum one and an existential
restriction to owl:Thing have equal class extensions. Equivalence
does not license replacing a constructor in a profile grammar. -/
theorem one_equivalent_some
    (onU : i.iext (i.iIri owlOnProperty) u r)
    (onV : i.iext (i.iIri owlOnProperty) v r)
    (one : i.iext (i.iIri owlMinCardinality) u (params.numbers.value 1))
    (someEdge : i.iext (i.iIri owlSomeValuesFrom) v (i.iIri owlThing)) :
    i.iext (i.iIri owlEquivalentClass) u v := by
  have typed (c : i.idom) (edge : i.iext (i.iIri owlOnProperty) c r) :=
    h.vocabulary.classes.restriction.2 c (h.vocabulary.properties.onProperty.2 c r edge).1
  refine (h.relations.equivalentClass u v).mpr ⟨typed u onU,typed v onV,?_⟩
  intro x
  rw [h.restrictions.cardinality .minimum u 1 r one onU,minimum_one,
    h.restrictions.someValues v _ r someEdge onV]
  exact exists_congr fun y => (and_iff_left (h.vocabulary.classes.thing.2 y)).symm

/-- Witnesses for the two minima cannot overlap when the ranges
are disjoint. Both sets of witnesses are successors under r.
The statement does not assert comprehension of class expressions. -/
theorem add_of_disjoint
    (subP : i.iext (i.iIri rdfsSubPropertyOf) p r)
    (subQ : i.iext (i.iIri rdfsSubPropertyOf) q r)
    (rangeP : i.iext (i.iIri rdfsRange) p a)
    (rangeQ : i.iext (i.iIri rdfsRange) q b)
    (apart : i.iext (i.iIri owlDisjointWith) a b)
    (onP : i.iext (i.iIri owlOnProperty) u p)
    (onQ : i.iext (i.iIri owlOnProperty) v q)
    (onR : i.iext (i.iIri owlOnProperty) w r)
    (minP : i.iext (i.iIri owlMinCardinality) u (params.numbers.value n))
    (minQ : i.iext (i.iIri owlMinCardinality) v (params.numbers.value m))
    (minR : i.iext (i.iIri owlMinCardinality) w (params.numbers.value (n + m)))
    (seq : SeqIs i s [u,v]) (both : i.iext (i.iIri owlIntersectionOf) z s) :
    i.iext (i.iIri rdfsSubClassOf) z w := by
  have ⟨c,_,meet⟩ := (h.boolean.intersectionOf _ _ _ seq).mp both
  have d := h.vocabulary.classes.restriction.2 w (h.vocabulary.properties.onProperty.2 w r onR).1
  refine (h.relations.subClassOf z w).mpr ⟨c,d,?_⟩
  intro x hx
  have mem := (meet x).mp hx
  have l := (h.restrictions.cardinality .minimum u n p minP onP x).mp (mem u (by simp))
  have t := (h.restrictions.cardinality .minimum v m q minQ onQ x).mp (mem v (by simp))
  apply (h.restrictions.cardinality .minimum w _ r minR onR x).mpr
  have joint := Direct.AtLeast.add_of_disjoint l t fun y py qy =>
    ((h.relations.disjointWith a b).mp apart).2.2 y
      (((h.relations.range p a).mp rangeP).2.2 x y py)
      (((h.relations.range q b).mp rangeQ).2.2 x y qy)
  exact joint.weaken (Nat.le_refl _) fun y hit => hit.elim
    (((h.relations.subPropertyOf p r).mp subP).2.2 x y)
    (((h.relations.subPropertyOf q r).mp subQ).2.2 x y)

#print axioms universal
#print axioms top
#print axioms one_equivalent_some
#print axioms add_of_disjoint

end L4Factoidal.OWL.RdfBased.MinimumLaws

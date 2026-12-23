/-
OWL 2 RDF-Based Semantics (2012), Tables 5.2, 5.4, 5.6, 5.8 and 5.9.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Overlapping descriptions of restrictions may force the extension of
a class to be empty. A universal restriction with this class as filler
then describes the absence of successors. The laws concern arbitrary
interpretations, without assumptions on RDF syntax or fresh names.
-/
import L4Factoidal.OWL.RdfBased.CardinalityConflict

namespace L4Factoidal.OWL.RdfBased.OpposedLaws
open L4Factoidal.RDF RL RestrictionTables

variable {i : RDF.Interp} {p : Parameters i} (h : SemanticTables i p)
    {c u v q f y z : i.idom}
include h

/-- Semantic consequence.
Says: any common subclass of disjoint classes is equivalent to owl:Nothing.
Does not say: that subclass denotes the same resource as owl:Nothing. -/
theorem bottom (left : i.iext (i.iIri rdfsSubClassOf) c u)
    (right : i.iext (i.iIri rdfsSubClassOf) c v)
    (apart : i.iext (i.iIri owlDisjointWith) u v) :
    i.iext (i.iIri owlEquivalentClass) c (i.iIri owlNothing) := by
  obtain ⟨cls,_,subU⟩ := (h.relations.subClassOf _ _).mp left
  have subV := ((h.relations.subClassOf _ _).mp right).2.2
  have disj := ((h.relations.disjointWith _ _).mp apart).2.2
  have empty := h.vocabulary.classes.nothing
  exact (h.relations.equivalentClass _ _).mpr ⟨cls,empty.1,fun x =>
    iff_of_false (fun mem => disj x (subU x mem) (subV x mem)) (empty.2 x)⟩

/-- Semantic consequence.
Says: an excessive lower bound on a subproperty forces a common subclass
of the restrictions to have empty extension. Either bound may be exact.
Does not say: an individual is required to belong to that subclass. -/
theorem bounds {b d : Bound} {n m : Nat}
    (left : i.iext (i.iIri rdfsSubClassOf) c u)
    (right : i.iext (i.iIri rdfsSubClassOf) c v)
    (lower : b = .minimum ∨ b = .exactly) (upper : d = .maximum ∨ d = .exactly)
    (sub : q = f ∨ i.iext (i.iIri rdfsSubPropertyOf) q f)
    (onU : i.iext (i.iIri owlOnProperty) u q)
    (countU : i.iext (i.iIri b.predicate) u (p.numbers.value n))
    (onV : i.iext (i.iIri owlOnProperty) v f)
    (countV : i.iext (i.iIri d.predicate) v (p.numbers.value m))
    (gt : m < n) :
    i.iext (i.iIri owlEquivalentClass) c (i.iIri owlNothing) :=
  bottom h left right
    (CardinalityConflict.disjoint_sub h lower upper sub onU countU onV countV gt)

/-- Semantic consequence.
Says: on one property, universal restriction to an empty class and
existential restriction to owl:Thing give complementary extensions.
Does not say: the property has any values, or these classes are unique. -/
theorem complement
    (empty : i.iext (i.iIri owlEquivalentClass) c (i.iIri owlNothing))
    (ay : i.iext (i.iIri owlEquivalentClass) y u)
    (ez : i.iext (i.iIri owlEquivalentClass) z v)
    (onU : i.iext (i.iIri owlOnProperty) u q)
    (allU : i.iext (i.iIri owlAllValuesFrom) u c)
    (onV : i.iext (i.iIri owlOnProperty) v q)
    (someV : i.iext (i.iIri owlSomeValuesFrom) v (i.iIri owlThing)) :
    i.iext (i.iIri owlComplementOf) y z := by
  have none := ((h.relations.equivalentClass _ _).mp empty).2.2
  obtain ⟨cy,_,yu⟩ := (h.relations.equivalentClass _ _).mp ay
  obtain ⟨cz,_,zv⟩ := (h.relations.equivalentClass _ _).mp ez
  refine (h.boolean.complementOf _ _).mpr ⟨cy,cz,fun x => ?_⟩
  rw [yu,zv,h.restrictions.allValues _ _ _ allU onU,h.restrictions.someValues _ _ _ someV onV]
  constructor
  · rintro all ⟨w,edge,_⟩
    exact h.vocabulary.classes.nothing.2 w ((none w).mp (all w edge))
  · intro absent w edge
    exact (absent ⟨w,edge,h.vocabulary.classes.thing.2 w⟩).elim

/-- Extension equality.
Says: three complements and the intersection of the first two imply
the union extension independently of the existence of a union list.
Does not say: the operands have a sequence head. -/
theorem union_extension {a b na nb s : i.idom}
    (ca : i.iext (i.iIri owlComplementOf) na a)
    (cb : i.iext (i.iIri owlComplementOf) nb b)
    (cu : i.iext (i.iIri owlComplementOf) c u)
    (seq : SeqIs i s [na,nb]) (meet : i.iext (i.iIri owlIntersectionOf) c s)
    (x : i.idom) : icext i x u ↔ icext i x a ∨ icext i x b := by
  have left := ((h.boolean.complementOf _ _).mp ca).2.2
  have right := ((h.boolean.complementOf _ _).mp cb).2.2
  have outside := ((h.boolean.complementOf _ _).mp cu).2.2
  have both := ((h.boolean.intersectionOf _ _ _ seq).mp meet).2.2
  have deMorgan := (outside x).symm.trans (both x)
  simp [left,right] at deMorgan
  simpa only [Classical.not_not] using not_congr (deMorgan.trans not_or.symm)

/-- Semantic equivalence.
Says: the complement of an intersection of complements represents a
union along any existing sequence of the two original classes.
Does not say: the premises supply a sequence of the original classes. -/
theorem union_iff {a b na nb s t : i.idom}
    (ca : i.iext (i.iIri owlComplementOf) na a)
    (cb : i.iext (i.iIri owlComplementOf) nb b)
    (cu : i.iext (i.iIri owlComplementOf) c u)
    (seq : SeqIs i s [na,nb]) (meet : i.iext (i.iIri owlIntersectionOf) c s) :
    (SeqIs i t [a,b] ∧ i.iext (i.iIri owlUnionOf) u t) ↔ SeqIs i t [a,b] := by
  refine ⟨And.left, fun pair => ⟨pair,?_⟩⟩
  have ta := ((h.boolean.complementOf _ _).mp ca).2.1
  have tb := ((h.boolean.complementOf _ _).mp cb).2.1
  have tu := ((h.boolean.complementOf _ _).mp cu).2.1
  apply (h.boolean.unionOf _ _ _ pair).mpr
  refine ⟨tu,by simp [ta,tb],fun x => ?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,exists_eq_left]
  exact union_extension h ca cb cu seq meet x

#print axioms bottom
#print axioms bounds
#print axioms complement
#print axioms union_extension
#print axioms union_iff
end L4Factoidal.OWL.RdfBased.OpposedLaws

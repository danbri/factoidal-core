/-
OWL 2 RDF-Based Semantics (2012), Tables 5.2, 5.4, 5.6, 5.8–5.9 and 5.11–5.13.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Consequences for arbitrary interpretations. All variables range over
resources. Neither functional properties nor inverse functional ones
are required to be total.
-/
import L4Factoidal.OWL.RdfBased.SemanticTables
import L4Factoidal.OWL.RdfBased.DataClash
import L4Factoidal.OWL.RdfBased.SingletonProperty

namespace L4Factoidal.OWL.RdfBased.PropertyConsequences
open L4Factoidal.RDF RL

variable {i : RDF.Interp} {p : Parameters i}

/-- A chain of one property is exactly a subproperty assertion.
Both directions require property membership of both operands. -/
theorem singleton_iff (h : SemanticTables i p) {s q r : i.idom} (seq : SeqIs i s [q]) :
    i.iext (i.iIri owlPropertyChainAxiom) r s ↔ i.iext (i.iIri rdfsSubPropertyOf) q r :=
  SingletonProperty.chain_iff h.relations h.properties seq r

/-- An existential restriction on an inverse property describes
exactly the range of the original property. The named class and
the restriction may be different resources. -/
theorem inverse_some (h : SemanticTables i p) {c r q t : i.idom}
    (eq : i.iext (i.iIri owlEquivalentClass) c r)
    (someV : i.iext (i.iIri owlSomeValuesFrom) r (i.iIri owlThing))
    (onP : i.iext (i.iIri owlOnProperty) r q)
    (inv : i.iext (i.iIri owlInverseOf) q t) (x : i.idom) :
    icext i x c ↔ ∃ y, i.iext t y x := by
  have converse := ((h.properties.inverse q t).mp inv).2.2
  rw [((h.relations.equivalentClass c r).mp eq).2.2 x,
    h.restrictions.someValues _ _ _ someV onP x]
  constructor
  · rintro ⟨y,edge,_⟩
    exact ⟨y,(converse x y).mp edge⟩
  · rintro ⟨y,edge⟩
    exact ⟨y,(converse x y).mpr edge,h.vocabulary.classes.thing.2 y⟩

/-- Table 5.8 allows any class containing all the targets as a range.
When the exact range is represented by this restriction, every such
upper bound is captured by a subclass edge and conversely. -/
theorem inverse_some_range (h : SemanticTables i p) {c r q t : i.idom}
    (eq : i.iext (i.iIri owlEquivalentClass) c r)
    (someV : i.iext (i.iIri owlSomeValuesFrom) r (i.iIri owlThing))
    (onP : i.iext (i.iIri owlOnProperty) r q)
    (inv : i.iext (i.iIri owlInverseOf) q t) (d : i.idom) :
    i.iext (i.iIri rdfsRange) t d ↔ i.iext (i.iIri rdfsSubClassOf) c d := by
  have exactly := inverse_some h eq someV onP inv
  rw [h.relations.range,h.relations.subClassOf]
  constructor
  · rintro ⟨_,hd,bound⟩
    refine ⟨((h.relations.equivalentClass _ _).mp eq).1,hd,?_⟩
    intro x hx
    obtain ⟨y,edge⟩ := (exactly x).mp hx
    exact bound y x edge
  · rintro ⟨_,hd,sub⟩
    exact ⟨((h.properties.inverse _ _).mp inv).2.1,hd,
      fun y x edge => sub x ((exactly x).mpr ⟨y,edge⟩)⟩

/-- A functional property whose domain is equivalent to its has-value
restriction has the graph of a constant function on that domain. -/
theorem constant_graph (h : SemanticTables i p)
    {q c r v : i.idom} (domain : i.iext (i.iIri rdfsDomain) q c)
    (func : icext i q (i.iIri owlFunctionalProperty))
    (eq : i.iext (i.iIri owlEquivalentClass) c r)
    (onP : i.iext (i.iIri owlOnProperty) r q)
    (value : i.iext (i.iIri owlHasValue) r v) (x y : i.idom) :
    i.iext q x y ↔ icext i x c ∧ y = v := by
  have fixed := (((h.relations.equivalentClass _ _).mp eq).2.2 x).trans
    (h.restrictions.hasValue _ _ _ value onP x)
  constructor
  · intro edge
    have mem := h.relations.condDomain _ _ _ _ domain edge
    exact ⟨mem,((h.properties.functional _).mp func).2 _ _ _ edge (fixed.mp mem)⟩
  · rintro ⟨mem,rfl⟩
    exact fixed.mp mem

theorem functional_sources (h : SemanticTables i p) {q x y u v : i.idom}
    (func : icext i q (i.iIri owlFunctionalProperty))
    (left : i.iext q x u) (right : i.iext q y v) (ne : u ≠ v) : x ≠ y := by
  rintro rfl
  exact ne (((h.properties.functional q).mp func).2 _ _ _ left right)

theorem inverse_functional_targets (h : SemanticTables i p) {q x y u v : i.idom}
    (func : icext i q (i.iIri owlInverseFunctionalProperty))
    (left : i.iext q x u) (right : i.iext q y v) (ne : x ≠ y) : u ≠ v := by
  rintro rfl
  exact ne (((h.properties.inverseFunctional q).mp func).2 _ _ _ left right)

theorem disjoint_targets (h : RelationTables i) {q r x u v : i.idom}
    (apart : i.iext (i.iIri owlPropertyDisjointWith) q r)
    (left : i.iext q x u) (right : i.iext r x v) : u ≠ v := by
  rintro rfl
  exact DataClash.disjoint h apart left right

theorem disjoint_sources (h : RelationTables i) {q r x y u : i.idom}
    (apart : i.iext (i.iIri owlPropertyDisjointWith) q r)
    (left : i.iext q x u) (right : i.iext r y u) : x ≠ y := by
  rintro rfl
  exact DataClash.disjoint h apart left right

/-- Table 5.6 makes the restriction the class of all resources
belonging to themselves. By Table 5.4 a complement would then belong
to itself exactly when it did not. This argument uses only the edges,
without assuming any of the existence conditions of §8. -/
theorem no_self_complement (h : SemanticTables i p) {c r t : i.idom}
    (self : i.iext (i.iIri owlHasSelf) r t)
    (onP : i.iext (i.iIri owlOnProperty) r (i.iIri rdfType)) :
    ¬ i.iext (i.iIri owlComplementOf) c r := by
  intro comp
  have diagonal : icext i c r ↔ icext i c c := h.restrictions.hasSelf _ _ _ self onP c
  have complement := ((h.boolean.complementOf c r).mp comp).2.2 c
  have outside : ¬ icext i c r := fun mem => complement.mp (diagonal.mp mem) mem
  exact outside (diagonal.mpr (complement.mpr outside))

#print axioms no_self_complement
#print axioms singleton_iff
#print axioms inverse_some
#print axioms inverse_some_range
#print axioms constant_graph
#print axioms functional_sources
#print axioms inverse_functional_targets
#print axioms disjoint_targets
#print axioms disjoint_sources

end L4Factoidal.OWL.RdfBased.PropertyConsequences

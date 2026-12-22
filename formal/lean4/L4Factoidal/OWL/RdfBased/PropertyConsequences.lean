/-
OWL 2 RDF-Based Semantics (2012), Tables 5.4, 5.6, 5.8, 5.9, 5.11 and 5.13.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Consequences for arbitrary interpretations. All variables range over
resources. Neither functional properties nor inverse functional ones
are required to be total.
-/
import L4Factoidal.OWL.RdfBased.SemanticTables
import L4Factoidal.OWL.RdfBased.DataClash

namespace L4Factoidal.OWL.RdfBased.PropertyConsequences
open L4Factoidal.RDF RL

variable {i : RDF.Interp} {p : Parameters i}

/-- A chain of one property is exactly a subproperty assertion.
Both directions require property membership of both operands. -/
theorem singleton_iff (h : SemanticTables i p) {s q r : i.idom} (seq : SeqIs i s [q]) :
    i.iext (i.iIri owlPropertyChainAxiom) r s ↔ i.iext (i.iIri rdfsSubPropertyOf) q r := by
  rw [h.properties.chain r s _ seq,h.relations.subPropertyOf q r]
  constructor
  · rintro ⟨hr,members,inc⟩
    exact ⟨members _ (by simp),hr,fun x y edge => inc x y ⟨y,edge,rfl⟩⟩
  · rintro ⟨hq,hr,inc⟩
    refine ⟨hr,by simp [hq],?_⟩
    intro x y path
    obtain ⟨z,edge,tail⟩ := path
    change z = y at tail
    exact inc x y (tail ▸ edge)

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
#print axioms constant_graph
#print axioms functional_sources
#print axioms inverse_functional_targets
#print axioms disjoint_targets
#print axioms disjoint_sources

end L4Factoidal.OWL.RdfBased.PropertyConsequences

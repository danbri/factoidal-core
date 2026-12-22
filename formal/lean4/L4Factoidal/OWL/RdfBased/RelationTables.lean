/-
OWL 2 RDF-Based Semantics, second edition, 11 December 2012.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Tables 5.8–5.10 over the shared RDF interpretation reduct. IP and IC
are read as the extensions of rdf:Property and rdfs:Class (§4.4,
Table 5.2). Other conditions on an interpretation, including those of
RDF and RDFS, are separate. These rows alone do not define OWL Full.
-/
import L4Factoidal.OWL.RdfBased.VocabularyTables

namespace L4Factoidal.OWL.RdfBased
open L4Factoidal.RDF RL

namespace RelationTables

/-- Tables 5.9–5.10 compare positions in a sequence. Two positions
denoting the same class force that class to have empty extension. -/
def DisjointClasses (i : Interp) (cs : List i.idom) : Prop :=
  (∀ c ∈ cs, icext i c (i.iIri RDFS.rdfsClass)) ∧
  ∀ j k : Fin cs.length, j ≠ k → ∀ x,
    icext i x (cs.get j) → icext i x (cs.get k) → False

/-- Table 5.10 uses disjointness of sets of ordered pairs for properties. -/
def DisjointProperties (i : Interp) (ps : List i.idom) : Prop :=
  (∀ p ∈ ps, icext i p (i.iIri RDFS.rdfProperty)) ∧
  ∀ j k : Fin ps.length, j ≠ k → ∀ x y,
    i.iext (ps.get j) x y → i.iext (ps.get k) x y → False

/-- Table 5.10 combines a condition on every witness with existence
of some witness in the converse. Each reading of the same head is
subject to the conditions, including the empty reading of rdf:nil. -/
def SequenceCondition (i : Interp) (kind link : WfIri) (P : List i.idom → Prop) : Prop :=
  ∀ s xs, SeqIs i s xs →
    ((∃ z, icext i z (i.iIri kind) ∧ i.iext (i.iIri link) z s) ↔ P xs)

end RelationTables

/-- Full conditions of the three relation tables. Membership of the
operands in IP or IC is part of the equivalences. Extension equality
is expressed pointwise and does not entail identity of the resources. -/
structure RelationTables (i : Interp) : Prop where
  -- Table 5.8
  subClassOf : ∀ c d, i.iext (i.iIri rdfsSubClassOf) c d ↔
    icext i c (i.iIri RDFS.rdfsClass) ∧ icext i d (i.iIri RDFS.rdfsClass) ∧
    ∀ x, icext i x c → icext i x d
  subPropertyOf : ∀ p q, i.iext (i.iIri rdfsSubPropertyOf) p q ↔
    icext i p (i.iIri RDFS.rdfProperty) ∧ icext i q (i.iIri RDFS.rdfProperty) ∧
    ∀ x y, i.iext p x y → i.iext q x y
  domain : ∀ p c, i.iext (i.iIri rdfsDomain) p c ↔
    icext i p (i.iIri RDFS.rdfProperty) ∧ icext i c (i.iIri RDFS.rdfsClass) ∧
    ∀ x y, i.iext p x y → icext i x c
  range : ∀ p c, i.iext (i.iIri rdfsRange) p c ↔
    icext i p (i.iIri RDFS.rdfProperty) ∧ icext i c (i.iIri RDFS.rdfsClass) ∧
    ∀ x y, i.iext p x y → icext i y c
  -- Table 5.9
  sameAs : CondSameAsIdentity i
  differentFrom : ∀ x y, i.iext (i.iIri owlDifferentFrom) x y ↔ x ≠ y
  equivalentClass : ∀ c d, i.iext (i.iIri owlEquivalentClass) c d ↔
    icext i c (i.iIri RDFS.rdfsClass) ∧ icext i d (i.iIri RDFS.rdfsClass) ∧
    ∀ x, icext i x c ↔ icext i x d
  disjointWith : ∀ c d, i.iext (i.iIri owlDisjointWith) c d ↔
    icext i c (i.iIri RDFS.rdfsClass) ∧ icext i d (i.iIri RDFS.rdfsClass) ∧
    ∀ x, icext i x c → icext i x d → False
  equivalentProperty : ∀ p q, i.iext (i.iIri owlEquivalentProperty) p q ↔
    icext i p (i.iIri RDFS.rdfProperty) ∧ icext i q (i.iIri RDFS.rdfProperty) ∧
    ∀ x y, i.iext p x y ↔ i.iext q x y
  propertyDisjointWith : ∀ p q, i.iext (i.iIri owlPropertyDisjointWith) p q ↔
    icext i p (i.iIri RDFS.rdfProperty) ∧ icext i q (i.iIri RDFS.rdfProperty) ∧
    ∀ x y, i.iext p x y → i.iext q x y → False
  disjointUnionOf : ∀ c s cs, SeqIs i s cs →
    (i.iext (i.iIri VocabularyTables.owlDisjointUnionOf) c s ↔
      icext i c (i.iIri RDFS.rdfsClass) ∧ RelationTables.DisjointClasses i cs ∧
      ∀ x, icext i x c ↔ ∃ d ∈ cs, icext i x d)
  -- Table 5.10. The witnesses for the two AllDifferent links can differ.
  allDifferent : RelationTables.SequenceCondition i owlAllDifferent owlMembers List.Nodup
  distinctMembers : RelationTables.SequenceCondition i owlAllDifferent owlDistinctMembers List.Nodup
  allDisjointClasses : RelationTables.SequenceCondition i owlAllDisjointClasses owlMembers
    (RelationTables.DisjointClasses i)
  allDisjointProperties : RelationTables.SequenceCondition i owlAllDisjointProperties owlMembers
    (RelationTables.DisjointProperties i)

namespace RelationTables

variable {i : Interp} (h : RelationTables i)
include h

/-! ## Consequences used by the earlier conditional proofs -/

theorem condDomain : CondDomain i :=
  fun p c x y edge => ((h.domain p c).mp edge).2.2 x y

theorem condRange : CondRange i :=
  fun p c x y edge => ((h.range p c).mp edge).2.2 x y

theorem domainSubclass : CondDomainSubclass i := by
  intro p c d dom sub
  obtain ⟨hp,_,left⟩ := (h.domain p c).mp dom
  obtain ⟨_,hd,inc⟩ := (h.subClassOf c d).mp sub
  exact (h.domain p d).mpr ⟨hp,hd,fun x y edge => inc x (left x y edge)⟩

theorem rangeSubclass : CondRangeSubclass i := by
  intro p c d rng sub
  obtain ⟨hp,_,right⟩ := (h.range p c).mp rng
  obtain ⟨_,hd,inc⟩ := (h.subClassOf c d).mp sub
  exact (h.range p d).mpr ⟨hp,hd,fun x y edge => inc y (right x y edge)⟩

theorem domainSubprop : CondDomainSubprop i := by
  intro p q c sub dom
  obtain ⟨hp,_,inc⟩ := (h.subPropertyOf p q).mp sub
  obtain ⟨_,hc,left⟩ := (h.domain q c).mp dom
  exact (h.domain p c).mpr ⟨hp,hc,fun x y edge => left x y (inc x y edge)⟩

theorem rangeSubprop : CondRangeSubprop i := by
  intro p q c sub rng
  obtain ⟨hp,_,inc⟩ := (h.subPropertyOf p q).mp sub
  obtain ⟨_,hc,right⟩ := (h.range q c).mp rng
  exact (h.range p c).mpr ⟨hp,hc,fun x y edge => right x y (inc x y edge)⟩

theorem sameAsReflexive : CondSameAsReflexive i :=
  fun x => (h.sameAs x x).mpr rfl

theorem differentFromSymmetric : CondDifferentFromSymmetric i :=
  fun x y edge => (h.differentFrom y x).mpr (Ne.symm ((h.differentFrom x y).mp edge))

theorem condEquivalentClass : CondEquivalentClass i := by
  intro c d edge
  obtain ⟨hc,hd,eq⟩ := (h.equivalentClass c d).mp edge
  exact ⟨(h.subClassOf c d).mpr ⟨hc,hd,fun x => (eq x).mp⟩,
    (h.subClassOf d c).mpr ⟨hd,hc,fun x => (eq x).mpr⟩⟩

theorem condEquivalentProperty : CondEquivalentProperty i := by
  intro p q edge
  obtain ⟨hp,hq,eq⟩ := (h.equivalentProperty p q).mp edge
  exact ⟨(h.subPropertyOf p q).mpr ⟨hp,hq,fun x y => (eq x y).mp⟩,
    (h.subPropertyOf q p).mpr ⟨hq,hp,fun x y => (eq x y).mpr⟩⟩

theorem mutualSubclassEquivalent : CondMutualSubclassEquivalent i := by
  intro c d forward backward
  obtain ⟨hc,hd,inc⟩ := (h.subClassOf c d).mp forward
  exact (h.equivalentClass c d).mpr
    ⟨hc,hd,fun x => ⟨inc x,((h.subClassOf d c).mp backward).2.2 x⟩⟩

theorem mutualSubpropertyEquivalent : CondMutualSubpropertyEquivalent i := by
  intro p q forward backward
  obtain ⟨hp,hq,inc⟩ := (h.subPropertyOf p q).mp forward
  exact (h.equivalentProperty p q).mpr
    ⟨hp,hq,fun x y => ⟨inc x y,((h.subPropertyOf q p).mp backward).2.2 x y⟩⟩

theorem equivalentClassSymmetric : CondEquivalentClassSymmetric i := by
  intro c d edge
  obtain ⟨f,b⟩ := h.condEquivalentClass c d edge
  exact h.mutualSubclassEquivalent d c b f

theorem equivalentPropertySymmetric : CondEquivalentPropertySymmetric i := by
  intro p q edge
  obtain ⟨f,b⟩ := h.condEquivalentProperty p q edge
  exact h.mutualSubpropertyEquivalent q p b f

theorem disjointWithSymmetric : CondDisjointWithSymmetric i := by
  intro c d edge
  obtain ⟨hc,hd,apart⟩ := (h.disjointWith c d).mp edge
  exact (h.disjointWith d c).mpr ⟨hd,hc,fun x b a => apart x a b⟩

theorem propertyDisjointWithSymmetric : CondPropertyDisjointWithSymmetric i := by
  intro p q edge
  obtain ⟨hp,hq,apart⟩ := (h.propertyDisjointWith p q).mp edge
  exact (h.propertyDisjointWith q p).mpr ⟨hq,hp,fun x y b a => apart x y a b⟩

omit h in
/-- A witness entailed by one reading constrains every other reading. -/
theorem SequenceCondition.readings {kind link : WfIri} {P : List i.idom → Prop}
    (row : SequenceCondition i kind link P) {s : i.idom} {xs ys : List i.idom}
    (left : SeqIs i s xs) (right : SeqIs i s ys) : P xs ↔ P ys :=
  (row s xs left).symm.trans (row s ys right)

#print axioms domainSubclass
#print axioms mutualSubclassEquivalent
#print axioms mutualSubpropertyEquivalent
#print axioms SequenceCondition.readings

end RelationTables
end L4Factoidal.OWL.RdfBased

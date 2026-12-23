/-
OWL 2 RDF-Based Semantics (2012), Tables 5.9 and 5.10.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The modified disjointness relation agrees with the previous one on
every pair of list entries. The argument considers each pair of
positions separately, so repeated entries need no special treatment.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpposedClassLists

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed
open L4Factoidal.RDF RL VocabularyTables

variable {M : Family} (n : Numbers M) (lit : WfLiteral → U M)
local notation "I" => ClassList.interp lit
local notation "J" => interp n lit

/-- Invariance.
Says: pairwise class disjointness is unchanged.
Does not say: the list denotes a set without duplicates. -/
private theorem classesApart (cs : List (U M)) :
    RelationTables.DisjointClasses I cs ↔ RelationTables.DisjointClasses J cs :=
  and_congr (allTyped n lit cs 0 (by decide)) (forall_congr' fun j => forall_congr' fun k =>
    forall_congr' fun _ =>
      (forall_congr' fun x => imp_congr (icext_iff lit x (cs.get j))
        (not_congr (icext_iff lit x (cs.get k)))).trans
      (binaryTests (cs.get j) (cs.get k) (fun p q => p → q → False)))

/-- Invariance.
Says: the class extension condition and pairwise disjointness
are both checked on each represented list.
Does not say: every disjoint family is represented by a list. -/
theorem disjointUnionOf (z s : U M) (cs : List (U M)) (read : SeqIs J s cs) :
    (J).iext ((J).iIri owlDisjointUnionOf) z s ↔
      icext J z ((J).iIri RDFS.rdfsClass) ∧ RelationTables.DisjointClasses J cs ∧
      ∀ x, icext J x z ↔ ∃ c ∈ cs, icext J x c :=
  ((ClassList.relations lit).disjointUnionOf z s cs (classRead n lit read)).trans
    (and_congr (keepType n lit z (c := cls 0) (by rw [tag_cls]; decide))
      (and_congr (classesApart n lit cs) (unionCondition n lit z (classRead n lit read))))

/-- Witness verification.
Says: the owl:members row for all-different assertions holds.
Does not say: nodes with different names denote different resources. -/
theorem allDifferent : RelationTables.SequenceCondition J owlAllDifferent owlMembers List.Nodup :=
  fun s xs read =>
    (exists_congr fun z => and_congr
      (keepType n lit z (c := cls 4) (by rw [tag_cls]; decide)).symm Iff.rfl).trans
    ((ClassList.relations lit).allDifferent s xs (classRead n lit read))

/-- Witness verification.
Says: the owl:distinctMembers row holds for every sequence reading.
Does not say: the two all-different assertions use the same witness. -/
theorem distinctMembers : RelationTables.SequenceCondition J owlAllDifferent owlDistinctMembers List.Nodup :=
  fun s xs read =>
    (exists_congr fun z => and_congr
      (keepType n lit z (c := cls 4) (by rw [tag_cls]; decide)).symm Iff.rfl).trans
    ((ClassList.relations lit).distinctMembers s xs (classRead n lit read))

/-- Witness verification.
Says: group assertions for disjoint classes still satisfy Table 5.10.
Does not say: all entries in the asserted group are different. -/
theorem allDisjointClasses : RelationTables.SequenceCondition J owlAllDisjointClasses owlMembers
    (RelationTables.DisjointClasses J) :=
  fun s xs read =>
    (exists_congr fun z => and_congr
      (keepType n lit z (c := cls 0) (by rw [tag_cls]; decide)).symm Iff.rfl).trans
    (((ClassList.relations lit).allDisjointClasses s xs (classRead n lit read)).trans
      (classesApart n lit xs))

/-- Invariance.
Says: changes to property disjointness do not affect pairs of list entries.
Does not say: they agree for arbitrary properties. -/
private theorem listedApart {p q : U M} (a : listed (tag p)) (b : listed (tag q)) :
    (I).iext ((I).iIri owlPropertyDisjointWith) p q ↔
      (J).iext ((J).iIri owlPropertyDisjointWith) p q := by
  have out : ∀ i, listed i → i ≠ pp 32 ∧ i ≠ pp 33 := by decide +kernel
  have mask : ∀ i j : Point, i ≠ pp 32 ∧ i ≠ pp 33 → j ≠ pp 32 ∧ j ≠ pp 33 →
      (Rel (lo 7) i j ↔ Rel disjointMask i j) := by
    unfold Rel
    decide +kernel
  exact ((prop_edge lit 7 p q).trans (ordinary (by decide) p q)).trans
    (mask _ _ (out _ a) (out _ b))

/-- Witness verification.
Says: checking property disjointness suffices to transfer the group
assertions, including all pairs of distinct positions.
Does not say: an assertion fixes a unique group witness. -/
theorem allDisjointProperties (h : ∀ p q, (J).iext ((J).iIri owlPropertyDisjointWith) p q ↔
      icext J p ((J).iIri RDFS.rdfProperty) ∧ icext J q ((J).iIri RDFS.rdfProperty) ∧
      ∀ x y, (J).iext p x y → (J).iext q x y → False) :
    RelationTables.SequenceCondition J owlAllDisjointProperties owlMembers
      (RelationTables.DisjointProperties J) := by
  intro s ps read
  have seq := classRead n lit read
  have old := (ClassList.relations lit).propertyDisjointWith
  have typed := allTyped n lit ps 1 (by decide)
  have apart (j k : Fin ps.length) := listedApart n lit
    (entryListed lit seq (List.get_mem ps j)) (entryListed lit seq (List.get_mem ps k))
  refine Iff.trans ?_ (((ClassList.relations lit).allDisjointProperties s ps seq).trans ?_)
  · exact exists_congr fun z => and_congr
      (keepType n lit z (c := cls 1) (by rw [tag_cls]; decide)).symm Iff.rfl
  constructor
  · rintro ⟨t,d⟩
    exact ⟨typed.mp t,fun j k ne => ((h _ _).mp ((apart j k).mp ((old _ _).mpr
      ⟨t _ (List.get_mem ps j),t _ (List.get_mem ps k),d j k ne⟩))).2.2⟩
  · rintro ⟨t,d⟩
    exact ⟨typed.mpr t,fun j k ne => ((old _ _).mp ((apart j k).mpr ((h _ _).mpr
      ⟨t _ (List.get_mem ps j),t _ (List.get_mem ps k),d j k ne⟩))).2.2⟩

#print axioms disjointUnionOf
#print axioms allDifferent
#print axioms distinctMembers
#print axioms allDisjointClasses
#print axioms allDisjointProperties
end L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed

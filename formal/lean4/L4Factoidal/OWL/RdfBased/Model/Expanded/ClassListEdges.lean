/-
Lift the collection masks to the full domain and classify every
semantic sequence reading, including rdf:nil and all terminal cells.
No choice of a preferred path by a parser occurs in the proof.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassList
import L4Factoidal.OWL.RdfBased.Model.Expanded.Shapes
import L4Factoidal.OWL.RdfBased.RepeatedClasses

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.ClassList
open L4Factoidal.RDF RL VocabularyTables

variable {M : Family} (lit : WfLiteral → U M)
local notation "I" => model M lit
local notation "J" => interp lit

/-- One of the six linked cells with owl:Thing as the first element. -/
def Cell (x : U M) := position (tag x)

theorem Cell.ne_nil {s : U M} (h : Cell s) : s ≠ nil := by
  intro e
  rw [e] at h
  exact (by decide +kernel : ¬ position 45) h

private theorem fixed (x : U M) (i : Point) (nd : dup i = false) :
    tag x = i ↔ x = .base i :=
  ⟨fun h => pin h (h.symm ▸ nd),by rintro rfl; rfl⟩

/-- Model invariant.
Says: the six cells holding owl:Thing do not contain the empty-class cell.
Does not say: list cells from separate graphs have distinct denotations. -/
theorem Cell.ne_singleton {s : U M} (h : Cell s) : s ≠ cls 15 := by
  rintro rfl
  exact (by decide +kernel : ¬ position 40) h

theorem Cell.ne_dataKey {s : U M} (h : Cell s) : s ≠ cls 17 := by
  rintro rfl
  exact (by decide +kernel : ¬ position 42) h

theorem Cell.ne_head {s : U M} (h : Cell s) : s ≠ cls 18 := by
  rintro rfl
  exact (by decide +kernel : ¬ position 43) h

theorem Cell.ne_tail {s : U M} (h : Cell s) : s ≠ cls 19 := by
  rintro rfl
  exact (by decide +kernel : ¬ position 44) h

theorem Cell.ne_roleTriple {s : U M} (h : Cell s) : s ≠ .base 55 := by
  rintro rfl
  exact (by decide +kernel : ¬ position 55) h

theorem Cell.ne_rolePair {s : U M} (h : Cell s) : s ≠ .base 56 := by
  rintro rfl
  exact (by decide +kernel : ¬ position 56) h

theorem Cell.ne_roleLast {s : U M} (h : Cell s) : s ≠ .base 57 := by
  rintro rfl
  exact (by decide +kernel : ¬ position 57) h

theorem Cell.ne_dataTriple {s : U M} (h : Cell s) : s ≠ .base 58 := by
  rintro rfl
  exact (by decide +kernel : ¬ position 58) h

theorem Cell.ne_dataPair {s : U M} (h : Cell s) : s ≠ .base 59 := by
  rintro rfl
  exact (by decide +kernel : ¬ position 59) h

theorem first (s x : U M) :
    (J).iext ((J).iIri rdfFirst) s x ↔ (contents (tag s)).head? = some (tag x) := by
  change (I).iext (prop 25) s x ↔ _
  rw [prop_edge,ordinary (by decide),head_mask]

theorem rest (s t : U M) :
    (J).iext ((J).iIri rdfRest) s t ↔
    contents (tag s) ≠ [] ∧ tag t = next (tag s) := by
  change (I).iext (prop 26) s t ↔ _
  rw [prop_edge,ordinary (by decide),rest_mask]

theorem first_of (s x : U M) (h : (Cell s ∧ x = cls 4) ∨ (s = cls 15 ∧ x = cls 5)) :
    (J).iext ((J).iIri rdfFirst) s x := by
  rw [first]
  rcases h with ⟨cell,rfl⟩ | ⟨rfl,rfl⟩
  · have cert : ∀ i, position i → (contents i).head? = some (cc 4) := by decide +kernel
    exact cert _ cell
  · rfl

theorem rest_of (s t : U M)
    (h : (34 ≤ (tag s).val ∧ (tag s).val < 39 ∧ (tag t).val = (tag s).val + 1) ∨
    ((s = cls 14 ∨ s = cls 15) ∧ t = nil)) : (J).iext ((J).iIri rdfRest) s t := by
  rw [rest]
  rcases h with step | ⟨rfl | rfl,rfl⟩
  · have cert : ∀ i j : Point, 34 ≤ i.val ∧ i.val < 39 ∧ j.val = i.val + 1 →
        contents i ≠ [] ∧ j = next i := by decide +kernel
    exact cert _ _ step
  · exact ⟨(by intro h; cases h),rfl⟩
  · exact ⟨(by intro h; cases h),rfl⟩

theorem mixed_first : (J).iext ((J).iIri rdfFirst) (cls 3) (cls 4) :=
  (first lit _ _).mpr rfl

theorem mixed_rest : (J).iext ((J).iIri rdfRest) (cls 3) (cls 15) :=
  (rest lit _ _).mpr ⟨(by intro h; cases h),rfl⟩

theorem prop_first (s : U M) (h : s = cls 6 ∨ s = cls 7) :
    (J).iext ((J).iIri rdfFirst) s (prop 13) := by
  rcases h with rfl | rfl <;> exact (first lit _ _).mpr rfl

theorem prop_rest_head : (J).iext ((J).iIri rdfRest) (cls 6) (cls 7) :=
  (rest lit _ _).mpr ⟨(by intro h; cases h),rfl⟩

theorem prop_rest_tail : (J).iext ((J).iIri rdfRest) (cls 7) nil :=
  (rest lit _ _).mpr ⟨(by intro h; cases h),rfl⟩

theorem data_first : (J).iext ((J).iIri rdfFirst) (cls 17) (prop 17) :=
  (first lit _ _).mpr rfl

theorem data_rest : (J).iext ((J).iIri rdfRest) (cls 17) nil :=
  (rest lit _ _).mpr ⟨(by intro h; cases h),rfl⟩

theorem enum_first (k : Kind) (h : k = 0 ∨ k = 1 ∨ k = 2) :
    (J).iext ((J).iIri rdfFirst) (cls k) nil := by
  rcases h with rfl | rfl | rfl <;> exact (first lit _ _).mpr rfl

theorem enum_rest (s t : U M) (h : (s = cls 0 ∧ t = cls 1) ∨
    (s = cls 1 ∧ t = cls 2) ∨ (s = cls 2 ∧ t = nil)) :
    (J).iext ((J).iIri rdfRest) s t := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    exact (rest lit _ _).mpr ⟨(by intro e; cases e),rfl⟩

theorem inter (z s : U M) :
    (J).iext ((J).iIri owlIntersectionOf) z s ↔
      (z = cls 4 ∧ (s = nil ∨ Cell s)) ∨ (z = cls 5 ∧ (s = cls 15 ∨ s = cls 3 ∨ s = cls 18 ∨ s = cls 19)) := by
  change (I).iext (prop 27) z s ↔ _
  rw [prop_edge,ordinary (by decide),inter_mask,fixed s (cc 18) (by decide),
      fixed s (cc 19) (by decide),fixed z (cc 4) (by decide),
      fixed z (cc 5) (by decide),fixed s 45 (by decide),fixed s (cc 15) (by decide),
      fixed s (cc 3) (by decide)]
  rfl

theorem union (z s : U M) :
    (J).iext ((J).iIri owlUnionOf) z s ↔
      (z = cls 5 ∧ (s = nil ∨ s = cls 15)) ∨ (z = cls 4 ∧ (Cell s ∨ s = cls 3)) ∨
      (z = cls 1 ∧ s = cls 19) := by
  change (I).iext (prop 28) z s ↔ _
  rw [prop_edge,ordinary (by decide),union_mask,fixed z (cc 1) (by decide),
      fixed s (cc 19) (by decide),fixed z (cc 4) (by decide),
      fixed z (cc 5) (by decide),fixed s 45 (by decide),fixed s (cc 15) (by decide),
      fixed s (cc 3) (by decide)]
  rfl

theorem disjointUnion (z s : U M) :
    (J).iext ((J).iIri owlDisjointUnionOf) z s ↔
      (z = cls 5 ∧ (s = nil ∨ s = cls 15)) ∨ (z = cls 4 ∧ (s = cls 14 ∨ s = cls 3)) ∨
      (z = cls 1 ∧ s = cls 19) := by
  change (I).iext (prop 29) z s ↔ _
  rw [prop_edge,ordinary (by decide),disjoint_mask,fixed z (cc 1) (by decide),
      fixed s (cc 19) (by decide),fixed z (cc 4) (by decide),
      fixed z (cc 5) (by decide),fixed s 45 (by decide),fixed s (cc 15) (by decide),
      fixed s (cc 14) (by decide),fixed s (cc 3) (by decide)]
  rfl

theorem members (z s : U M) :
    (J).iext ((J).iIri owlMembers) z s ↔
      (z = prop 24 ∧ (s = nil ∨ s = cls 7 ∨ s = cls 17 ∨
        s = .base 55 ∨ s = .base 56 ∨ s = .base 57 ∨ s = .base 58 ∨ s = .base 59)) ∨
      (z = cls 4 ∧ (s = nil ∨ s = cls 14 ∨ s = cls 15 ∨ s = cls 3 ∨ s = cls 18 ∨ s = cls 19)) ∨
      (z = nil ∧ (s = cls 2 ∨ s = cls 4 ∨ s = cls 5 ∨ s = cls 8)) := by
  change (I).iext (prop 30) z s ↔ _
  rw [prop_edge,ordinary (by decide),members_mask,fixed s (cc 18) (by decide),
      fixed s (cc 19) (by decide),fixed z (pp 24) (by decide),
      fixed z (cc 4) (by decide),fixed z 45 (by decide),fixed s 45 (by decide),
      fixed s 55 (by decide),fixed s 56 (by decide),fixed s 57 (by decide),
      fixed s 58 (by decide),fixed s 59 (by decide),
      fixed s (cc 7) (by decide),fixed s (cc 14) (by decide),fixed s (cc 15) (by decide),
      fixed s (cc 3) (by decide),fixed s (cc 2) (by decide),fixed s (cc 4) (by decide),
      fixed s (cc 5) (by decide),fixed s (cc 8) (by decide),fixed s (cc 17) (by decide)]
  rfl

inductive CellReading : U M → List (U M) → Prop where
  | nilList : CellReading nil []
  | universalCell {s xs} (cell : Cell s) (rep : Repeats (cls 4) xs)
      (last : xs = [cls 4] ↔ s = cls 14) : CellReading s xs
  | emptyCell : CellReading (cls 15) [cls 5]
  | mixed : CellReading (cls 3) [cls 4,cls 5]
  | classTriple : CellReading (cls 18) [cls 0,cls 1,cls 5]
  | classPair : CellReading (cls 19) [cls 1,cls 5]
  | property {s xs} (h : s = cls 6 ∨ s = cls 7) (rep : Repeats (prop 13) xs)
      (last : xs = [prop 13] ↔ s = cls 7) : CellReading s xs
  | dataKey : CellReading (cls 17) [prop 17]
  | roleTriple : CellReading (.base 55) [prop 17,prop 0,prop 31]
  | rolePair : CellReading (.base 56) [prop 0,prop 31]
  | roleLast : CellReading (.base 57) [prop 31]
  | dataTriple : CellReading (.base 58) [prop 34,prop 35,prop 17]
  | dataPair : CellReading (.base 59) [prop 35,prop 17]
  | individual {s xs} (h : s = cls 0 ∨ s = cls 1 ∨ s = cls 2) (rep : Repeats nil xs)
      (last : xs = [nil] ↔ s = cls 2) : CellReading s xs
  | distinct {s xs} (h : s = cls 4 ∨ s = cls 5 ∨ s = cls 8) (last : nil ∈ xs)
      (full : cls 4 ∈ xs) (apart : xs.Nodup) (outside : cls 0 ∉ xs) : CellReading s xs

/-- Even an arbitrary reading of a cell in this interpretation must
follow its represented entries. The distinctness of the relevant
domain points is needed for both list heads and list elements. -/
theorem readContents {s : U M} {xs : List (U M)} (read : SeqIs J s xs) :
    s = .base (tag s) ∧ xs = (contents (tag s)).map U.base ∧
      (tag s = 45 ∨ contents (tag s) ≠ []) := by
  induction xs generalizing s with
  | nil =>
    change s = nil at read
    subst s
    exact ⟨rfl,rfl,.inl rfl⟩
  | cons x xs ih =>
    have source : ∀ i, contents i ≠ [] → dup i = false := by decide +kernel
    have safe : ∀ i j, (contents i).head? = some j → dup j = false := by decide +kernel
    have step : ∀ i, (contents i).tail = contents (next i) := by decide +kernel
    obtain ⟨t,hd,tl,tail⟩ := read
    have head := (first lit s x).mp hd
    obtain ⟨ne,ht⟩ := (rest lit s t).mp tl
    obtain ⟨_,eq,_⟩ := ih tail
    rw [ht] at eq
    have entry : x = .base (tag x) := pin rfl (safe _ _ head)
    have entries : contents (tag s) = tag x :: contents (next (tag s)) := by
      rw [← step]
      generalize contents (tag s) = ys at head ⊢
      cases ys with
      | nil => cases head
      | cons a as =>
        have e : a = tag x := Option.some.inj head
        exact congrArg (fun j => j :: as) e
    refine ⟨pin rfl (source _ ne),?_,.inr ne⟩
    rw [entries,List.map_cons,← eq,← entry]

/-- This cell admits exactly one reading in this interpretation.
The RDF sequence predicate itself permits ambiguous readings. -/
theorem data_reading (xs : List (U M)) : SeqIs J (cls 17) xs ↔ xs = [prop 17] := by
  constructor
  · intro read
    exact (readContents lit read).2.1
  · rintro rfl
    exact ⟨nil,data_first lit,data_rest lit,rfl⟩

/-- Interpretation criterion.
Says: the two-property suffix ends at the existing singleton data key.
Does not say: an arbitrary RDF list has a unique reading. -/
theorem dataPair_reading (xs : List (U M)) :
    SeqIs J (.base 59) xs ↔ xs = [prop 35,prop 17] := by
  refine ⟨fun read => (readContents lit read).2.1,?_⟩
  rintro rfl
  exact ⟨cls 17,(first lit _ _).mpr rfl,(rest lit _ _).mpr ⟨(by intro h; cases h),rfl⟩,
    (data_reading lit _).mpr rfl⟩

/-- Interpretation criterion.
Says: the new head reads exactly the three data properties in order.
Does not say: their sources also appear together in a list. -/
theorem dataTriple_reading (xs : List (U M)) :
    SeqIs J (.base 58) xs ↔ xs = [prop 34,prop 35,prop 17] := by
  refine ⟨fun read => (readContents lit read).2.1,?_⟩
  rintro rfl
  exact ⟨.base 59,(first lit _ _).mpr rfl,(rest lit _ _).mpr ⟨(by intro h; cases h),rfl⟩,
    (dataPair_reading lit _).mpr rfl⟩

/-- Each suffix is itself a sequence with its own group obligations. -/
theorem roleLast_reading (xs : List (U M)) :
    SeqIs J (.base 57) xs ↔ xs = [prop 31] := by
  refine ⟨fun read => (readContents lit read).2.1,?_⟩
  rintro rfl
  exact ⟨nil,(first lit _ _).mpr rfl,(rest lit _ _).mpr ⟨(by intro h; cases h),rfl⟩,rfl⟩

theorem rolePair_reading (xs : List (U M)) :
    SeqIs J (.base 56) xs ↔ xs = [prop 0,prop 31] := by
  refine ⟨fun read => (readContents lit read).2.1,?_⟩
  rintro rfl
  exact ⟨.base 57,(first lit _ _).mpr rfl,(rest lit _ _).mpr ⟨(by intro h; cases h),rfl⟩,
    (roleLast_reading lit _).mpr rfl⟩

theorem roleTriple_reading (xs : List (U M)) :
    SeqIs J (.base 55) xs ↔ xs = [prop 17,prop 0,prop 31] := by
  refine ⟨fun read => (readContents lit read).2.1,?_⟩
  rintro rfl
  exact ⟨.base 56,(first lit _ _).mpr rfl,(rest lit _ _).mpr ⟨(by intro h; cases h),rfl⟩,
    (rolePair_reading lit _).mpr rfl⟩

private theorem lift_rep {i a b : Point}
    (h : Repeats a (contents i) ∧ (contents i = [a] ↔ i = b)) :
    Repeats (U.base (M := M) a) ((contents i).map U.base) ∧
    ((contents i).map U.base = [U.base (M := M) a] ↔ U.base (M := M) i = .base b) := by
  constructor
  · intro x
    constructor
    · intro mem
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
      rw [(h.1 j).mp hj]
    · rintro rfl
      exact List.mem_map_of_mem h.1.member
  · rw [U.base.injEq,← h.2]
    generalize contents i = ys
    cases ys <;> simp

/-- Exhaustive list readings for this interpretation only. -/
theorem sequences {s : U M} {xs : List (U M)} (read : SeqIs J s xs) : CellReading s xs := by
  obtain ⟨eq,entries,h⟩ := readContents lit read
  generalize tag s = i at eq entries h
  subst s xs
  have cover : ∀ i : Point, i = 45 ∨ contents i ≠ [] → i = 45 ∨ position i ∨
      i = cc 15 ∨ i = cc 3 ∨ i = cc 18 ∨ i = cc 19 ∨ (i = cc 6 ∨ i = cc 7) ∨ i = cc 17 ∨
      i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨
      (i = cc 0 ∨ i = cc 1 ∨ i = cc 2) ∨ (i = cc 4 ∨ i = cc 5 ∨ i = cc 8) := by
    decide +kernel
  rcases cover i h with rfl | cell | rfl | rfl | rfl | rfl | p | rfl | rfl | rfl | rfl |
    rfl | rfl | n | d
  · exact .nilList
  · have cert : ∀ j, position j → Repeats (cc 4) (contents j) ∧
        (contents j = [cc 4] ↔ j = cc 14) := by unfold Repeats; decide +kernel
    have l := lift_rep (M := M) (cert _ cell)
    exact .universalCell cell l.1 l.2
  · exact .emptyCell
  · exact .mixed
  · exact .classTriple
  · exact .classPair
  · have cert : ∀ j, (j = cc 6 ∨ j = cc 7) → Repeats (pp 13) (contents j) ∧
        (contents j = [pp 13] ↔ j = cc 7) := by unfold Repeats; decide +kernel
    have l := lift_rep (M := M) (cert _ p)
    exact .property (p.imp (congrArg U.base) (congrArg U.base)) l.1 l.2
  · exact .dataKey
  · exact .roleTriple
  · exact .rolePair
  · exact .roleLast
  · exact .dataTriple
  · exact .dataPair
  · have cert : ∀ j, (j = cc 0 ∨ j = cc 1 ∨ j = cc 2) → Repeats 45 (contents j) ∧
        (contents j = [45] ↔ j = cc 2) := by unfold Repeats; decide +kernel
    have l := lift_rep (M := M) (cert _ n)
    exact .individual (n.imp (congrArg U.base) (Or.imp (congrArg U.base) (congrArg U.base))) l.1 l.2
  · have cert : ∀ j : Point, (j = cc 4 ∨ j = cc 5 ∨ j = cc 8) →
        45 ∈ contents j ∧ cc 4 ∈ contents j ∧ (contents j).Nodup ∧ cc 0 ∉ contents j := by
      decide +kernel
    obtain ⟨hn,hf,ha,ho⟩ := cert _ d
    refine .distinct (d.imp (congrArg U.base) (Or.imp (congrArg U.base) (congrArg U.base)))
      (List.mem_map_of_mem hn) (List.mem_map_of_mem hf) ?_ ?_
    · exact List.pairwise_map.mpr (List.Pairwise.imp (fun ne e => ne (U.base.inj e)) ha)
    · simpa [cls] using ho

#print axioms Cell.ne_head
#print axioms Cell.ne_tail
#print axioms Cell.ne_dataKey
#print axioms Cell.ne_roleTriple
#print axioms Cell.ne_rolePair
#print axioms Cell.ne_roleLast
#print axioms Cell.ne_dataTriple
#print axioms Cell.ne_dataPair
#print axioms dataTriple_reading
#print axioms dataPair_reading
#print axioms roleTriple_reading
#print axioms rolePair_reading
#print axioms roleLast_reading
#print axioms data_first
#print axioms data_rest
#print axioms data_reading
#print axioms readContents
#print axioms sequences
#print axioms inter
#print axioms union
#print axioms disjointUnion
#print axioms members
end L4Factoidal.OWL.RdfBased.Model.Expanded.ClassList

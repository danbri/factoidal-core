/-
Lift the collection masks to the full domain and classify every
semantic sequence reading, including rdf:nil and both terminal cells.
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

theorem first (s x : U M) :
    (J).iext ((J).iIri rdfFirst) s x ↔ (Cell s ∧ x = cls 4) ∨ (s = cls 15 ∧ x = cls 5) := by
  change (I).iext (prop 25) s x ↔ _
  rw [prop_edge,ordinary (by decide),head_mask]
  exact or_congr (and_congr Iff.rfl (fixed x (cc 4) (by decide)))
    (and_congr (fixed s (cc 15) (by decide)) (fixed x (cc 5) (by decide)))

theorem rest (s t : U M) :
    (J).iext ((J).iIri rdfRest) s t ↔
    (34 ≤ (tag s).val ∧ (tag s).val < 39 ∧ (tag t).val = (tag s).val + 1) ∨
    ((s = cls 14 ∨ s = cls 15) ∧ t = nil) := by
  change (I).iext (prop 26) s t ↔ _
  rw [prop_edge,ordinary (by decide),rest_mask]
  exact or_congr Iff.rfl (and_congr
    (or_congr (fixed s (cc 14) (by decide)) (fixed s (cc 15) (by decide))) (fixed t 45 (by decide)))

theorem inter (z s : U M) :
    (J).iext ((J).iIri owlIntersectionOf) z s ↔
      (z = cls 4 ∧ (s = nil ∨ Cell s)) ∨ (z = cls 5 ∧ s = cls 15) := by
  change (I).iext (prop 27) z s ↔ _
  rw [prop_edge,ordinary (by decide),inter_mask]
  exact or_congr
    (and_congr (fixed z (cc 4) (by decide)) (or_congr (fixed s 45 (by decide)) Iff.rfl))
    (and_congr (fixed z (cc 5) (by decide)) (fixed s (cc 15) (by decide)))

theorem union (z s : U M) :
    (J).iext ((J).iIri owlUnionOf) z s ↔
      (z = cls 5 ∧ (s = nil ∨ s = cls 15)) ∨ (z = cls 4 ∧ Cell s) := by
  change (I).iext (prop 28) z s ↔ _
  rw [prop_edge,ordinary (by decide),union_mask]
  exact or_congr (and_congr (fixed z (cc 5) (by decide))
    (or_congr (fixed s 45 (by decide)) (fixed s (cc 15) (by decide))))
    (and_congr (fixed z (cc 4) (by decide)) Iff.rfl)

theorem disjointUnion (z s : U M) :
    (J).iext ((J).iIri owlDisjointUnionOf) z s ↔
      (z = cls 5 ∧ (s = nil ∨ s = cls 15)) ∨ (z = cls 4 ∧ s = cls 14) := by
  change (I).iext (prop 29) z s ↔ _
  rw [prop_edge,ordinary (by decide),disjoint_mask]
  exact or_congr (and_congr (fixed z (cc 5) (by decide))
    (or_congr (fixed s 45 (by decide)) (fixed s (cc 15) (by decide))))
    (and_congr (fixed z (cc 4) (by decide)) (fixed s (cc 14) (by decide)))

theorem members (z s : U M) :
    (J).iext ((J).iIri owlMembers) z s ↔
      (z = prop 24 ∧ s = nil) ∨ (z = cls 4 ∧ (s = cls 14 ∨ s = cls 15)) := by
  change (I).iext (prop 30) z s ↔ _
  rw [prop_edge,ordinary (by decide),members_mask]
  exact or_congr (and_congr (fixed z (pp 24) (by decide)) (fixed s 45 (by decide)))
    (and_congr (fixed z (cc 4) (by decide))
      (or_congr (fixed s (cc 14) (by decide)) (fixed s (cc 15) (by decide))))

private theorem entries {s : U M} {xs : List (U M)} (read : SeqIs J s xs)
    (other : s ≠ cls 15) : ∀ x ∈ xs, x = cls 4 := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨t,hd,tl,tail⟩ := read
    have head := ((first lit s x).mp hd).resolve_right (fun h => other h.1)
    refine List.forall_mem_cons.mpr ⟨head.2,ih tail ?_⟩
    rintro rfl
    rcases (rest lit _ _).mp tl with ⟨_,lt,succ⟩ | ⟨_,h⟩
    · change 40 = _ at succ
      omega
    · cases h

private theorem end_iff {s : U M} {xs : List (U M)} (read : SeqIs J s xs) :
    xs = [] ↔ s = nil := by
  cases xs with
  | nil => exact iff_of_true rfl read
  | cons x xs =>
    obtain ⟨_,hd,_,_⟩ := read
    apply iff_of_false (by simp)
    rintro rfl
    rcases (first lit _ _).mp hd with ⟨cell,_⟩ | ⟨eq,_⟩
    · exact cell.ne_nil rfl
    · cases eq

/-- The six connected cells repeat owl:Thing. A separate singleton
contains owl:Nothing. Neither terminal cell admits a longer reading. -/
theorem sequences {s : U M} {xs : List (U M)} (read : SeqIs J s xs) :
    (s = nil ∧ xs = []) ∨
    (Cell s ∧ Repeats (cls 4) xs ∧ (xs = [cls 4] ↔ s = cls 14)) ∨
    (s = cls 15 ∧ xs = [cls 5]) := by
  cases xs with
  | nil => exact .inl ⟨read,rfl⟩
  | cons x xs =>
    have same := entries lit read
    obtain ⟨t,hd,tl,tail⟩ := read
    rcases (first lit _ _).mp hd with ⟨cell,rfl⟩ | ⟨rfl,rfl⟩
    · refine .inr (.inl ⟨cell,fun x => ⟨same cell.ne_singleton x,by rintro rfl; simp⟩,?_⟩)
      simp only [List.cons.injEq,eq_self,true_and,end_iff lit tail]
      rcases (rest lit _ _).mp tl with ⟨_,lt,succ⟩ | ⟨last,rfl⟩
      · exact iff_of_false (by rintro rfl; change 45 = _ at succ; omega)
          (by rintro rfl; exact (Nat.lt_irrefl 39) lt)
      · exact iff_of_true rfl (last.resolve_right cell.ne_singleton)
    · refine .inr (.inr ⟨rfl,?_⟩)
      rcases (rest lit _ _).mp tl with ⟨_,lt,_⟩ | ⟨_,rfl⟩
      · exact ((by decide : ¬ (40 < 39)) lt).elim
      · rw [(end_iff lit tail).mpr rfl]

#print axioms sequences
#print axioms inter
#print axioms union
#print axioms disjointUnion
#print axioms members
end L4Factoidal.OWL.RdfBased.Model.Expanded.ClassList

/-
Lift the collection masks to the full domain and classify every
semantic sequence reading, including rdf:nil and the last cell.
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

def Cell (x : U M) := position (tag x)

theorem Cell.ne_nil {s : U M} (h : Cell s) : s ≠ nil := by
  intro e
  rw [e] at h
  exact (by decide +kernel : ¬ position 45) h

private theorem fixed (x : U M) (i : Point) (nd : dup i = false) :
    tag x = i ↔ x = .base i :=
  ⟨fun h => pin h (h.symm ▸ nd),by rintro rfl; rfl⟩

theorem first (s x : U M) :
    (J).iext ((J).iIri rdfFirst) s x ↔ Cell s ∧ x = cls 4 := by
  change (I).iext (prop 25) s x ↔ _
  rw [prop_edge,ordinary (by decide),head_mask]
  exact and_congr Iff.rfl (fixed x (cc 4) (by decide))

theorem rest (s t : U M) :
    (J).iext ((J).iIri rdfRest) s t ↔
    (34 ≤ (tag s).val ∧ (tag s).val < 39 ∧ (tag t).val = (tag s).val + 1) ∨
    (s = cls 14 ∧ t = nil) := by
  change (I).iext (prop 26) s t ↔ _
  rw [prop_edge,ordinary (by decide),rest_mask]
  exact or_congr Iff.rfl (and_congr (fixed s (cc 14) (by decide)) (fixed t 45 (by decide)))

theorem inter (z s : U M) :
    (J).iext ((J).iIri owlIntersectionOf) z s ↔ z = cls 4 ∧ (s = nil ∨ Cell s) := by
  change (I).iext (prop 27) z s ↔ _
  rw [prop_edge,ordinary (by decide),inter_mask]
  exact and_congr (fixed z (cc 4) (by decide)) (or_congr (fixed s 45 (by decide)) Iff.rfl)

theorem union (z s : U M) :
    (J).iext ((J).iIri owlUnionOf) z s ↔
      (z = cls 5 ∧ s = nil) ∨ (z = cls 4 ∧ Cell s) := by
  change (I).iext (prop 28) z s ↔ _
  rw [prop_edge,ordinary (by decide),union_mask]
  exact or_congr (and_congr (fixed z (cc 5) (by decide)) (fixed s 45 (by decide)))
    (and_congr (fixed z (cc 4) (by decide)) Iff.rfl)

theorem disjointUnion (z s : U M) :
    (J).iext ((J).iIri owlDisjointUnionOf) z s ↔
      (z = cls 5 ∧ s = nil) ∨ (z = cls 4 ∧ s = cls 14) := by
  change (I).iext (prop 29) z s ↔ _
  rw [prop_edge,ordinary (by decide),disjoint_mask]
  exact or_congr (and_congr (fixed z (cc 5) (by decide)) (fixed s 45 (by decide)))
    (and_congr (fixed z (cc 4) (by decide)) (fixed s (cc 14) (by decide)))

theorem members (z s : U M) :
    (J).iext ((J).iIri owlMembers) z s ↔
      (z = prop 24 ∧ s = nil) ∨ (z = cls 4 ∧ s = cls 14) := by
  change (I).iext (prop 30) z s ↔ _
  rw [prop_edge,ordinary (by decide),members_mask]
  exact or_congr (and_congr (fixed z (pp 24) (by decide)) (fixed s 45 (by decide)))
    (and_congr (fixed z (cc 4) (by decide)) (fixed s (cc 14) (by decide)))

private theorem entries {s : U M} {xs : List (U M)} (read : SeqIs J s xs) :
    ∀ x ∈ xs, x = cls 4 := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨t,hd,_,tail⟩ := read
    exact List.forall_mem_cons.mpr ⟨((first lit s x).mp hd).2,ih tail⟩

/-- There is only one possible terminal cell. Every other cell
with a reading has at least two entries, both denoting owl:Thing. -/
theorem sequences {s : U M} {xs : List (U M)} (read : SeqIs J s xs) :
    (s = nil ∧ xs = []) ∨ (Cell s ∧ Repeats (cls 4) xs ∧ (xs = [cls 4] ↔ s = cls 14)) := by
  have same := entries lit read
  cases xs with
  | nil => exact .inl ⟨read,rfl⟩
  | cons x xs =>
    obtain ⟨t,hd,tl,tail⟩ := read
    obtain ⟨cell,rfl⟩ := (first lit _ _).mp hd
    refine .inr ⟨cell,fun x => ⟨same x,by rintro rfl; simp⟩,?_⟩
    have end_iff : xs = [] ↔ t = nil := by
      cases xs with
      | nil => exact iff_of_true rfl tail
      | cons a xs =>
        obtain ⟨_,h,_,_⟩ := tail
        exact iff_of_false (by simp) ((first lit _ _).mp h).1.ne_nil
    simp only [List.cons.injEq,eq_self,true_and,end_iff]
    rcases (rest lit _ _).mp tl with ⟨_,lt,succ⟩ | ⟨rfl,rfl⟩
    · exact iff_of_false (by rintro rfl; change 45 = _ at succ; omega)
        (by rintro rfl; exact (Nat.lt_irrefl 39) lt)
    · exact iff_of_true rfl rfl

#print axioms sequences
#print axioms inter
#print axioms union
#print axioms disjointUnion
#print axioms members
end L4Factoidal.OWL.RdfBased.Model.Expanded.ClassList

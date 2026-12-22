/-
A deterministic presentation for an RDF graph with only resource
objects. This order is local to the rule client. It leaves blank-node
identifiers unchanged and has no role in the definition of a graph.
-/
import L4Factoidal.OWL.RdfBased.SharedRestrictionTransfer

namespace L4Factoidal.OWL.RdfBased.Legacy
open L4Factoidal.RDF SharedRestrictionCheck

private def key (t : Triple) : List String :=
  let ends := match t.o with
    | .iri u => ["I",u.val]
    | .bnode b => ["B",b]
    | _ => []
  match t.s with
  | .iri u => "I" :: u.val :: t.p.val :: ends
  | .bnode b => "B" :: b :: t.p.val :: ends

private theorem inj (x y : Triple) (hx : resourceOnly [x] = true)
    (hy : resourceOnly [y] = true) (eq : key x = key y) : x = y := by
  obtain ⟨s,⟨p,_⟩,o⟩ := x
  obtain ⟨t,⟨q,_⟩,u⟩ := y
  cases o <;> try contradiction
  all_goals cases u <;> try contradiction
  all_goals cases s <;> cases t <;>
    simp [key,Subtype.ext_iff] at eq ⊢ <;> exact eq

private def le (a b : Triple) := decide (key a ≤ key b)

private def unique : List Triple → List Triple
  | [] => []
  | a :: xs =>
    let ys := unique xs
    if a ∈ ys then ys else a :: ys

private theorem mem_unique (t : Triple) (xs : List Triple) : t ∈ unique xs ↔ t ∈ xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [unique]
    split
    · rename_i h
      rw [List.mem_cons,← ih]
      exact ⟨.inr,fun z => z.elim (fun e => e.symm ▸ h) id⟩
    · simp only [List.mem_cons,ih]

private theorem nodup_unique (xs : List Triple) : (unique xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [unique]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by assumption,ih⟩

def ordered (xs : List Triple) : List Triple := (unique xs).mergeSort le

@[simp] theorem mem_ordered (t : Triple) (xs : List Triple) : t ∈ ordered xs ↔ t ∈ xs := by
  rw [ordered,List.mem_mergeSort,mem_unique]

private theorem sorted (xs : List Triple) : (ordered xs).Pairwise (fun a b => le a b) := by
  apply List.pairwise_mergeSort
  · intro a b c ab bc
    simp only [le,decide_eq_true_eq] at *
    exact List.le_trans ab bc
  · intro a b
    simp only [le,Bool.or_eq_true,decide_eq_true_eq]
    exact List.le_total _ _

private theorem nodup (xs : List Triple) : (ordered xs).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (nodup_unique xs)

theorem resource_congr {xs ys : List Triple} (same : ∀ t, t ∈ xs ↔ t ∈ ys) :
    resourceOnly xs = resourceOnly ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [resourceOnly,List.all_eq_true,same]

private theorem sorted_eq {xs ys : List Triple}
    (same : ∀ t, t ∈ xs ↔ t ∈ ys) (res : resourceOnly xs = true)
    (nx : xs.Nodup) (ny : ys.Nodup)
    (sx : xs.Pairwise (fun a b => le a b)) (sy : ys.Pairwise (fun a b => le a b)) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact (List.not_mem_nil ((same y).mpr (by simp))).elim
  | cons x xs ih =>
    cases ys with
    | nil => exact (List.not_mem_nil ((same x).mp (by simp))).elim
    | cons y ys =>
      have rx := res
      have ry := (resource_congr same).symm.trans res
      simp only [resourceOnly,List.all_cons,Bool.and_eq_true] at rx ry
      obtain ⟨hx,sx⟩ := List.pairwise_cons.mp sx
      obtain ⟨hy,syTail⟩ := List.pairwise_cons.mp sy
      have eq : x = y := by
        by_cases e : x = y
        · exact e
        have ym := (List.mem_cons.mp ((same y).mpr (by simp))).resolve_left (Ne.symm e)
        have xm := (List.mem_cons.mp ((same x).mp (by simp))).resolve_left e
        apply inj x y
        · simpa [resourceOnly] using rx.1
        · simpa [resourceOnly] using ry.1
        · exact List.le_antisymm (of_decide_eq_true (hx _ ym)) (of_decide_eq_true (hy _ xm))
      subst y
      obtain ⟨ax,nx⟩ := List.nodup_cons.mp nx
      obtain ⟨ay,ny⟩ := List.nodup_cons.mp ny
      congr 1
      apply ih _ rx.2 nx ny sx syTail
      intro t
      by_cases e : t = x
      · subst t; simp [ax,ay]
      · simpa [e] using same t

theorem ordered_congr {xs ys : List Triple}
    (same : ∀ t, t ∈ xs ↔ t ∈ ys) (res : resourceOnly xs = true) : ordered xs = ordered ys :=
  sorted_eq (fun t => by simp only [mem_ordered,same])
    ((resource_congr (fun t => mem_ordered t xs)).trans res)
    (nodup _) (nodup _) (sorted _) (sorted _)

#print axioms mem_ordered
#print axioms ordered_congr
end L4Factoidal.OWL.RdfBased.Legacy

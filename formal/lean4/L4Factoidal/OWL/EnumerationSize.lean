/-
A counting lemma for OWL 2 Direct and RDF-Based Semantics.
The list contains denotations in an arbitrary domain, including
values from a datatype map. The two semantics supply their own
enumeration and distinctness conditions.
-/
import L4Factoidal.OWL.FiniteCardinality

namespace L4Factoidal.OWL.Direct
variable {α : Type} {P : α → Prop} {xs : List α}

private theorem minimal (h : ∀ ys, xs ⊆ ys → xs.length ≤ ys.length) : xs.Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    refine List.nodup_cons.mpr ⟨?_,ih ?_⟩
    · intro hit
      exact Nat.not_succ_le_self _ (h xs (List.cons_subset.mpr ⟨hit,List.Subset.refl _⟩))
    · intro ys sub
      exact Nat.le_of_succ_le_succ (h (x :: ys) (List.cons_subset_cons _ sub))

/-- A complete enumeration has one member per position exactly when
it has no repetitions. The upper bound holds even with repetitions. -/
theorem enumeration_size_iff (entries : ∀ x, P x ↔ x ∈ xs) :
    (AtLeast xs.length P ∧ ¬ AtLeast (xs.length+1) P) ↔ xs.Nodup := by
  constructor
  · intro size
    exact minimal fun ys sub =>
      atLeast_le_length ys (fun x hx => sub ((entries x).mp hx)) size.1
  · intro distinct
    rw [atLeast_iff_length xs distinct (fun x => (entries x).symm),
        atLeast_iff_length xs distinct (fun x => (entries x).symm)]
    omega

#print axioms enumeration_size_iff
end L4Factoidal.OWL.Direct

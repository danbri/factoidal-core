/-
Finite cardinality in OWL 2 Direct Semantics (2012), §2.2.3, Table 4.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

The predicates below may describe objects or data values. Only a
qualifying set needs a finite cover. The ambient domain may be infinite.
A cover may repeat values or include nonqualifying values.
-/
import L4Factoidal.OWL.DirectSpec

namespace L4Factoidal.OWL.Direct

variable {δ : Type} {P : δ → Prop} {n : Nat}

private theorem enumerate (h : AtLeast n P) :
    ∃ xs : List δ, xs.Nodup ∧ xs.length = n ∧ ∀ y ∈ xs, P y := by
  obtain ⟨f, inj, ok⟩ := h
  refine ⟨List.ofFn f, ?_, List.length_ofFn, ?_⟩
  · rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj lt e
    simp only [List.getElem_ofFn] at e
    exact Nat.ne_of_lt lt (congrArg Fin.val (inj _ _ e))
  · intro y hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
    exact ok i

/-- Any list covering all qualifying values gives an upper bound,
even if some entries denote the same value. -/
theorem atLeast_le_length (ys : List δ) (covers : ∀ y, P y → y ∈ ys)
    (h : AtLeast n P) : n ≤ ys.length := by
  obtain ⟨xs, nd, len, ok⟩ := enumerate h
  rw [← len]
  exact nd.length_le_of_subset fun y hy => covers y (ok y hy)

/-- If the bound is attained, every entry of the cover qualifies.
An extra entry outside the set would give n + 1 distinct values. -/
theorem atLeast_exhausts (f : Fin n → δ) (covers : ∀ y, P y → ∃ i, f i = y)
    (h : AtLeast n P) (i : Fin n) : P (f i) := by
  obtain ⟨xs, nd, len, ok⟩ := enumerate h
  apply Classical.byContradiction
  intro miss
  have fresh : f i ∉ xs := fun hy => miss (ok _ hy)
  have larger := List.nodup_cons.mpr ⟨fresh, nd⟩
  have sub : f i :: xs ⊆ List.ofFn f := by
    intro y hy
    apply List.mem_ofFn.mpr
    rcases List.mem_cons.mp hy with rfl | mem
    · exact ⟨i, rfl⟩
    · exact covers y (ok y mem)
  have bound := larger.length_le_of_subset sub
  rw [List.length_cons, len, List.length_ofFn] at bound
  exact Nat.lt_irrefl n bound

/-- A cover with n positions excludes n + 1 different fillers. -/
theorem not_atLeast_succ (f : Fin n → δ) (covers : ∀ y, P y → ∃ i, f i = y) :
    ¬ AtLeast (n+1) P := by
  intro h
  have bound := atLeast_le_length (List.ofFn f) (fun y hy => List.mem_ofFn.mpr (covers y hy)) h
  rw [List.length_ofFn] at bound
  exact Nat.lt_irrefl n bound

/-- An exact enumeration without repetition computes the cardinality.
Here equality is equality in the domain, including for data values. -/
theorem atLeast_iff_length (xs : List δ) (nd : xs.Nodup)
    (mem : ∀ a, a ∈ xs ↔ P a) (n : Nat) : AtLeast n P ↔ n ≤ xs.length := by
  refine ⟨atLeast_le_length xs (fun y => (mem y).mpr), fun le => ?_⟩
  refine ⟨fun i => xs[i.val]'(Nat.lt_of_lt_of_le i.isLt le), ?_, ?_⟩
  · rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem] at nd
    intro i j eq
    apply Fin.ext
    rcases Nat.lt_trichotomy i.val j.val with lt | e | gt
    · exact False.elim (nd _ _ _ _ lt eq)
    · exact e
    · exact False.elim (nd _ _ _ _ gt eq.symm)
  · exact fun i => (mem _).mp (List.getElem_mem _)

#print axioms atLeast_le_length
#print axioms atLeast_exhausts
#print axioms not_atLeast_succ
#print axioms atLeast_iff_length

end L4Factoidal.OWL.Direct

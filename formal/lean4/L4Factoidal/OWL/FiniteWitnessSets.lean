/-
A candidate interpretation can be checked from any enumeration of the
same axiom sets. The assignment budget depends on the number of distinct
labels, so duplicating a conclusion cannot exhaust it. These laws concern
verification. A heuristic producer may try different proposals.
-/
import L4Factoidal.OWL.FiniteCountermodels
import L4Factoidal.OWL.MappingReificationCheck

namespace L4Factoidal.OWL.Finite
open Struct
variable {n : Nat}

/-- All assignments on this support, extended by zero elsewhere. -/
theorem mem_assignments (xs : List String) (τ : String → Point n) :
    τ ∈ assignments n xs ↔ ∀ b, b ∉ xs → τ b = 0 := by
  induction xs generalizing τ with
  | nil =>
    simp only [assignments,List.mem_singleton,List.not_mem_nil,not_false_eq_true,
      forall_const]
    exact ⟨fun h b => congrFun h b, fun h => funext h⟩
  | cons a as ih =>
    rw [assignments,List.mem_flatMap]
    constructor
    · rintro ⟨x,_,mem⟩ b absent
      obtain ⟨σ,hs,rfl⟩ := List.mem_map.mp mem
      simp only [List.mem_cons,not_or] at absent
      exact (if_neg absent.1).trans ((ih σ).mp hs b absent.2)
    · intro ok
      let σ := fun b => if b = a then (0 : Point n) else τ b
      refine ⟨τ a,mem_points _,List.mem_map.mpr ⟨σ,(ih σ).mpr ?_,?_⟩⟩
      · intro b absent
        dsimp only [σ]
        split
        · rfl
        · rename_i ne
          exact ok b (by simp [ne,absent])
      · funext b
        by_cases eq : b = a <;> simp [eq,σ]

private theorem labels_perm {xs ys : List Axiom} (same : ∀ a, a ∈ xs ↔ a ∈ ys) :
    (labels xs).Perm (labels ys) := by
  apply (List.perm_ext_iff_of_nodup (Mapping.eraseDups_nodup _) (Mapping.eraseDups_nodup _)).mpr
  intro b
  simp only [List.mem_eraseDups,List.mem_flatMap,same]

namespace Model
variable (m : Model n) (limit : Nat)

theorem excludes_congr {xs ys : List Axiom} (same : ∀ a, a ∈ xs ↔ a ∈ ys) :
    m.excludes limit xs = m.excludes limit ys := by
  have perm := labels_perm same
  rw [Bool.eq_iff_iff]
  simp only [excludes,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    mem_assignments,perm.mem_iff,perm.length_eq,same]

theorem counterexample_congr {p p' q q' : List Axiom}
    (premise : ∀ a, a ∈ p ↔ a ∈ p') (goal : ∀ a, a ∈ q ↔ a ∈ q') :
    m.counterexample limit p q = m.counterexample limit p' q' := by
  rw [counterexample,counterexample,m.accepts_congr premise,m.excludes_congr limit goal]

#print axioms mem_assignments
#print axioms excludes_congr
#print axioms counterexample_congr
end Model
end L4Factoidal.OWL.Finite

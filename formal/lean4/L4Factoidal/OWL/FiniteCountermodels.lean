/-
Check failure of an OWL 2 entailment under Direct Semantics §§2.4–2.5.
A counterinterpretation satisfies all premise axioms simultaneously.
Every possible assignment on the conclusion's labels must fail. An
unsupported axiom cannot be used as evidence of failure.
-/
import L4Factoidal.OWL.DirectCountermodels
import L4Factoidal.OWL.FiniteWitness
import L4Factoidal.OWL.MappingApartCheck

namespace L4Factoidal.OWL.Finite
open Struct

variable {n : Nat} {V : Type} {D : DS.DatatypeMap V}

/-- Every occurrence of a given label in the conclusion gets the
same object. Different labels may map to the same object. -/
def assignments (n : Nat) : List String → List (String → Point n)
  | [] => [fun _ => 0]
  | a :: as => (points n).flatMap fun x =>
      (assignments n as).map fun σ => fun b => if b = a then x else σ b

private theorem assignments_cover (xs : List String) (σ : String → Point n) :
    ∃ τ ∈ assignments n xs, ∀ b ∈ xs, σ b = τ b := by
  induction xs with
  | nil => exact ⟨fun _ => 0,List.mem_singleton_self _,by simp⟩
  | cons a as ih =>
    obtain ⟨τ,mem,ok⟩ := ih
    refine ⟨fun b => if b = a then σ a else τ b,?_,?_⟩
    · exact List.mem_flatMap.mpr ⟨σ a,mem_points _,List.mem_map.mpr ⟨τ,mem,rfl⟩⟩
    · intro b hb
      dsimp only
      split
      · rename_i e; rw [e]
      · rename_i ne; exact ok b ((List.mem_cons.mp hb).resolve_left ne)

/-- This conservative support includes annotation labels. -/
def labels (xs : List Axiom) :=
  (xs.flatMap Mapping.Anonymous.labels).eraseDups

theorem cover (n : Nat) (xs : List Axiom) :
    DS.AssignmentCover (fun a => a ∈ xs) (fun τ => τ ∈ assignments n (labels xs)) := by
  intro σ
  obtain ⟨τ,mem,h⟩ := assignments_cover (labels xs) σ
  refine ⟨τ,mem,fun a ha b hb => h b ?_⟩
  exact List.mem_eraseDups.mpr
    (List.mem_flatMap.mpr ⟨a,ha,(Mapping.Anonymous.mem_labels b a).mpr hb⟩)

namespace Model
variable (m : Model n) (v : DS.Vocabulary D)

/-- Search bounds belong to the client. If a complete assignment cover
would exceed the budget, this interpretation yields no answer. -/
def excludes (maxAssignments : Nat) (xs : List Axiom) : Bool :=
  let bs := labels xs
  (n+1)^bs.length ≤ maxAssignments && (assignments n bs).all fun τ =>
    xs.any fun a => ({ m with anonymous := τ } : Model n).eval a == some false

theorem excludes_sound {xs : List Axiom} {limit : Nat}
    (scope : ∀ a ∈ xs, DS.Scope.axiom v a) (h : m.excludes limit xs = true) :
    ¬ (m.interpret v).Model (fun a => a ∈ xs) := by
  apply ((m.interpret v).rejects_iff scope (cover n xs)).mpr
  intro τ hτ
  simp only [excludes, Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq] at h
  obtain ⟨a,mem,fail⟩ := h.2 τ hτ
  have bad := (Model.eval_iff {m with anonymous := τ} v fail).mpr
  exact ⟨a,mem,fun ok => Bool.false_ne_true (bad ok)⟩

def counterexample (maxAssignments : Nat) (xs ys : List Axiom) :=
  m.accepts xs && m.excludes maxAssignments ys

theorem counterexample_sound {xs ys : List Axiom} {limit : Nat}
    (scope : ∀ a ∈ ys, DS.Scope.axiom v a)
    (h : m.counterexample limit xs ys = true) :
    ¬ DS.Entails v (fun a => a ∈ xs) (fun a => a ∈ ys) := by
  simp only [counterexample,Bool.and_eq_true] at h
  obtain ⟨premise,goal⟩ := h
  exact fun e => m.excludes_sound v scope goal
    (e _ _ _ ((m.interpret v).satisfies_model (m.satisfies v premise)))

#print axioms cover
#print axioms excludes_sound
#print axioms counterexample_sound

end Model
end L4Factoidal.OWL.Finite

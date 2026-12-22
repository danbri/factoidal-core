/-
OWL 2 Direct Semantics (2012), Tables 4, 6 and 10.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

A property can have a small range in an infinite object domain.
The bounds below concern distinct objects. Different individuals in
an enumeration may name the same object.
-/
import L4Factoidal.OWL.DirectModels
import L4Factoidal.OWL.FiniteCardinality

namespace L4Factoidal.OWL.DS.Interpretation
open Struct

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
    (I : Interpretation v Obj Data) {p : ObjPropExpr} {C : Obj → Prop}

/-- Every object in the range has itself as a predecessor, so inverse
functionality rules out every other predecessor. -/
theorem diagonal_of_inverseFunctional
    (unique : I.characteristic .inverseFunctional p)
    (inside : ∀ x y, I.op p x y → C y)
    (loops : ∀ y, C y → I.op p y y) :
    ∀ x y, I.op p x y → x = y :=
  fun x y h => unique x y y h (loops y (inside x y h))

theorem symmetric_of_diagonal (diag : ∀ x y, I.op p x y → x = y) :
    I.characteristic .symmetric p := by
  intro x y h
  cases diag x y h
  exact h

theorem transitive_of_diagonal (diag : ∀ x y, I.op p x y → x = y) :
    I.characteristic .transitive p := by
  intro x y z first second
  cases diag x y first
  exact second

theorem domain_of_symmetric (sym : I.characteristic .symmetric p)
    (inside : ∀ x y, I.op p x y → C y) : ∀ x y, I.op p x y → C x :=
  fun x y edge => inside y x (sym x y edge)

/-- On a path of length two the three objects cannot all be distinct.
A repeated adjacent endpoint gives the desired edge immediately. A
return to the start needs the loop there. -/
theorem transitive_of_symmetric_small_range
    (sym : I.characteristic .symmetric p)
    (inside : ∀ x y, I.op p x y → C y)
    (loops : ∀ y, C y → I.op p y y)
    (small : ¬ Direct.AtLeast 3 C) : I.characteristic .transitive p := by
  intro x y z first second
  have a := I.domain_of_symmetric sym inside x y first
  have b := inside x y first
  have c := inside y z second
  by_cases xy : x = y
  · subst y; exact second
  by_cases yz : y = z
  · subst z; exact first
  by_cases xz : x = z
  · subst z; exact loops x a
  let f : Fin 3 → Obj := fun i => if i.val = 0 then x else if i.val = 1 then y else z
  apply False.elim
  apply small
  refine ⟨f, ?_, ?_⟩
  · intro i j h
    unfold f at h
    apply Fin.ext
    split at h <;> split at h <;> grind
  · intro i
    unfold f
    split <;> first | assumption | split <;> assumption

/-- A list of representatives may cover the written individuals in
any order. The image of the representatives bounds the number of
objects even if their denotations coincide. -/
theorem oneOf_upper {is representatives : List Individual} {n : Nat}
    (cover : ∀ i ∈ is, i ∈ representatives)
    (many : Direct.AtLeast n (I.expr (.oneOf is))) :
    n ≤ representatives.length := by
  have bound := Direct.atLeast_le_length (representatives.map I.individual) (by
    intro y hy
    rw [expr] at hy
    obtain ⟨i,hi,rfl⟩ := hy
    exact List.mem_map_of_mem (cover i hi)) many
  simpa using bound

#print axioms diagonal_of_inverseFunctional
#print axioms symmetric_of_diagonal
#print axioms transitive_of_diagonal
#print axioms domain_of_symmetric
#print axioms transitive_of_symmetric_small_range
#print axioms oneOf_upper

end L4Factoidal.OWL.DS.Interpretation

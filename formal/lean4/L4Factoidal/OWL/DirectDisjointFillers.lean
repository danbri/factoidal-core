/-
OWL 2 Direct Semantics, second edition, Tables 4–6.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

An existential restriction supplies a successor in its filler class.
Pairwise disjointness of the fillers guarantees distinct objects
without naming them or assuming a finite domain.
-/
import L4Factoidal.OWL.DirectCardinalBounds

namespace L4Factoidal.OWL.DS.Interpretation
open Struct

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
    (I : Interpretation v Obj Data) {p q : ObjPropExpr} {x y : Obj}

/-- If the classes in a finite family are pairwise disjoint, each
realized by a p-successor at x, and each contained in the qualifier
when present, they give a qualified lower bound. -/
theorem minCard_of_disjoint_fillers {cs : List ClassExpr} {qual : Option ClassExpr}
    (existsEach : ∀ c ∈ cs, I.expr (.someValuesFrom p c) x)
    (apart : cs.Pairwise fun c d => ∀ z, I.expr c z → I.expr d z → False)
    (covered : ∀ c ∈ cs, ∀ z, I.expr c z → ∀ t ∈ qual, I.expr t z) :
    I.expr (.minCard cs.length p qual) x := by
  let atIndex (i : Fin cs.length) := cs.get i
  have witness (i : Fin cs.length) : ∃ z, I.op p x z ∧ I.expr (atIndex i) z := by
    simpa only [expr] using existsEach (atIndex i) (List.get_mem ..)
  let f (i : Fin cs.length) := Classical.choose (witness i)
  have spec (i : Fin cs.length) : I.op p x (f i) ∧ I.expr (atIndex i) (f i) :=
    Classical.choose_spec (witness i)
  have different (i j : Fin cs.length) (lt : i.val < j.val) : f i ≠ f j := by
    intro eq
    have hi := (spec i).2
    rw [eq] at hi
    exact List.pairwise_iff_getElem.mp apart i.val j.val i.isLt j.isLt lt _ hi (spec j).2
  rw [expr]
  refine ⟨f,?_,fun i => ⟨(spec i).1, covered _ (List.get_mem ..) _ (spec i).2⟩⟩
  intro i j eq
  rcases Nat.lt_trichotomy i.val j.val with lt | same | gt
  · exact (different i j lt eq).elim
  · exact Fin.ext same
  · exact (different j i gt eq.symm).elim

theorem exceeds_of_disjoint_fillers {cs : List ClassExpr} {n : Nat}
    (existsEach : ∀ c ∈ cs, I.expr (.someValuesFrom p c) x)
    (apart : cs.Pairwise fun c d => ∀ z, I.expr c z → I.expr d z → False)
    (bound : I.expr (.maxCard n p none) x) (large : n < cs.length) : False :=
  I.incompatible_bounds large
    (I.minCard_of_disjoint_fillers existsEach apart (fun _ _ _ _ _ h => by cases h)) bound

/-- At a child, a known inverse edge establishes an existential for
the whole membership theory of the parent. Its witness is that same
parent, even when parent and child coincide. -/
theorem predecessor_filler {cs : List ClassExpr} (all : ∀ c ∈ cs, I.expr c x)
    (edge : I.op p x y) (reverse : ∀ a b, I.op p a b → I.op q b a) :
    I.expr (.someValuesFrom q (.intersection cs)) y := by
  rw [expr]
  exact ⟨x, reverse _ _ edge, by rw [expr]; exact all⟩

#print axioms minCard_of_disjoint_fillers
#print axioms exceeds_of_disjoint_fillers
#print axioms predecessor_filler

end L4Factoidal.OWL.DS.Interpretation

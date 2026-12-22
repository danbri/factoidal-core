/-
OWL 2 Direct Semantics (2012), Tables 4–6.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Lower bounds add when the two families of qualifying successors
cannot intersect. The domain and the property extensions may be
infinite. None of the successors need be named.
-/
import L4Factoidal.OWL.DirectCardinalBounds

namespace L4Factoidal.OWL
open Struct Struct.Structural

/-- Concatenate the two injective witness families. Disjointness
prevents collisions between the first and second blocks of indices. -/
theorem Direct.AtLeast.add_of_disjoint {δ : Type} {P Q : δ → Prop} {n m : Nat}
    (left : AtLeast n P) (right : AtLeast m Q) (apart : ∀ x, P x → Q x → False) :
    AtLeast (n + m) (fun x => P x ∨ Q x) := by
  obtain ⟨f, fi, fp⟩ := left
  obtain ⟨g, gi, gq⟩ := right
  have ne (i : Fin n) (j : Fin m) : f i ≠ g j :=
    fun eq => apart _ (eq ▸ fp i) (gq j)
  let both (i : Fin (n + m)) :=
    if h : i.val < n then f ⟨i.val, h⟩ else g ⟨i.val - n, by omega⟩
  refine ⟨both, ?_, ?_⟩
  · intro i j eq
    unfold both at eq
    split at eq <;> split at eq
    · exact Fin.ext (congrArg (@Fin.val n) (fi _ _ eq))
    · exact (ne _ _ eq).elim
    · exact (ne _ _ eq.symm).elim
    · have same : i.val - n = j.val - n := congrArg Fin.val (gi _ _ eq)
      exact Fin.ext (by omega)
  · intro i
    unfold both
    split
    · exact .inl (fp _)
    · exact .inr (gq _)

namespace DS.Interpretation

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
    (I : Interpretation v Obj Data) {p q r : ObjPropExpr}

/-- Two range axioms and distinct operands of DisjointClasses force
disjoint object property extensions. The distinction is structural. -/
theorem disjoint_of_ranges {a b : ClassExpr} {cs : List ClassExpr}
    (left : ∀ x y, I.op p x y → I.expr a y)
    (right : ∀ x y, I.op q x y → I.expr b y)
    (dis : I.disjoint cs) (ha : a ∈ cs) (hb : b ∈ cs) (ne : classId a ≠ classId b) :
    ∀ x y, I.op p x y → I.op q x y → False :=
  fun x y l r => dis a ha b hb ne y ⟨left x y l, right x y r⟩

/-- Distinct subproperty witnesses give the sum as a lower bound
on the common superproperty. The two original qualifications may
differ. An optional conclusion qualifier must hold of every r-target. -/
theorem minCard_add_of_disjoint {n m : Nat} {x : Obj} {u w t : Option ClassExpr}
    (lo : I.expr (.minCard n p u) x) (ro : I.expr (.minCard m q w) x)
    (subL : ∀ x y, I.op p x y → I.op r x y)
    (subR : ∀ x y, I.op q x y → I.op r x y)
    (apart : ∀ x y, I.op p x y → I.op q x y → False)
    (range : ∀ x y, I.op r x y → ∀ c ∈ t, I.expr c y) :
    I.expr (.minCard (n + m) r t) x := by
  rw [expr] at lo ro ⊢
  have both := lo.add_of_disjoint ro (fun y l r => apart x y l.1 r.1)
  apply both.weaken (Nat.le_refl _)
  intro y hit
  have edge := hit.elim (fun h => subL x y h.1) (fun h => subR x y h.1)
  exact ⟨edge, range x y edge⟩

#print axioms Direct.AtLeast.add_of_disjoint
#print axioms disjoint_of_ranges
#print axioms minCard_add_of_disjoint

end DS.Interpretation
end L4Factoidal.OWL

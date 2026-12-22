/-
OWL 2 Direct Semantics (2012), Tables 1, 4, 5, 6.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

A set of requirements at one and the same successor. This distinguishes
a witness satisfying all the requirements from separate witnesses, one
for each requirement. No assumption of named witnesses or finite models.
-/
import L4Factoidal.OWL.DirectInverseTransfer

namespace L4Factoidal.OWL.DS.Interpretation
open Struct

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
    (I : Interpretation v Obj Data) {x y : Obj} {p q r : ObjPropExpr}
    {C E : ClassExpr → Prop} {a : ClassExpr}

/-- Existential restriction with an arbitrary set of conditions at
the chosen successor. The set can be empty or infinite. -/
def Together (x : Obj) (p : ObjPropExpr) (C : ClassExpr → Prop) : Prop :=
  ∃ y, I.op p x y ∧ ∀ c, C c → I.expr c y

theorem together_single :
    I.Together x p (· = a) ↔ I.expr (.someValuesFrom p a) x := by
  simp only [Together, forall_eq, expr]

theorem together_intersection (cs : List ClassExpr) :
    I.Together x p (· ∈ cs) ↔ I.expr (.someValuesFrom p (.intersection cs)) x := by
  simp only [Together,expr]

theorem together_strengthen (h : I.Together x p C)
    (f : ∀ y, I.op p x y → (∀ c, C c → I.expr c y) → ∀ e, E e → I.expr e y) :
    I.Together x p E := by
  obtain ⟨y,edge,all⟩ := h
  exact ⟨y,edge,f y edge all⟩

theorem together_some (h : I.Together x p C) (mem : C a) :
    I.expr (.someValuesFrom p a) x := by
  obtain ⟨y,edge,all⟩ := h
  rw [expr]
  exact ⟨y,edge,all a mem⟩

/-- If both relations are contained in a locally functional relation,
a single witness meets the combined requirements via both edges. -/
theorem together_common (h : I.Together x p C) (k : I.Together x q E)
    (left : ∀ y, I.op p x y → I.op r x y) (right : ∀ y, I.op q x y → I.op r x y)
    (one : ∀ u w, I.op r x u → I.op r x w → u = w) :
    ∃ y, I.op p x y ∧ I.op q x y ∧ ∀ a, C a ∨ E a → I.expr a y := by
  obtain ⟨y,pEdge,cs⟩ := h
  obtain ⟨z,qEdge,es⟩ := k
  have eq := one _ _ (left _ pEdge) (right _ qEdge)
  subst z
  exact ⟨y,pEdge,qEdge,fun c hc => hc.elim (cs c) (es c)⟩

/-- Consequences going back to the source do not require naming or
choosing a canonical representative of the successor. -/
theorem together_return (h : I.Together x p C)
    (back : ∀ y, I.op p x y → I.op q y x)
    (f : ∀ y, I.op q y x → (∀ c, C c → I.expr c y) → I.expr a x) :
    I.expr a x := by
  obtain ⟨y,edge,all⟩ := h
  exact f y (back y edge) all

theorem together_inverse (h : I.Together x p C)
    (all : C (.allValuesFrom p.converse a)) : I.expr a x :=
  I.together_return h (fun y e => (I.converse_iff p x y).mp e)
    (fun _ edge cs => I.along_all (cs _ all) edge)

#print axioms together_intersection
#print axioms together_common
#print axioms together_return
#print axioms together_inverse
end L4Factoidal.OWL.DS.Interpretation

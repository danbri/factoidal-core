/-
OWL 2 Direct Semantics, second edition (2012), Tables 1, 4 and 6.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Restrictions apply to edges of the interpretation in either direction.
An object supplied by an existential need not have a name. None of
these results bounds the domain or assumes that a path is simple.
-/
import L4Factoidal.OWL.DirectSharedSuccessor

namespace L4Factoidal.OWL

/-- Structural §6.1 allows inverse expressions only on a named property.
Taking the converse of such an expression gives the underlying property. -/
def Struct.ObjPropExpr.converse : Struct.ObjPropExpr → Struct.ObjPropExpr
  | .prop p => .inverse p
  | .inverse p => .prop p

namespace DS.Interpretation
open Struct

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
    (I : Interpretation v Obj Data) {p q : ObjPropExpr} {x y : Obj} {c d : ClassExpr}

theorem converse_iff (p : ObjPropExpr) (x y : Obj) :
    I.op p x y ↔ I.op p.converse y x := by
  cases p <;> rfl

theorem transitive_of_converse (inv : ∀ x y, I.op p x y ↔ I.op q y x)
    (tr : I.characteristic .transitive q) : I.characteristic .transitive p :=
  fun x y z xy yz => (inv x z).mpr (tr z y x ((inv y z).mp yz) ((inv x y).mp xy))

theorem universal_filler (edge : I.op p x y) (all : I.expr (.allValuesFrom p c) x) :
    I.expr c y := by
  rw [expr] at all
  exact all y edge

/-- A transitive edge transports the entire universal restriction,
so every further successor receives the same qualification. -/
theorem transitive_universal (tr : I.characteristic .transitive p)
    (edge : I.op p x y) (all : I.expr (.allValuesFrom p c) x) :
    I.expr (.allValuesFrom p c) y := by
  rw [expr] at all ⊢
  exact fun z yz => all z (tr x y z edge yz)

/-- A local bound of one suffices to transfer a requirement to the
known endpoint. Without the bound the witness can be a different object. -/
theorem unique_filler (one : I.expr (.maxCard 1 p none) x)
    (edge : I.op p x y) (someC : I.expr (.someValuesFrom p c) x) : I.expr c y :=
  I.along_common_superproperty (fun _ _ => id) (fun _ _ => id)
    ((I.objectMaxOne_iff p x).mp one) edge someC

/-- Every possible witness for an existential can impose a restriction
back on the source. In particular q can be an inverse of a superproperty
of p. The witness remains local to this implication. -/
theorem inverse_universal_consequence
    (back : ∀ x y, I.op p x y → I.op q y x)
    (inc : ∀ y, I.expr c y → I.expr (.allValuesFrom q d) y)
    (someC : I.expr (.someValuesFrom p c) x) : I.expr d x := by
  rw [expr] at someC
  obtain ⟨y,edge,cy⟩ := someC
  exact I.universal_filler (back x y edge) (inc y cy)

theorem inverse_unique_consequence
    (back : ∀ x y, I.op p x y → I.op q y x)
    (one : ∀ y, I.expr c y → I.expr (.maxCard 1 q none) y)
    (inc : ∀ y, I.expr c y → I.expr (.someValuesFrom q d) y)
    (someC : I.expr (.someValuesFrom p c) x) : I.expr d x := by
  rw [expr] at someC
  obtain ⟨y,edge,cy⟩ := someC
  exact I.unique_filler (one y cy) (back x y edge) (inc y cy)

#print axioms converse_iff
#print axioms transitive_of_converse
#print axioms universal_filler
#print axioms transitive_universal
#print axioms unique_filler
#print axioms inverse_universal_consequence
#print axioms inverse_unique_consequence

end DS.Interpretation
end L4Factoidal.OWL

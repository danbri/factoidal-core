/-
OWL 2 Direct Semantics, Tables 1, 4, 6 and 7.
https://www.w3.org/TR/2009/REC-owl2-direct-semantics-20091027/
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

These are satisfaction laws in a fixed interpretation. The bounds
count distinct objects or data values and allow empty sets of fillers.
Whether the structural restrictions of OWL 2 DL admit a particular
property expression in a cardinality restriction is a separate question.
-/
import L4Factoidal.OWL.DirectInverseTransfer
import L4Factoidal.OWL.DirectDataUniqueness

namespace L4Factoidal.OWL.DS.Interpretation
open L4Factoidal.RDF Struct

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
    (I : Interpretation v Obj Data)

/-- Only successors satisfying the specified class expression count. -/
theorem objectMaxOne_qualified (p : ObjPropExpr) (c : ClassExpr) (x : Obj) :
    I.expr (.maxCard 1 p (some c)) x ↔
      ∀ y z, I.op p x y → I.expr c y → I.op p x z → I.expr c z → y = z := by
  simp [expr]
  constructor
  · exact fun bound _ _ xy cy xz cz => Direct.AtLeast.unique bound ⟨xy,cy⟩ ⟨xz,cz⟩
  · rintro unique ⟨f,inj,all⟩
    exact (by decide : (0 : Fin 2) ≠ 1)
      (inj 0 1 (unique _ _ (all 0).1 (all 0).2 (all 1).1 (all 1).2))

/-- Table 6 tests every subject, including objects outside NAMED. -/
theorem functionalObjectProperty_iff_maxOne (ann : List Annotation) (p : ObjPropExpr) :
    I.holds (.objectPropertyCharacteristic ann .functional p) ↔
      ∀ x, I.expr (.maxCard 1 p none) x := by
  simp only [holds,characteristic,I.objectMaxOne_iff]

/-- Inverse functionality counts predecessors at each target. -/
theorem inverseFunctional_iff_converse (p : ObjPropExpr) :
    I.characteristic .inverseFunctional p ↔ I.characteristic .functional p.converse := by
  constructor
  · exact fun h z x y zx zy =>
      h x y z ((I.converse_iff p x z).mpr zx) ((I.converse_iff p y z).mpr zy)
  · exact fun h x y z xz yz =>
      h z x y ((I.converse_iff p x z).mp xz) ((I.converse_iff p y z).mp yz)

theorem inverseFunctionalObjectProperty_iff_maxOne (ann : List Annotation) (p : ObjPropExpr) :
    I.holds (.objectPropertyCharacteristic ann .inverseFunctional p) ↔
      ∀ x, I.expr (.maxCard 1 p.converse none) x :=
  (I.inverseFunctional_iff_converse p).trans (I.functionalObjectProperty_iff_maxOne ann p.converse)

variable {p : ObjPropExpr} {d : WfIri} {n : Nat}

/-- A positive bound can be weakened to count any subset of the fillers. -/
theorem maxCard_of_functional (h : I.characteristic .functional p) (positive : 1 ≤ n)
    (q : Option ClassExpr) (x : Obj) : I.expr (.maxCard n p q) x := by
  have one := (I.objectMaxOne_iff p x).mpr (h x)
  rw [expr] at one ⊢
  exact fun many => one (many.weaken (Nat.succ_le_succ positive) (fun _ a => ⟨a.1,by simp⟩))

theorem maxCard_of_inverseFunctional (h : I.characteristic .inverseFunctional p)
    (positive : 1 ≤ n) (q : Option ClassExpr) (x : Obj) :
    I.expr (.maxCard n p.converse q) x :=
  I.maxCard_of_functional ((I.inverseFunctional_iff_converse p).mp h) positive q x

/-- The unique data value can have several lexical forms. -/
theorem dataMaxCard_of_functional {ann : List Annotation}
    (h : I.holds (.functionalDataProperty ann d)) (positive : 1 ≤ n)
    (q : Option DataRange) (x : Obj) : I.expr (.dataMaxCard n d q) x := by
  have one := (I.functionalDataProperty_iff_maxOne ann d).mp h x
  rw [expr] at one ⊢
  exact fun many => one (many.weaken (Nat.succ_le_succ positive) (fun _ a => ⟨a.1,by simp⟩))

/-- A range axiom guarantees the qualifier includes every successor.
Without this premise a qualified bound can omit additional successors. -/
theorem functionalObjectProperty_iff_qualified (ann : List Annotation)
    {α : List Annotation} {c : ClassExpr} (covers : I.holds (.objectPropertyRange α p c)) :
    I.holds (.objectPropertyCharacteristic ann .functional p) ↔
      ∀ x, I.expr (.maxCard 1 p (some c)) x := by
  refine ⟨fun h => I.maxCard_of_functional h (by decide) _,?_⟩
  intro bound x y z xy xz
  exact (I.objectMaxOne_qualified p c x).mp (bound x) y z xy (covers x y xy) xz (covers x z xz)

/-- For a converse property the domain qualifier covers every predecessor. -/
theorem inverseFunctionalObjectProperty_iff_qualified (ann : List Annotation)
    {α : List Annotation} {c : ClassExpr} (covers : I.holds (.objectPropertyDomain α p c)) :
    I.holds (.objectPropertyCharacteristic ann .inverseFunctional p) ↔
      ∀ x, I.expr (.maxCard 1 p.converse (some c)) x := by
  have range : I.holds (.objectPropertyRange α p.converse c) :=
    fun x y xy => covers y x ((I.converse_iff p y x).mpr xy)
  exact (I.inverseFunctional_iff_converse p).trans
    (I.functionalObjectProperty_iff_qualified ann range)

/-- As for object properties, the reverse implication uses coverage
of all values by the specified data range. -/
theorem functionalDataProperty_iff_qualified (ann : List Annotation)
    {α : List Annotation} {r : DataRange} (covers : I.holds (.dataPropertyRange α d r)) :
    I.holds (.functionalDataProperty ann d) ↔
      ∀ x, I.expr (.dataMaxCard 1 d (some r)) x := by
  refine ⟨fun h => I.dataMaxCard_of_functional h (by decide) _,?_⟩
  intro bound x y z xy xz
  have all (u : Data) (e : I.dp d x u) : I.dataFillers x d (some r) u :=
    ⟨e,by simpa using covers x u e⟩
  exact (I.dataMaxOne_iff_unique d (some r) x).mp (bound x) y z (all y xy) (all z xz)

#print axioms objectMaxOne_qualified
#print axioms functionalObjectProperty_iff_maxOne
#print axioms inverseFunctional_iff_converse
#print axioms inverseFunctionalObjectProperty_iff_maxOne
#print axioms maxCard_of_functional
#print axioms maxCard_of_inverseFunctional
#print axioms dataMaxCard_of_functional
#print axioms functionalObjectProperty_iff_qualified
#print axioms inverseFunctionalObjectProperty_iff_qualified
#print axioms functionalDataProperty_iff_qualified
end L4Factoidal.OWL.DS.Interpretation

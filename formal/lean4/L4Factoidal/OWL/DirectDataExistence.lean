/-
OWL 2 Direct Semantics (2012), Table 4.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

The existence of a data value is independent of whether the data domain
is finite. A qualified bound counts only values in the data range.
-/
import L4Factoidal.OWL.DirectExpressions

namespace L4Factoidal.OWL.DS.Interpretation
open L4Factoidal.RDF Struct

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
  (I : Interpretation v Obj Data)

theorem dataMinZero (p : WfIri) (r : Option DataRange) (x : Obj) :
    I.expr (.dataMinCard 0 p r) x := by
  rw [expr]
  exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩

theorem dataMinOne (p : WfIri) (r : Option DataRange) (x : Obj) :
    I.expr (.dataMinCard 1 p r) x ↔ ∃ y, I.dataFillers x p r y := by
  rw [expr]
  constructor
  · rintro ⟨f, _, h⟩
    exact ⟨f 0, h 0⟩
  · rintro ⟨y, h⟩
    exact ⟨fun _ => y, fun _ _ _ => Subsingleton.elim _ _, fun _ => h⟩

theorem dataSome_iff_minOne (p : WfIri) (r : DataRange) (x : Obj) :
    I.expr (.dataSomeValuesFrom [p] r) x ↔ I.expr (.dataMinCard 1 p (some r)) x := by
  rw [I.dataMinOne]
  simp [expr, dataFillers]

theorem dataMaxZero (p : WfIri) (r : Option DataRange) (x : Obj) :
    I.expr (.dataMaxCard 0 p r) x ↔ ¬ I.expr (.dataMinCard 1 p r) x := by
  rw [expr, expr]

theorem dataExactlyZero (p : WfIri) (r : Option DataRange) (x : Obj) :
    I.expr (.dataExactCard 0 p r) x ↔ I.expr (.dataMaxCard 0 p r) x := by
  have lo := I.dataMinZero p r x
  rw [expr] at lo
  rw [expr, expr]
  exact and_iff_right lo

#print axioms dataMinZero
#print axioms dataMinOne
#print axioms dataSome_iff_minOne
#print axioms dataMaxZero
#print axioms dataExactlyZero
end L4Factoidal.OWL.DS.Interpretation

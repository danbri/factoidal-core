/-
OWL 2 Direct Semantics (2012), Tables 4 and 7.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

An upper bound of one constrains the data values of a particular
subject. For a qualified restriction only the qualifying values must
coincide. Functionality imposes the unqualified bound at every object.
-/
import L4Factoidal.OWL.DirectImplications

namespace L4Factoidal.OWL.DS.Interpretation
open L4Factoidal.RDF Struct

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
    (I : Interpretation v Obj Data)

theorem dataMaxOne_iff_unique (p : WfIri) (r : Option DataRange) (x : Obj) :
    I.expr (.dataMaxCard 1 p r) x ↔
      ∀ u w, I.dataFillers x p r u → I.dataFillers x p r w → u = w := by
  rw [expr]
  constructor
  · exact fun bound _ _ => Direct.AtLeast.unique bound
  · rintro unique ⟨f,injective,qualifies⟩
    have eq := injective 0 1 (unique _ _ (qualifies 0) (qualifies 1))
    exact (by decide : (0 : Fin 2) ≠ 1) eq

theorem dataMaxOne_unqualified (p : WfIri) (x : Obj) :
    I.expr (.dataMaxCard 1 p none) x ↔
      ∀ u w, I.dp p x u → I.dp p x w → u = w := by
  simp [I.dataMaxOne_iff_unique, dataFillers]

theorem functionalDataProperty_iff_maxOne (ann : List Annotation) (p : WfIri) :
    I.holds (.functionalDataProperty ann p) ↔
      ∀ x, I.expr (.dataMaxCard 1 p none) x := by
  simp only [holds, I.dataMaxOne_unqualified]

#print axioms dataMaxOne_iff_unique
#print axioms dataMaxOne_unqualified
#print axioms functionalDataProperty_iff_maxOne
end L4Factoidal.OWL.DS.Interpretation

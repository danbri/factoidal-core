/-
The structural operand set and its image can have different sizes.
These are consequences for an interpretation, independent of whether
a particular surface presentation passes structural validation.
-/
import L4Factoidal.OWL.DirectEnumerationSize

namespace L4Factoidal.OWL.DS.DirectEnumerationSizeTests
open L4Factoidal.RDF Struct

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
  (I : Interpretation v Obj Data)

theorem repeated (a d : Individual) (ne : a ≠ d) :
    (Direct.AtLeast 2 (I.expr (.oneOf [a,d,a])) ∧
      ¬ Direct.AtLeast 3 (I.expr (.oneOf [a,d,a]))) ↔
      I.holds (.differentIndividuals [] [a,d,a]) := by
  apply I.objectOneOf_size (ys := [d,a])
  · simp [Ne.symm ne]
  · intro b
    simp only [List.mem_cons,List.not_mem_nil]
    grind

theorem coDenoting (a d : Individual) (ne : a ≠ d) (eq : I.individual a = I.individual d) :
    ¬ I.holds (.differentIndividuals [] [a,d]) := by
  intro h
  exact h a (by simp) d (by simp) ne eq

theorem equalValues (a b : WfLiteral) (eq : I.literal a = I.literal b) :
    ¬ (Direct.AtLeast 2 (I.range (.oneOf [a,b])) ∧
        ¬ Direct.AtLeast 3 (I.range (.oneOf [a,b]))) := by
  intro size
  have unique := (I.dataOneOf_size [a,b]).mp size
  simp [eq] at unique

#print axioms repeated
#print axioms coDenoting
#print axioms equalValues
end L4Factoidal.OWL.DS.DirectEnumerationSizeTests

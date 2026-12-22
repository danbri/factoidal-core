/-
OWL 2 Direct Semantics, second edition (11 December 2012), Tables 1, 6 and 10.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

A path through assertions suffices for a chain in the interpretation.
The witnesses here are structural individuals. A chain in a model may
also go through objects for which no assertion was written.
-/
import L4Factoidal.OWL.DirectModels
import L4Factoidal.OWL.GlobalRoles

namespace L4Factoidal.OWL.DS
open Struct

/-- One assertion in either orientation, independently of annotations. -/
def AssertedStep (O : Ontology) (p : ObjPropExpr) (a b : Individual) : Prop :=
  (∃ anns, O (.objectPropertyAssertion anns p a b)) ∨
  (∃ anns, O (.objectPropertyAssertion anns (DL.inv p) b a))

/-- The axiom closure is a set. The property sequence preserves order and
repetitions. The same assertion may witness arbitrarily many steps. -/
def AssertedPath (O : Ontology) : List ObjPropExpr → Individual → Individual → Prop
  | [], a, b => a = b
  | p :: ps, a, b => ∃ c, AssertedStep O p a c ∧ AssertedPath O ps c b

namespace Interpretation
variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
    (I : Interpretation v Obj Data) {O : Ontology} {a b : Individual} {p : ObjPropExpr}

/-- Structural Specification §11.1, INV, interpreted by Table 1. -/
theorem op_inv (p : ObjPropExpr) (x y : Obj) :
    I.op (DL.inv p) x y ↔ I.op p y x := by
  cases p <;> rfl

theorem asserted_step (sat : I.Satisfies O) (step : AssertedStep O p a b) :
    I.op p (I.individual a) (I.individual b) := by
  rcases step with ⟨_, h⟩ | ⟨_, h⟩
  · exact sat _ h
  · exact (I.op_inv p _ _).mp (sat _ h)

/-- One fixed assignment interprets every occurrence of an anonymous
individual. Distinct individuals need not denote distinct objects. -/
theorem asserted_chain (sat : I.Satisfies O) {ps : List ObjPropExpr}
    (path : AssertedPath O ps a b) : I.chain ps (I.individual a) (I.individual b) := by
  induction ps generalizing a with
  | nil => exact congrArg I.individual (show a = b from path)
  | cons p ps ih =>
    obtain ⟨c, first, rest⟩ := path
    exact ⟨I.individual c, I.asserted_step sat first, ih rest⟩

/-- SubObjectPropertyOf applies to any such path, including a simple
inclusion with one step. -/
theorem chain_assertion (sat : I.Satisfies O) {anns : List Annotation} {sub : SubObjProp}
    (rule : O (.subObjectPropertyOf anns sub p))
    (path : AssertedPath O (Structural.subOperands sub) a b) (tags : List Annotation) :
    I.holds (.objectPropertyAssertion tags p a b) :=
  sat _ rule _ _ (I.asserted_chain sat path)

#print axioms chain_assertion

end Interpretation
end L4Factoidal.OWL.DS

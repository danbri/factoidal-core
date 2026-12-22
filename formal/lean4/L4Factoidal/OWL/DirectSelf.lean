/-
OWL 2 Direct Semantics (2012), Tables 3–5 and 10, §§2.4–2.5.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Disjointness with ObjectHasSelf excludes loops at each member of
the other class. An inverse property has exactly the same loops.
-/
import L4Factoidal.OWL.DirectModels
import L4Factoidal.OWL.DirectExpressionLaws

namespace L4Factoidal.OWL.DS
open L4Factoidal.RDF Struct Struct.Structural

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
    {cs : List ClassExpr} {c d : ClassExpr} {p q : ObjPropExpr}

def selfProperty : ObjPropExpr → WfIri
  | .prop i | .inverse i => i

theorem Interpretation.disjoint_no_self (I : Interpretation v Obj Data)
    (dis : I.disjoint cs) (hc : c ∈ cs) (hp : .hasSelf p ∈ cs)
    (distinct : classId c ≠ classId (.hasSelf p))
    (same : selfProperty p = selfProperty q)
    {x : Obj} (member : I.expr c x) : ¬ I.op q x x := by
  intro edge
  apply dis c hc (.hasSelf p) hp distinct x
  refine ⟨member, ?_⟩
  rw [expr]
  cases p <;> cases q <;> simp only [selfProperty] at same <;> subst_vars <;> exact edge

/-- One anonymous assignment must satisfy all three axioms. The
individual can be named or anonymous. -/
theorem self_conflict (v : Vocabulary D) {O : Ontology} {s : Individual}
    {α β γ : List Annotation}
    (dis : O (.disjointClasses α cs)) (hc : c ∈ cs) (hp : .hasSelf p ∈ cs)
    (distinct : classId c ≠ classId (.hasSelf p))
    (fact : O (.classAssertion β d s)) (sameClass : classId c = classId d)
    (edge : O (.objectPropertyAssertion γ q s s))
    (same : selfProperty p = selfProperty q) : ¬ Satisfiable v O := by
  rintro ⟨_,_,I,σ,h⟩
  apply (I.reassign σ).disjoint_no_self (h _ dis) hc hp distinct same _ (h _ edge)
  rw [(I.reassign σ).expr_congr sameClass]
  exact h _ fact

#print axioms Interpretation.disjoint_no_self
#print axioms self_conflict
end L4Factoidal.OWL.DS

/-
OWL 2 Direct Semantics §§2.2–2.5, Tables 4–6 (2012).
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Relations between range and domain axioms and class restrictions in
arbitrary interpretations. The same individual assignment is used on
both sides of each equivalence, including inside the class expressions.
-/
import L4Factoidal.OWL.DirectModels

namespace L4Factoidal.OWL.DS
open Struct

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}

namespace Interpretation
variable (I : Interpretation v Obj Data)

/-- Table 4 and Table 5. A universal restriction transfers membership
from the subject of an edge to its target. It need not supply an edge. -/
theorem sub_all_iff (ann : List Annotation) (a : ClassExpr) (p : ObjPropExpr) (b : ClassExpr) :
    I.holds (.subClassOf ann a (.allValuesFrom p b)) ↔
      ∀ x y, I.op p x y → I.expr a x → I.expr b y := by
  simp only [holds, expr]
  exact ⟨fun h x y edge ha => h x ha y edge, fun h x ha y edge => h x y edge ha⟩

/-- Table 4 and Table 5. With an existential on the left, a qualifying
target supplies the required witness for membership of the subject. -/
theorem some_sub_iff (ann : List Annotation) (p : ObjPropExpr) (a b : ClassExpr) :
    I.holds (.subClassOf ann (.someValuesFrom p a) b) ↔
      ∀ x y, I.op p x y → I.expr a y → I.expr b x := by
  simp only [holds, expr]
  constructor
  · exact fun h x y edge ha => h x ⟨y,edge,ha⟩
  · rintro h x ⟨y,edge,ha⟩
    exact h x y edge ha

private theorem top_member (x : Obj) : I.expr (.cls DS.thing) x := by
  rw [expr]
  exact I.thing x

/-- The range condition is a universal restriction on owl:Thing. -/
theorem range_iff_all (ann ann' : List Annotation) (p : ObjPropExpr) (c : ClassExpr) :
    I.holds (.objectPropertyRange ann p c) ↔
      I.holds (.subClassOf ann' (.cls DS.thing) (.allValuesFrom p c)) := by
  rw [I.sub_all_iff, holds]
  exact ⟨fun h x y edge _ => h x y edge, fun h x y edge => h x y edge (I.top_member x)⟩

/-- The domain condition is a superclass of the subjects having at
least one successor under the property. -/
theorem domain_iff_some (ann ann' : List Annotation) (p : ObjPropExpr) (c : ClassExpr) :
    I.holds (.objectPropertyDomain ann p c) ↔
      I.holds (.subClassOf ann' (.someValuesFrom p (.cls DS.thing)) c) := by
  rw [I.some_sub_iff, holds]
  exact ⟨fun h x y edge _ => h x y edge, fun h x y edge => h x y edge (I.top_member y)⟩

theorem equivalent_sub {ann : List Annotation} {cs : List ClassExpr} {a b : ClassExpr}
    (h : I.holds (.equivalentClasses ann cs)) (ha : a ∈ cs) (hb : b ∈ cs) :
    I.holds (.subClassOf [] a b) :=
  fun x => (h a ha b hb x).mp

end Interpretation

/-- Replacing one axiom preserves the whole theory, even where a
second axiom shares an anonymous individual with it. -/
private theorem replace_single (v : Vocabulary D) (O : Ontology) (a b : Axiom)
    (same : ∀ {U W : Type} (I : Interpretation v U W), I.holds a ↔ I.holds b) :
    Equivalent v (fun c => O c ∨ c = a) (fun c => O c ∨ c = b) := by
  constructor
  · rintro _ _ J ⟨σ,sat⟩
    refine ⟨σ,?_⟩
    rintro c (hc | rfl)
    · exact sat _ (.inl hc)
    · exact (same (J.reassign σ)).mp (sat _ (.inr rfl))
  · rintro _ _ J ⟨σ,sat⟩
    refine ⟨σ,?_⟩
    rintro c (hc | rfl)
    · exact sat _ (.inl hc)
    · exact (same (J.reassign σ)).mpr (sat _ (.inr rfl))

theorem range_equivalent (v : Vocabulary D) (O : Ontology) (ann ann' : List Annotation)
    (p : ObjPropExpr) (c : ClassExpr) :
    Equivalent v (fun a => O a ∨ a = .objectPropertyRange ann p c)
      (fun a => O a ∨ a = .subClassOf ann' (.cls DS.thing) (.allValuesFrom p c)) :=
  replace_single v O _ _ (fun I => I.range_iff_all ann ann' p c)

theorem domain_equivalent (v : Vocabulary D) (O : Ontology) (ann ann' : List Annotation)
    (p : ObjPropExpr) (c : ClassExpr) :
    Equivalent v (fun a => O a ∨ a = .objectPropertyDomain ann p c)
      (fun a => O a ∨ a = .subClassOf ann' (.someValuesFrom p (.cls DS.thing)) c) :=
  replace_single v O _ _ (fun I => I.domain_iff_some ann ann' p c)

#print axioms range_equivalent
#print axioms domain_equivalent

end L4Factoidal.OWL.DS

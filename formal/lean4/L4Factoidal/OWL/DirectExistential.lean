/-
OWL 2 Direct Semantics §§2.2, 2.3.6–2.5 (2012), Tables 4 and 10.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/
-/
import L4Factoidal.OWL.DirectLocality

namespace L4Factoidal.OWL.DS.Interpretation
open Struct L4Factoidal.RDF

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
    (I : Interpretation v Obj Data)

/-- The filler owl:Thing places no restriction on the successor. -/
theorem some_thing_iff (ann : List Annotation) (p : ObjPropExpr) (a : WfIri) :
    I.holds (.classAssertion ann (.someValuesFrom p (.cls DS.thing)) (.named a)) ↔
      ∃ y, I.op p (I.named a) y := by
  rw [holds, expr, individual]
  constructor
  · rintro ⟨y,hy,_⟩
    exact ⟨y,hy⟩
  · rintro ⟨y,hy⟩
    refine ⟨y,hy,?_⟩
    rw [expr]
    exact I.thing y

/-- In the presence of arbitrary other axioms, replace an existential
class assertion by an edge and a filler assertion using a fresh anonymous
individual. The two new assertions share a witness. Other anonymous
individuals retain their original assignment, including in the filler. -/
theorem fresh_successor_iff {O : DS.Ontology} {S : String → Prop}
    {b : String} {c : ClassExpr} (a : WfIri) (p : ObjPropExpr)
    (α β γ : List Annotation)
    (scope : ∀ ax, O ax → Scope.axiom (Scope.localVocab v S) ax)
    (filler : Scope.expr (Scope.localVocab v S) c) (fresh : ¬ S b) :
    I.Model (fun ax => O ax ∨ ax = .classAssertion α (.someValuesFrom p c) (.named a)) ↔
    I.Model (fun ax => O ax ∨ ax = .objectPropertyAssertion β p (.named a) (.anon b) ∨
      ax = .classAssertion γ c (.anon b)) := by
  constructor
  · rintro ⟨σ,h⟩
    have existsY := h _ (.inr rfl)
    rw [holds, expr] at existsY
    obtain ⟨y,edge,mem⟩ := existsY
    let τ := fun k => if k = b then y else σ k
    have agree : ∀ k, S k → σ k = τ k := by
      intro k hk
      simp [τ, show k ≠ b from fun eq => fresh (eq ▸ hk)]
    have atB : τ b = y := by simp [τ]
    refine ⟨τ,?_⟩
    rintro ax (old | rfl | rfl)
    · exact (I.holds_local (scope ax old) agree).mp (h ax (.inl old))
    · change I.op p (I.named a) (τ b)
      rwa [atB]
    · change (I.reassign τ).expr c (τ b)
      rwa [atB, ← I.expr_local filler agree]
  · rintro ⟨σ,h⟩
    refine ⟨σ,?_⟩
    rintro ax (old | rfl)
    · exact h ax (.inl old)
    · rw [holds,expr]
      exact ⟨σ b,h _ (.inr (.inl rfl)),h _ (.inr (.inr rfl))⟩

#print axioms some_thing_iff
#print axioms fresh_successor_iff
end L4Factoidal.OWL.DS.Interpretation

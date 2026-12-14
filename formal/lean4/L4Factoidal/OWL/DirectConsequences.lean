/-
OWL 2 Direct Semantics (second edition), Tables 5, 6 and 10, §§2.4–2.5.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

These consequences concern arbitrary axiom sets, including the axiom
closure of an ontology with imports. No enumeration or search bound is
assumed. An interpretation that models a conclusion may reassign its
anonymous individuals. We make explicit where that freedom is harmless.
-/
import L4Factoidal.OWL.DirectLocality

namespace L4Factoidal.OWL.DS
open L4Factoidal.RDF Struct

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
  {O Q : Ontology} {a b c : ClassExpr} {i : WfIri}
  {I : Interpretation v Obj Data}

/-- A single witness suffices for any collection of consequences whose
truth is independent of the choice of anonymous assignment. -/
theorem model_iff_satisfies
    (fixed : ∀ q, Q q → Scope.axiom (Scope.localVocab v (fun _ => False)) q) :
    I.Model Q ↔ I.Satisfies Q := by
  refine ⟨?_,I.satisfies_model⟩
  rintro ⟨σ,sat⟩ q hq
  exact (I.holds_local (fixed q hq) (σ := σ) (τ := I.anonymous)
    (fun _ h => h.elim)).mp (sat q hq)

/-- Predicate form of a singleton conclusion. Annotations on the axiom
do not affect any of the following equivalences. -/
theorem entails_single_iff (q : Axiom)
    (fixed : Scope.axiom (Scope.localVocab v (fun _ => False)) q) :
    Entails v O (fun x => x = q) ↔
      ∀ (U W : Type) (J : Interpretation v U W), J.Model O → J.holds q := by
  constructor
  · intro h U W J hm
    have sat := (model_iff_satisfies (Q := fun x => x = q)
      (fun x hx => hx.symm ▸ fixed)).mp (h U W J hm)
    exact sat q rfl
  · intro h U W J hm
    exact J.satisfies_model (fun x hx => hx.symm ▸ h U W J hm)

/-- Table 5 and §2.5. Class expressions can be compound. -/
theorem subsumed_iff_entails
    (ha : Scope.expr (Scope.localVocab v (fun _ => False)) a)
    (hb : Scope.expr (Scope.localVocab v (fun _ => False)) b)
    (anns : List Annotation) :
    Subsumed v O a b ↔ Entails v O (fun x => x = .subClassOf anns a b) :=
  (entails_single_iff (v := v) (O := O) (.subClassOf anns a b) (by rw [Scope.axiom]; exact ⟨ha,hb⟩)).symm

/-- Table 10 and §2.5. The instance name is fixed across assignments. -/
theorem instance_iff_entails
    (ha : Scope.expr (Scope.localVocab v (fun _ => False)) a)
    (hi : v.individuals (.named i)) (anns : List Annotation) :
    IsInstance v O i a ↔ Entails v O (fun x => x = .classAssertion anns a (.named i)) :=
  (entails_single_iff (v := v) (O := O) (.classAssertion anns a (.named i)) (by
    rw [Scope.axiom]
    exact ⟨ha,hi,fun _ h => by contradiction⟩)).symm

theorem Subsumed.refl (v : Vocabulary D) (O : Ontology) (a : ClassExpr) :
    Subsumed v O a a := fun _ _ _ _ _ h => h

theorem Subsumed.trans (ab : Subsumed v O a b) (bc : Subsumed v O b c) :
    Subsumed v O a c := fun U W J h x hx => bc U W J h x (ab U W J h x hx)

theorem IsInstance.subsumed (ha : IsInstance v O i a) (ab : Subsumed v O a b) :
    IsInstance v O i b := fun U W J h => ab U W J h _ (ha U W J h)

/-- The named forms require no lookup to establish independence
from reassignment. They hold for each choice of vocabulary. -/
theorem Subsumed.named {p q : WfIri} {anns : List Annotation}
    (sub : O (.subClassOf anns (.cls p) (.cls q))) :
    Subsumed v O (.cls p) (.cls q) := by
  rintro _ _ J ⟨σ,sat⟩
  simpa only [Interpretation.holds,Interpretation.expr,Interpretation.reassign] using sat _ sub

theorem Subsumed.of_equivalent {p q : WfIri} {anns : List Annotation} {cs : List ClassExpr}
    (eqv : O (.equivalentClasses anns cs))
    (hp : ClassExpr.cls p ∈ cs) (hq : ClassExpr.cls q ∈ cs) :
    Subsumed v O (.cls p) (.cls q) := by
  rintro _ _ J ⟨σ,sat⟩ x hx
  have sub := (sat _ eqv _ hp _ hq x).mp
  simp only [Interpretation.expr,Interpretation.reassign] at sub hx ⊢
  exact sub hx

theorem IsInstance.named {p : WfIri} {anns : List Annotation}
    (mem : O (.classAssertion anns (.cls p) (.named i))) :
    IsInstance v O i (.cls p) := by
  rintro _ _ J ⟨σ,sat⟩
  simpa only [Interpretation.holds,Interpretation.expr,Interpretation.individual,
    Interpretation.reassign] using sat _ mem

/-- Table 6 restricted to single property expressions on the left.
This is a consequence relation derived from the model definition. -/
def SubProperty (v : Vocabulary D) (O : Ontology) (p q : ObjPropExpr) : Prop :=
  ∀ (U W : Type) (J : Interpretation v U W), J.Model O →
    ∀ x y, J.op p x y → J.op q x y

namespace SubProperty
variable {p q r : ObjPropExpr}

theorem refl (v : Vocabulary D) (O : Ontology) (p : ObjPropExpr) :
    SubProperty v O p p := fun _ _ _ _ _ _ h => h

theorem trans (pq : SubProperty v O p q) (qr : SubProperty v O q r) :
    SubProperty v O p r :=
  fun U W J h x y hxy => qr U W J h x y (pq U W J h x y hxy)

private theorem fixed (I : Interpretation v Obj Data) (σ : String → Obj) (p : ObjPropExpr) :
    (I.reassign σ).op p = I.op p := by cases p <;> rfl

theorem iff_entails (anns : List Annotation) :
    SubProperty v O p q ↔ Entails v O (fun x => x = .subObjectPropertyOf anns (.single p) q) := by
  constructor
  · intro h U W J hm
    apply J.satisfies_model
    rintro _ rfl
    exact (J.holds_sub_single ..).mpr (h U W J hm)
  · intro h U W J hm
    obtain ⟨σ,sat⟩ := h U W J hm
    have sub := ((J.reassign σ).holds_sub_single ..).mp (sat _ rfl)
    rw [fixed, fixed] at sub
    exact sub

theorem of_axiom {anns : List Annotation} (sub : O (.subObjectPropertyOf anns (.single p) q)) :
    SubProperty v O p q := by
  apply (iff_entails anns).mpr
  intro _ _ J hm
  exact J.model_subset hm (fun _ hx => hx.symm ▸ sub)

theorem of_equivalent {anns : List Annotation} {ps : List ObjPropExpr}
    (eqv : O (.equivalentObjectProperties anns ps)) (hp : p ∈ ps) (hq : q ∈ ps) :
    SubProperty v O p q := by
  rintro _ _ J ⟨σ,sat⟩ x y
  have sub := (sat _ eqv _ hp _ hq x y).mp
  rw [fixed, fixed] at sub
  exact sub

theorem assertion {anns : List Annotation} {i j : WfIri} (h : SubProperty v O p q)
    (seed : O (.objectPropertyAssertion anns p (.named i) (.named j))) (hm : I.Model O) :
    I.op q (I.named i) (I.named j) := by
  apply h _ _ I hm
  obtain ⟨σ,sat⟩ := hm
  have base := sat _ seed
  rw [Interpretation.holds, fixed] at base
  exact base

end SubProperty

/-- Counterexample to removing the restriction on the goal. The
singleton nominal containing an anonymous individual can always be
made to contain i. The current assignment can place it elsewhere.
This is a statement about the semantic relations, independent of DL
grammar restrictions on individual occurrences. -/
theorem anonymous_nominal (i : WfIri) (n : String) (hm : I.Model O)
    (ne : I.named i ≠ I.anonymous n) :
    Entails v O (fun x => x = .classAssertion [] (.oneOf [.anon n]) (.named i)) ∧
      ¬ IsInstance v O i (.oneOf [.anon n]) := by
  constructor
  · intro _ _ J _
    refine ⟨fun _ => J.named i,?_⟩
    rintro _ rfl
    simp [Interpretation.holds,Interpretation.expr,Interpretation.individual,Interpretation.reassign]
  · intro h
    have mem := h _ _ I hm
    simp [Interpretation.expr,Interpretation.individual] at mem
    exact ne mem.symm

#print axioms subsumed_iff_entails
#print axioms instance_iff_entails
#print axioms SubProperty.iff_entails
#print axioms anonymous_nominal

end L4Factoidal.OWL.DS

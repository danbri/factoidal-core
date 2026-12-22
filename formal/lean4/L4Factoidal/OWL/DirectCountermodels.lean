/-
OWL 2 Direct Semantics, second edition, §§2.3.7–2.5.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

A counterinterpretation must rule out every permitted assignment to
the anonymous individuals of the conclusion. The premise and conclusion
need not use the same assignment, even when their labels coincide.
The domains and the sets of axioms and assignments below are arbitrary.
-/
import L4Factoidal.OWL.AnonymousScope

namespace L4Factoidal.OWL.DS
open Struct

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
  {P Q : Ontology}

/-- Only occurrences in the question constrain the part of an
anonymous assignment that has to be represented. -/
def AssignmentCover (Q : Ontology) (choices : (String → Obj) → Prop) : Prop :=
  ∀ σ : String → Obj, ∃ τ, choices τ ∧ ∀ a, Q a → ∀ b, DL.uses a b → σ b = τ b

namespace Interpretation
variable (I : Interpretation v Obj Data) {choices : (String → Obj) → Prop}

/-- Agreement on the labels of all the axioms at once permits changing
assignments without changing satisfaction. -/
theorem model_iff_cover (scope : ∀ a, Q a → Scope.axiom v a)
    (cover : AssignmentCover Q choices) :
    I.Model Q ↔ ∃ τ, choices τ ∧ (I.reassign τ).Satisfies Q := by
  constructor
  · rintro ⟨σ,sat⟩
    obtain ⟨τ,allowed,agree⟩ := cover σ
    exact ⟨τ,allowed,fun a ha =>
      (I.holds_local (DL.scope_uses (scope a ha)) (agree a ha)).mp (sat a ha)⟩
  · rintro ⟨τ,_,sat⟩
    exact ⟨τ,sat⟩

/-- A different axiom can fail for each choice of anonymous assignment. -/
theorem rejects_iff (scope : ∀ a, Q a → Scope.axiom v a)
    (cover : AssignmentCover Q choices) :
    ¬ I.Model Q ↔ ∀ τ, choices τ → ∃ a, Q a ∧ ¬ (I.reassign τ).holds a := by
  rw [I.model_iff_cover scope cover]
  simp only [Satisfies,not_exists,not_and,Classical.not_forall,exists_prop]

end Interpretation

/-- It suffices to exhibit a satisfying assignment for the premise.
A conclusion must be allowed to choose its own witnesses. -/
theorem not_entails_of_cover (I : Interpretation v Obj Data)
    (premise : I.Satisfies P) (scope : ∀ a, Q a → Scope.axiom v a)
    {choices : (String → Obj) → Prop} (cover : AssignmentCover Q choices)
    (fails : ∀ τ, choices τ → ∃ a, Q a ∧ ¬ (I.reassign τ).holds a) :
    ¬ Entails v P Q :=
  fun entails => (I.rejects_iff scope cover).mpr fails
    (entails _ _ I (I.satisfies_model premise))

#print axioms Interpretation.model_iff_cover
#print axioms Interpretation.rejects_iff
#print axioms not_entails_of_cover
end L4Factoidal.OWL.DS

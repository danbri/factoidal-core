/-
OWL 2 Conformance, second edition (11 December 2012), §§3.1.2.3–4 and 4.
https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/

The opening sentence of §4 reverses the order of the two tests.
We use the response polarities of §§3.1.2.3–4, which follow from
OWL 2 Direct Semantics §2.5 for the fragment in DirectSpec.
-/
import L4Factoidal.OWL.DirectSpec
import L4Factoidal.OWL.ConformanceSpec

namespace L4Factoidal.OWL.Direct
open Conformance

/-- The logical axiom of the example ontology Oin from §4. -/
def inconsistentTarget : Ontology := fun a => a = .subClass .top .bot

theorem target_unsatisfiable : ¬ Satisfiable inconsistentTarget := by
  rintro ⟨δ, I, σ, model⟩
  obtain ⟨x⟩ := domain_nonempty σ
  exact model (.subClass .top .bot) rfl x trivial

/-- Any inconsistent target works. No search bound or finiteness
assumption on either ontology is needed. -/
theorem inconsistent_iff_entails {P Q : Ontology} (target : ¬ Satisfiable Q) :
    ¬ Satisfiable P ↔ Entails P Q := by
  refine ⟨inconsistent_entails, ?_⟩
  rintro entails ⟨δ, I, σ, model⟩
  exact target ⟨δ, I, σ, entails δ I σ model⟩

theorem consistent_iff_not_entails {P Q : Ontology} (target : ¬ Satisfiable Q) :
    Satisfiable P ↔ ¬ Entails P Q := by
  rw [← inconsistent_iff_entails target, Classical.not_not]

/-- Keep the original test kind for validity. An entailment checker
uses the reduced polarity for its response, including when it cannot
determine a Boolean answer. -/
theorem reduced_response {P Q : Ontology} {t : Task} {a : Answer} {f : Option Failure}
    (kind : t.isEntailment = false) (target : ¬ Satisfiable Q)
    (valid : t.valid (Satisfiable P) (Satisfiable Q) (Entails P Q))
    (sound : a.meetsMust (Entails P Q) f) : t.asEntailment.meetsMust a := by
  intro wrong
  subst a
  cases t with
  | positive | negative => cases kind
  | consistency => exact (inconsistent_iff_entails target).mpr (sound.2.1 rfl) valid
  | inconsistency => exact sound.2.2 rfl (inconsistent_entails valid)

#print axioms target_unsatisfiable
#print axioms inconsistent_iff_entails
#print axioms consistent_iff_not_entails
#print axioms reduced_response

end L4Factoidal.OWL.Direct

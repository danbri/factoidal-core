/-
OWL 2 Conformance (2012), §§2.2.1, 3.1.2.3–4 and 4.
https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/

Response polarities are common to both semantics. Each semantics
supplies its own proof that entailment of the target is equivalent
to inconsistency. Only the original task needs to be valid.
-/
import L4Factoidal.OWL.ConformanceSpec

namespace L4Factoidal.OWL.Conformance.Task

variable {t : Task} {premise goal original reduced : Prop}

theorem reduction_expected (kind : t.isEntailment = false)
    (law : reduced ↔ ¬ premise) :
    t.valid premise goal original ↔
      Answer.meetsMust reduced none (.definite t.asEntailment.expected) := by
  cases t with
  | positive | negative => cases kind
  | consistency | inconsistency =>
    simp [valid,Answer.meetsMust,asEntailment,expected,law]

theorem reduction_must (kind : t.isEntailment = false)
    (label : t.valid premise goal original) (law : reduced ↔ ¬ premise)
    (f : Option Failure) (a : Answer) :
    a.meetsMust reduced f ↔
      (f ≠ none → a = .error) ∧ t.asEntailment.meetsMust a := by
  cases t with
  | positive | negative => cases kind
  | consistency | inconsistency =>
    simp only [valid] at label
    simp [Answer.meetsMust,law,label,meetsMust,asEntailment,expected]

#print axioms reduction_expected
#print axioms reduction_must

end L4Factoidal.OWL.Conformance.Task

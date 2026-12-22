/-
Sufficient entailment check under OWL 2 Direct Semantics, §§2.2–2.5.

A missing required value may leave too few distinct values in the
intersection of all applicable enumerations. Test that counterexample
using the existing verified numeric cardinality check. This covers more
than two ranges, qualifiers, and demands for more than one value.

The inputs are axiom closures with anonymous individuals standardized
apart. Vocabulary, syntax and datatype support are separate checks.
A failed search leaves entailment open.
-/
import L4Factoidal.OWL.DirectEnumerationOverlap
import L4Factoidal.OWL.NumericClashes

namespace L4Factoidal.OWL.EnumerationOverlapCheck
open L4Factoidal.RDF Struct DS.Numeric

private def goal (xs : List Axiom) : Axiom → Bool
  | .dataPropertyAssertion _ p (.named a) l
  | .classAssertion _ (.dataHasValue p l) (.named a) =>
    (readCode l).isSome &&
      NumericClashes.check (.negativeDataPropertyAssertion [] p (.named a) l :: xs)
  | .negativeDataPropertyAssertion _ p (.named a) l =>
    (readCode l).isSome && NumericClashes.check (.dataPropertyAssertion [] p (.named a) l :: xs)
  | .classAssertion _ (.cls c) _ => decide (c = DS.thing)
  | .declaration .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => true
  | _ => false

/-- Require a data obligation and prove every goal in the same model. -/
def check (xs ys : List Axiom) : Bool :=
  (ys.any fun
    | .dataPropertyAssertion .. | .negativeDataPropertyAssertion ..
    | .classAssertion _ (.dataHasValue ..) _ => true
    | _ => false) && ys.all (goal xs)

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {e : RealValue → V} {I : DS.Interpretation v Obj Data} {xs : List Axiom}

private theorem refuted (v : DS.Vocabulary D) (laws : Agrees D e) {counter : Axiom}
    (h : NumericClashes.check (counter :: xs) = true) :
    ¬ DS.Satisfiable v (fun f => f = counter ∨ f ∈ xs) := by
  simpa only [List.mem_cons] using NumericClashes.sound v laws h

private theorem goal_sound (laws : Agrees D e) (sat : I.Satisfies (fun f => f ∈ xs))
    {a : Axiom} (h : goal xs a = true) : I.holds a := by
  unfold goal at h
  split at h
  · exact (DS.data_forced_iff v _ _ _ _).mpr
      (refuted v laws (Bool.and_eq_true_iff.mp h).2) _ _ I sat
  · rw [DS.Interpretation.holds, DS.Interpretation.expr]
    exact (DS.data_forced_iff v _ _ _ _).mpr
      (refuted v laws (Bool.and_eq_true_iff.mp h).2) _ _ I sat
  · exact (DS.data_excluded_iff v _ _ _ _).mpr
      (refuted v laws (Bool.and_eq_true_iff.mp h).2) _ _ I sat
  · rw [DS.Interpretation.holds, DS.Interpretation.expr, of_decide_eq_true h]
    exact I.thing _
  all_goals first | exact True.intro | contradiction

theorem sound (v : DS.Vocabulary D) {e : RealValue → V} (laws : Agrees D e)
    {xs ys : List Axiom} (h : check xs ys = true) :
    DS.Entails v (fun a => a ∈ xs) (fun a => a ∈ ys) := by
  apply (DS.entails_iff_satisfaction v ..).mpr
  intro U W J sat
  exact J.satisfies_model fun a mem =>
    goal_sound laws sat (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 a mem)

#print axioms sound
end L4Factoidal.OWL.EnumerationOverlapCheck

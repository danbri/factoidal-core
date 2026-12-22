/-
An entailment client of OWL 2 Direct Semantics, second edition.
One named source and one object property supply a single successor.
Require a single assignment to work for the *entire* conclusion.
-/
import L4Factoidal.OWL.DirectExistential

namespace L4Factoidal.OWL.SuccessorCheck
open L4Factoidal.RDF Struct

local instance : DecidableEq ObjPropExpr := by
  intro x y
  cases x <;> cases y <;> simp <;> infer_instance

private def goal (a : WfIri) (p : ObjPropExpr) : Axiom → Bool
  | .objectPropertyAssertion _ q (.named b) (.anon _) => decide (a = b ∧ p = q)
  | .classAssertion _ (.someValuesFrom q (.cls c)) (.named b) =>
    decide (a = b ∧ p = q ∧ c = DS.thing)
  | .classAssertion _ (.cls c) _ => decide (c = DS.thing)
  | .declaration .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => true
  | _ => false

private def supplies (ys : List Axiom) : Axiom → Bool
  | .objectPropertyAssertion _ p (.named a) _ => ys.all (goal a p)
  | .classAssertion _ (.someValuesFrom p (.cls c)) (.named a) =>
    decide (c = DS.thing) && ys.all (goal a p)
  | _ => false

def check (xs ys : List Axiom) : Bool := xs.any (supplies ys)

/-- Both arguments enumerate sets. Repetition and order have no effect. -/
theorem check_congr {xs xs' ys ys' : List Axiom}
    (left : ∀ a, a ∈ xs ↔ a ∈ xs') (right : ∀ a, a ∈ ys ↔ a ∈ ys') :
    check xs ys = check xs' ys' := by
  have allSame (a : WfIri) (p : ObjPropExpr) :
      ys.all (goal a p) = ys'.all (goal a p) := by
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    simp only [right]
  have same : supplies ys = supplies ys' := by
    funext ax
    unfold supplies
    split <;> first | rfl | simp only [allSame]
  rw [Bool.eq_iff_iff, check, check, List.any_eq_true, List.any_eq_true, same]
  simp only [left]

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
  {I : DS.Interpretation v Obj Data} {ys : List Axiom}

private theorem model {a : WfIri} {p : ObjPropExpr} (edge : ∃ y, I.op p (I.named a) y)
    (ok : ys.all (goal a p) = true) : I.Model (fun ax => ax ∈ ys) := by
  obtain ⟨y,hy⟩ := edge
  refine ⟨fun _ => y,?_⟩
  intro ax mem
  have h := List.all_eq_true.mp ok ax mem
  unfold goal at h
  split at h
  · obtain ⟨rfl,rfl⟩ := of_decide_eq_true h
    exact hy
  · obtain ⟨rfl,rfl,rfl⟩ := of_decide_eq_true h
    exact ((I.reassign fun _ => y).some_thing_iff ..).mpr ⟨y,hy⟩
  · have eq := of_decide_eq_true h
    rw [DS.Interpretation.holds, DS.Interpretation.expr, eq]
    exact I.thing _
  all_goals first | exact True.intro | contradiction

theorem sound (v : DS.Vocabulary D) {xs ys : List Axiom} (ok : check xs ys = true) :
    DS.Entails v (fun a => a ∈ xs) (fun a => a ∈ ys) := by
  apply (DS.entails_iff_satisfaction v ..).mpr
  intro U W J sat
  obtain ⟨ax,mem,h⟩ := List.any_eq_true.mp ok
  have fact := sat ax mem
  unfold supplies at h
  split at h
  · exact model (I := J) ⟨_,fact⟩ h
  · obtain ⟨eq,goals⟩ := Bool.and_eq_true_iff.mp h
    rw [of_decide_eq_true eq] at fact
    exact model ((J.some_thing_iff ..).mp fact) goals
  · contradiction

#print axioms sound
#print axioms check_congr
end L4Factoidal.OWL.SuccessorCheck

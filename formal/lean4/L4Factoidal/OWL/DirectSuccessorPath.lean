/-
OWL 2 Direct Semantics (2012), Tables 4, 5, 10 and §§2.3.7–2.5.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

A class closed under taking some successor yields paths starting at
each of its members. The sequence may revisit objects. In particular
there is no lower bound on the cardinality of the object domain.
-/
import L4Factoidal.OWL.DirectModels
import L4Factoidal.OWL.DirectExpressionLaws

namespace L4Factoidal.OWL.DS
open L4Factoidal.RDF Struct Struct.Structural

namespace SuccessorPath

/-- The named source is at position zero. Anonymous labels can name
any positions, including the same position for two different labels. -/
def At (a : WfIri) (level : String → Nat) : Individual → Nat → Prop
  | .named b, n => b = a ∧ n = 0
  | .anon b, n => level b = n

/-- Facts supported by one path. Class assertions in the goal refer
only to named classes, so their meaning survives reassignment even when
the class used to establish the path contains anonymous individuals. -/
def Goal (a : WfIri) (p : ObjPropExpr) (c : ClassExpr) (level : String → Nat) : Axiom → Prop
  | .objectPropertyAssertion _ q i j =>
    q = p ∧ ∃ n, At a level i n ∧ At a level j (n+1)
  | .classAssertion _ (.cls d) i =>
    d = DS.thing ∨ (classId c = classId (.cls d) ∧ ∃ n, At a level i n)
  | .declaration .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => True
  | _ => False

end SuccessorPath

namespace Interpretation
variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
    (I : Interpretation v Obj Data) {a : WfIri} {p : ObjPropExpr} {c : ClassExpr}

/-- Choose one successor for each member of the class and iterate.
The defining condition on the class is sufficient in one direction. -/
theorem successor_sequence (start : I.expr c (I.named a))
    (step : ∀ x, I.expr c x → I.expr (.someValuesFrom p c) x) :
    ∃ f : Nat → Obj, f 0 = I.named a ∧ (∀ n, I.expr c (f n)) ∧
      ∀ n, I.op p (f n) (f (n+1)) := by
  let C := {x : Obj // I.expr c x}
  have next (x : C) : ∃ y : C, I.op p x.val y.val := by
    have h := step x.val x.property
    rw [expr] at h
    obtain ⟨y, edge, mem⟩ := h
    exact ⟨⟨y, mem⟩, edge⟩
  let seq (n : Nat) : C :=
    Nat.rec ⟨I.named a, start⟩ (fun _ x => Classical.choose (next x)) n
  exact ⟨fun n => (seq n).val, rfl, fun n => (seq n).property,
    fun n => Classical.choose_spec (next (seq n))⟩

/-- One assignment works for the entire goal, independently of the
anonymous assignment used to establish the two premises. -/
theorem successor_path_model (start : I.expr c (I.named a))
    (step : ∀ x, I.expr c x → I.expr (.someValuesFrom p c) x) (level : String → Nat) :
    I.Model (SuccessorPath.Goal a p c level) := by
  obtain ⟨f, root, mem, edge⟩ := I.successor_sequence start step
  let σ := fun b => f (level b)
  have value {i n} (h : SuccessorPath.At a level i n) :
      (I.reassign σ).individual i = f n := by
    cases i with
    | named b =>
      obtain ⟨rfl, rfl⟩ := h
      exact root.symm
    | anon b => exact congrArg f h
  refine ⟨σ, ?_⟩
  intro ax h
  unfold SuccessorPath.Goal at h
  split at h
  · obtain ⟨rfl, n, hi, hj⟩ := h
    rw [holds, value hi, value hj]
    exact edge n
  · rw [holds, expr]
    rcases h with rfl | ⟨same, n, pos⟩
    · exact I.thing _
    · rw [value pos]
      have member := mem n
      rw [I.expr_congr same, expr] at member
      exact member
  all_goals first | exact True.intro | contradiction

#print axioms successor_sequence
#print axioms successor_path_model

end Interpretation
end L4Factoidal.OWL.DS

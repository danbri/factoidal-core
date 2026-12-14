/-
A sufficient inconsistency test for parsed structural axioms in one
anonymous-individual scope. Scope across imported documents must be
resolved before combining their axioms. A false result is inconclusive.

Soundness uses OWL 2 Direct Semantics §§2.2–2.4, Tables 1, 4, 6, 10.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/
-/
import L4Factoidal.OWL.DirectModels

namespace L4Factoidal.OWL.ObjectClashes
open L4Factoidal.RDF Struct

private abbrev Name := WfIri ⊕ String

private def name : Individual → Name
  | .named i => .inl i
  | .anon s => .inr s

private def property : ObjPropExpr → WfIri
  | .prop p | .inverse p => p

private structure Edge where
  p : WfIri
  a : Name
  b : Name
  deriving DecidableEq

private def edge (p : ObjPropExpr) (a b : Individual) : Edge :=
  match p with
  | .prop f => ⟨f, name a, name b⟩
  | .inverse f => ⟨f, name b, name a⟩

private def assertion : Axiom → Option Edge
  | .objectPropertyAssertion _ p a b => some (edge p a b)
  | _ => none

private def clash (es : List Edge) : Axiom → Bool
  | .objectPropertyCharacteristic _ .asymmetric p =>
    es.any fun e => decide (e.p = property p ∧ (⟨e.p, e.b, e.a⟩ : Edge) ∈ es)
  | .objectPropertyCharacteristic _ .irreflexive p =>
    es.any fun e => decide (e.p = property p ∧ e.a = e.b)
  | .negativeObjectPropertyAssertion _ p a b => decide (edge p a b ∈ es)
  | .classAssertion _ (.someValuesFrom p _) _ => decide (property p = DS.bottomObject)
  | .classAssertion _ (.complement (.someValuesFrom p (.cls c))) _ =>
    decide (property p = DS.topObject ∧ c = DS.thing)
  | _ => false

/-- Positive assertions may occur on either side of the conflicting axiom. -/
def check (xs : List Axiom) : Bool :=
  let es := xs.filterMap assertion
  xs.any (clash es)

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
variable (I : DS.Interpretation v Obj Data)

private def value : Name → Obj
  | .inl i => I.named i
  | .inr s => I.anonymous s

private def trueEdge (e : Edge) : Prop :=
  I.obj e.p (value I e.a) (value I e.b)

private theorem edge_iff (p : ObjPropExpr) (a b : Individual) :
    trueEdge I (edge p a b) ↔ I.op p (I.individual a) (I.individual b) := by
  cases p <;> cases a <;> cases b <;> rfl

private theorem edges {xs : List Axiom} (sat : I.Satisfies (fun a => a ∈ xs)) :
    ∀ e ∈ xs.filterMap assertion, trueEdge I e := by
  intro e he
  obtain ⟨a, ha, found⟩ := List.mem_filterMap.mp he
  unfold assertion at found
  split at found
  · cases found
    exact (edge_iff I _ _ _).mpr (sat _ ha)
  · contradiction

private theorem impossible {es : List Edge} (facts : ∀ e ∈ es, trueEdge I e)
    {a : Axiom} (ha : I.holds a) (h : clash es a = true) : False := by
  unfold clash at h
  split at h
  · rename_i p
    obtain ⟨e, he, hm⟩ := List.any_eq_true.mp h
    obtain ⟨hp, hr⟩ := of_decide_eq_true hm
    have f := facts e he
    have g := facts _ hr
    simp only [trueEdge, hp] at f g
    cases p with
    | prop _ => exact ha _ _ f g
    | inverse _ => exact ha _ _ g f
  · rename_i p
    obtain ⟨e, he, hm⟩ := List.any_eq_true.mp h
    obtain ⟨hp, heq⟩ := of_decide_eq_true hm
    have f := facts e he
    simp only [trueEdge, hp, heq] at f
    cases p <;> exact ha _ f
  · exact ha ((edge_iff I _ _ _).mp (facts _ (of_decide_eq_true h)))
  · rename_i p c i
    have hp := of_decide_eq_true h
    rw [DS.Interpretation.holds, DS.Interpretation.expr] at ha
    obtain ⟨y, f, _⟩ := ha
    cases p <;> simp only [property] at hp <;> subst_vars <;> exact I.bottomObject _ _ f
  · rename_i p c i
    obtain ⟨hp, rfl⟩ := of_decide_eq_true h
    rw [DS.Interpretation.holds, DS.Interpretation.expr, DS.Interpretation.expr] at ha
    apply ha
    refine ⟨I.individual i, ?_, ?_⟩
    · cases p <;> simp only [property] at hp <;> subst_vars <;> exact I.topObject _ _
    · rw [DS.Interpretation.expr]
      exact I.thing _
  · contradiction

theorem sound (v : DS.Vocabulary D) {xs : List Axiom} (h : check xs = true) :
    ¬ DS.Satisfiable v (fun a => a ∈ xs) := by
  intro model
  obtain ⟨_, _, J, sat⟩ := (DS.satisfiable_iff_satisfied v _).mp model
  obtain ⟨a, ha, bad⟩ := List.any_eq_true.mp h
  exact impossible J (edges J sat) (sat a ha) bad

/-- Permuting or repeating axioms cannot change the verdict. -/
theorem check_congr {xs ys : List Axiom} (same : ∀ a, a ∈ xs ↔ a ∈ ys) :
    check xs = check ys := by
  have mapped (e : Edge) :
      e ∈ xs.filterMap assertion ↔ e ∈ ys.filterMap assertion := by
    simp only [List.mem_filterMap, same]
  have each (a : Axiom) :
      clash (xs.filterMap assertion) a = true ↔ clash (ys.filterMap assertion) a = true := by
    unfold clash
    split <;> simp only [List.any_eq_true, decide_eq_true_eq, mapped]
  apply Bool.eq_iff_iff.mpr
  simp only [check, List.any_eq_true, same, each]

section
private def p : ObjPropExpr := .prop ⟨"urn:p", rfl⟩
private def rev : ObjPropExpr := .inverse ⟨"urn:p", rfl⟩
private def a : Individual := .named ⟨"urn:i", rfl⟩
private def b : Individual := .anon "urn:i"
private def ab : Axiom := .objectPropertyAssertion [] p a b
private def asym : Axiom := .objectPropertyCharacteristic [] .asymmetric p
private def irr : Axiom := .objectPropertyCharacteristic [] .irreflexive rev

#guard check [ab, asym, .objectPropertyAssertion [] p b a]
#guard check [.objectPropertyAssertion [] rev a b, ab, asym]
#guard !check [irr, ab, ab, asym]
#guard check [irr, .objectPropertyAssertion [] p b b]
#guard check [.negativeObjectPropertyAssertion [] rev b a, ab]
#guard !check [.negativeObjectPropertyAssertion [] p b a, ab]
#guard check [.classAssertion [] (.someValuesFrom (.prop DS.bottomObject) (.cls DS.thing)) a]
#guard check [.classAssertion []
  (.complement (.someValuesFrom (.inverse DS.topObject) (.cls DS.thing))) b]
#guard !check [.classAssertion []
  (.complement (.someValuesFrom (.prop DS.topObject) (.cls DS.nothing))) b]
end

#print axioms sound
#print axioms check_congr

end L4Factoidal.OWL.ObjectClashes

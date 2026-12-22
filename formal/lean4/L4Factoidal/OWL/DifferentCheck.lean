/-
A sufficient entailment test for named inequalities under OWL 2 Direct
Semantics (2012), Tables 5, 6 and 10.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

A goal needs evidence for every structurally distinct pair. Different
pairs may use different reasons. Failure leaves the entailment open.
-/
import L4Factoidal.OWL.DirectDifference
import L4Factoidal.OWL.DirectExpressionLaws
import L4Factoidal.OWL.StructuralComparison

namespace L4Factoidal.OWL.DifferentCheck
open L4Factoidal.RDF Struct Struct.Structural

-- Constructor comparisons reduce in the kernel as well as in the evaluator.
local instance : DecidableEq Individual
  | .named a, .named b => decidable_of_iff (a = b) ⟨congrArg Individual.named,Individual.named.inj⟩
  | .anon a, .anon b => decidable_of_iff (a = b) ⟨congrArg Individual.anon,Individual.anon.inj⟩
  | .named _, .anon _ | .anon _, .named _ => .isFalse (by intro h; contradiction)

local instance : DecidableEq ObjPropExpr
  | .prop p, .prop q => decidable_of_iff (p = q) ⟨congrArg ObjPropExpr.prop,ObjPropExpr.prop.inj⟩
  | .inverse p, .inverse q =>
    decidable_of_iff (p = q) ⟨congrArg ObjPropExpr.inverse,ObjPropExpr.inverse.inj⟩
  | .prop _, .inverse _ | .inverse _, .prop _ => .isFalse (by intro h; contradiction)

private def stated (xs : List Axiom) (a b : Individual) : Bool :=
  decide (a ≠ b) && xs.any fun
    | .differentIndividuals _ is => decide (a ∈ is) && decide (b ∈ is)
    | _ => false

private def hasClass (xs : List Axiom) (x : Individual) (c : ClassExpr) : Bool :=
  sameClass c (.cls DS.thing) || xs.any fun
    | .classAssertion _ d y => decide (x = y) && sameClass c d
    | _ => false

private def separated (xs : List Axiom) (x y : Individual) : Axiom → Bool
  | .disjointClasses _ cs =>
    cs.any fun a => hasClass xs x a && cs.any fun b =>
      decide (sameClass a b ≠ true) && hasClass xs y b
  | _ => false

private def hasCharacteristic (xs : List Axiom) (ch : ObjPropChar) (p : ObjPropExpr) : Bool :=
  xs.any fun
    | .objectPropertyCharacteristic _ k q => decide (ch = k) && decide (p = q)
    | _ => false

-- The two assertions must use the very same property expression.
-- Intermediate individuals can be anonymous under one fixed assignment.
private def viaProperty (xs : List Axiom) (a b : Individual) : Axiom → Axiom → Bool
  | .objectPropertyAssertion _ p s x, .objectPropertyAssertion _ q t y =>
    decide (p = q) &&
      ((decide (a = s ∧ b = t) && hasCharacteristic xs .functional p && stated xs x y) ||
       (decide (a = x ∧ b = y) && hasCharacteristic xs .inverseFunctional p && stated xs s t))
  | _, _ => false

private def pair (xs : List Axiom) : Individual → Individual → Bool
  | .named a, .named b =>
    decide (a = b) || stated xs (.named a) (.named b) ||
      xs.any (separated xs (.named a) (.named b)) ||
      xs.any fun left => xs.any (viaProperty xs (.named a) (.named b) left)
  | _, _ => false

private def supported (xs : List Axiom) : Axiom → Bool
  | .differentIndividuals _ is => is.all fun i => is.all (pair xs i)
  | .classAssertion _ c (.named a) => hasClass xs (.named a) c
  | .objectPropertyAssertion _ p (.named a) (.named b) => xs.any fun
    | .objectPropertyAssertion _ q (.named x) (.named y) =>
      decide (p = q ∧ a = x ∧ b = y)
    | _ => false
  | .declaration .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => true
  | _ => false

def check (xs ys : List Axiom) : Bool := ys.all (supported xs)

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {I : DS.Interpretation v Obj Data} {xs : List Axiom}
    (sat : I.Satisfies fun a => a ∈ xs)

include sat in
private theorem stated_sound {a b : Individual} (h : stated xs a b = true) :
    I.individual a ≠ I.individual b := by
  simp only [stated, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  obtain ⟨ne,e,mem,ok⟩ := h
  split at ok
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    exact sat _ mem a ok.1 b ok.2 ne
  · contradiction

include sat in
private theorem hasClass_sound {a : Individual} {c : ClassExpr}
    (h : hasClass xs a c = true) : I.expr c (I.individual a) := by
  simp only [hasClass, Bool.or_eq_true, sameClass_iff, List.any_eq_true] at h
  rcases h with top | ⟨e,mem,ok⟩
  · rw [I.expr_congr top, DS.Interpretation.expr]
    exact I.thing _
  · split at ok
    · simp only [Bool.and_eq_true, decide_eq_true_eq, sameClass_iff] at ok
      rw [I.expr_congr ok.2, ok.1]
      exact sat _ mem
    · contradiction

include sat in
private theorem separated_sound {a b : Individual} {e : Axiom} (mem : e ∈ xs)
    (h : separated xs a b e = true) : I.individual a ≠ I.individual b := by
  unfold separated at h
  split at h
  · simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨c,hc,left,d,hd,ne,right⟩ := h
    exact I.different_members (sat _ mem) hc hd (mt (sameClass_iff c d).mpr ne)
      (hasClass_sound sat left) (hasClass_sound sat right)
  · contradiction

include sat in
private theorem characteristic_sound {ch : ObjPropChar} {p : ObjPropExpr}
    (h : hasCharacteristic xs ch p = true) : I.characteristic ch p := by
  obtain ⟨e,mem,ok⟩ := List.any_eq_true.mp h
  split at ok
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [ok.1,ok.2]
    exact sat _ mem
  · contradiction

include sat in
private theorem viaProperty_sound {a b : Individual} {e f : Axiom}
    (he : e ∈ xs) (hf : f ∈ xs) (h : viaProperty xs a b e f = true) :
    I.individual a ≠ I.individual b := by
  unfold viaProperty at h
  split at h
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, cases⟩ := h
    rcases cases with ⟨⟨⟨rfl,rfl⟩,ch⟩,ne⟩ | ⟨⟨⟨rfl,rfl⟩,ch⟩,ne⟩
    · exact I.different_subjects (characteristic_sound sat ch)
        (sat _ he) (sat _ hf) (stated_sound sat ne)
    · exact I.different_fillers (characteristic_sound sat ch)
        (sat _ he) (sat _ hf) (stated_sound sat ne)
  · contradiction

include sat in
private theorem pair_sound {a b : Individual} (ne : a ≠ b) (h : pair xs a b = true) :
    I.individual a ≠ I.individual b := by
  unfold pair at h
  split at h
  · simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    rcases h with ((eq | diff) | ⟨e,mem,dis⟩) | ⟨e,he,f,hf,prop⟩
    · exact False.elim (ne (congrArg Individual.named eq))
    · exact stated_sound sat diff
    · exact separated_sound sat mem dis
    · exact viaProperty_sound sat he hf prop
  · contradiction

include sat in
private theorem supported_sound {a : Axiom} (h : supported xs a = true) : I.holds a := by
  unfold supported at h
  split at h
  · intro i hi j hj ne
    exact pair_sound sat ne (List.all_eq_true.mp (List.all_eq_true.mp h i hi) j hj)
  · exact hasClass_sound sat h
  · obtain ⟨e,mem,ok⟩ := List.any_eq_true.mp h
    split at ok
    · obtain ⟨rfl,rfl,rfl⟩ := of_decide_eq_true ok
      have premise := sat _ mem
      exact premise
    · contradiction
  all_goals first | exact True.intro | contradiction

theorem sound (v : DS.Vocabulary D) {xs ys : List Axiom} (h : check xs ys = true) :
    DS.Entails v (fun a => a ∈ xs) (fun a => a ∈ ys) := by
  apply (DS.entails_iff_satisfaction v ..).mpr
  intro U W J sat
  exact J.satisfies_model fun a mem => supported_sound sat (List.all_eq_true.mp h a mem)

#print axioms sound

end L4Factoidal.OWL.DifferentCheck

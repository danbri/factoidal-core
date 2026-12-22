/-
A sufficient entailment check for OWL 2 Direct Semantics, Tables 4–6
and 10. The property extension argument is in DirectFunctionalEquivalence.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Test each ordered inclusion independently. In addition to explicit
inclusions, use a functional property's domain when it requires the
same value for the two properties. Reuse one satisfying assignment
of all individuals for the whole conclusion.
-/
import L4Factoidal.OWL.DirectFunctionalEquivalence
import L4Factoidal.OWL.DirectExpressionLaws
import L4Factoidal.OWL.StructuralComparison

namespace L4Factoidal.OWL.FunctionalEquivalenceCheck
open Struct Struct.Structural

local instance : DecidableEq Individual := by
  intro i j
  cases i <;> cases j <;> simp <;> infer_instance

local instance : DecidableEq ObjPropExpr := by
  intro p q
  cases p <;> cases q <;> simp <;> infer_instance

private def supers (c : ClassExpr) : Axiom → List ClassExpr
  | .subClassOf _ d e => if sameClass c d then [e] else []
  | .equivalentClasses _ cs => if cs.any (sameClass c) then cs else []
  | _ => []

private def required (p : ObjPropExpr) : ClassExpr → Option Individual
  | .hasValue r i => if p = r then some i else none
  | _ => none

private def values (xs : List Axiom) (c : ClassExpr) (p : ObjPropExpr) : List Individual :=
  (xs.flatMap (supers c)).filterMap (required p)

private def same (xs : List Axiom) (i j : Individual) : Bool :=
  decide (i = j) || xs.any fun
    | .sameIndividual _ is => decide (i ∈ is ∧ j ∈ is)
    | _ => false

private def common (xs : List Axiom) (p q : ObjPropExpr) : Axiom → Bool
  | .objectPropertyDomain _ r c =>
    decide (p = r) && (values xs c p).any fun i => (values xs c q).any (same xs i)
  | _ => false

private def functional (p : ObjPropExpr) : Axiom → Bool
  | .objectPropertyCharacteristic _ .functional r => decide (p = r)
  | _ => false

private def stated (p q : ObjPropExpr) : Axiom → Bool
  | .subObjectPropertyOf _ (.single r) s => decide (p = r ∧ q = s)
  | .equivalentObjectProperties _ ps => decide (p ∈ ps ∧ q ∈ ps)
  | _ => false

private def included (xs : List Axiom) (p q : ObjPropExpr) : Bool :=
  decide (p = q) || xs.any (stated p q) ||
    (xs.any (functional p) && xs.any (common xs p q))

private def provesEdge (xs : List Axiom) (q : ObjPropExpr) (i j : Individual) : Axiom → Bool
  | .objectPropertyAssertion _ p a b => decide (i = a ∧ j = b) && included xs p q
  | _ => false

private def goal (xs : List Axiom) : Axiom → Bool
  | .subObjectPropertyOf _ (.single p) q => included xs p q
  | .equivalentObjectProperties _ ps => ps.all fun p => ps.all (included xs p)
  | .objectPropertyAssertion _ q i j => xs.any (provesEdge xs q i j)
  | .classAssertion _ (.cls c) _ => c == DS.thing
  | .declaration .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => true
  | _ => false

/-- Test all goals on resolved axiom closures. Failure is inconclusive. -/
def check (xs ys : List Axiom) : Bool := ys.all (goal xs)

theorem check_congr {xs xs' ys ys' : List Axiom}
    (left : ∀ a, a ∈ xs ↔ a ∈ xs') (right : ∀ a, a ∈ ys ↔ a ∈ ys') :
    check xs ys = check xs' ys' := by
  have vals (c p i) : i ∈ values xs c p ↔ i ∈ values xs' c p := by
    simp only [values, List.mem_filterMap, List.mem_flatMap, left]
  have agree : same xs = same xs' := by
    funext i j
    apply Bool.eq_iff_iff.mpr
    simp only [same, Bool.or_eq_true, List.any_eq_true, left]
  have shared : common xs = common xs' := by
    funext p q ax
    unfold common
    split
    · apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, List.any_eq_true, vals, agree]
    · rfl
  have inc : included xs = included xs' := by
    funext p q
    apply Bool.eq_iff_iff.mpr
    simp only [included, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, left, shared]
  have edge : provesEdge xs = provesEdge xs' := by
    funext q i j ax
    unfold provesEdge
    split <;> first | rfl | simp only [inc]
  have goals : goal xs = goal xs' := by
    funext ax
    unfold goal
    split <;> first | rfl | simp only [inc] | apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, left, edge]
  apply Bool.eq_iff_iff.mpr
  simp only [check, List.all_eq_true, right, goals]

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {I : DS.Interpretation v Obj Data} {xs : List Axiom}
    {p q : ObjPropExpr} {i j : Individual} (sat : I.Satisfies fun a => a ∈ xs)

include sat in
private theorem value_sound {c : ClassExpr} (h : i ∈ values xs c p) :
    ∀ x, I.expr c x → I.expr (.hasValue p i) x := by
  obtain ⟨d, hd, hit⟩ := List.mem_filterMap.mp h
  unfold required at hit
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  subst_vars
  cases hit
  obtain ⟨ax, mem, ok⟩ := List.mem_flatMap.mp hd
  unfold supers at ok
  split at ok
  · split at ok <;> try contradiction
    rename_i eq
    cases List.mem_singleton.mp ok
    rw [I.expr_congr ((sameClass_iff ..).mp eq)]
    exact sat _ mem
  · split at ok <;> try contradiction
    rename_i found
    obtain ⟨e, he, eq⟩ := List.any_eq_true.mp found
    rw [I.expr_congr ((sameClass_iff ..).mp eq)]
    exact fun x => (sat _ mem e he _ ok x).mp
  · contradiction

include sat in
private theorem same_sound (h : same xs i j = true) :
    I.individual i = I.individual j := by
  simp only [same, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with rfl | ⟨ax, mem, hit⟩
  · rfl
  · split at hit <;> try contradiction
    obtain ⟨hi, hj⟩ := of_decide_eq_true hit
    exact sat _ mem i hi j hj

include sat in
private theorem included_sound (h : included xs p q = true) :
    ∀ x y, I.op p x y → I.op q x y := by
  simp only [included, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, List.any_eq_true] at h
  rcases h with (rfl | ⟨ax, mem, hit⟩) | ⟨⟨f, hf, funP⟩, ax, mem, hit⟩
  · exact fun _ _ h => h
  · unfold stated at hit
    split at hit
    · obtain ⟨rfl, rfl⟩ := of_decide_eq_true hit
      exact (I.holds_sub_single ..).mp (sat _ mem)
    · obtain ⟨hp, hq⟩ := of_decide_eq_true hit
      exact fun x y => (sat _ mem p hp q hq x y).mp
    · contradiction
  · unfold functional at funP
    split at funP <;> try contradiction
    cases of_decide_eq_true funP
    unfold common at hit
    split at hit <;> try contradiction
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hit
    obtain ⟨rfl, a, ha, b, hb, eq⟩ := hit
    exact I.sub_of_functional_hasValue (sat _ hf) (sat _ mem)
      (value_sound sat ha) (value_sound sat hb) (same_sound sat eq)

include sat in
private theorem goal_sound {ax : Axiom} (h : goal xs ax = true) : I.holds ax := by
  unfold goal at h
  split at h
  · exact (I.holds_sub_single ..).mpr (included_sound sat h)
  · intro p hp q hq x y
    have le := List.all_eq_true.mp h
    exact ⟨included_sound sat (List.all_eq_true.mp (le p hp) q hq) x y,
      included_sound sat (List.all_eq_true.mp (le q hq) p hp) x y⟩
  · obtain ⟨f, hf, hit⟩ := List.any_eq_true.mp h
    unfold provesEdge at hit
    split at hit <;> try contradiction
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hit
    obtain ⟨⟨rfl, rfl⟩, inc⟩ := hit
    exact included_sound sat inc _ _ (sat _ hf)
  · rw [DS.Interpretation.holds, DS.Interpretation.expr, eq_of_beq h]
    exact I.thing _
  all_goals first | exact True.intro | contradiction

theorem sound (v : DS.Vocabulary D) {xs ys : List Axiom} (h : check xs ys = true) :
    DS.Entails v (fun a => a ∈ xs) (fun a => a ∈ ys) := by
  apply (DS.entails_iff_satisfaction v ..).mpr
  intro U W J sat
  exact J.satisfies_model fun a ha => goal_sound sat (List.all_eq_true.mp h a ha)

#print axioms check_congr
#print axioms sound

end L4Factoidal.OWL.FunctionalEquivalenceCheck

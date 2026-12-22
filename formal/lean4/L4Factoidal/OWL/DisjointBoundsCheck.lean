/-
A sufficient entailment check for OWL 2 Direct Semantics Tables 4–6.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Use two lower bounds from a subclass intersection. Check inclusion
in a common property and disjointness, either stated for the properties
or derived from disjoint range classes. The proof uses arithmetic on
the bounds. It never constructs or enumerates the successors.
-/
import L4Factoidal.OWL.DirectDisjointBounds
import L4Factoidal.OWL.StructuralComparison

namespace L4Factoidal.OWL.DisjointBoundsCheck
open Struct Struct.Structural

local instance : DecidableEq ObjPropExpr := by
  intro p q
  cases p <;> cases q <;> simp <;> infer_instance

private structure Lower where
  n : Nat
  p : ObjPropExpr
  qualifier : Option ClassExpr

private def lower : ClassExpr → Option Lower
  | .minCard n p c | .exactCard n p c => some ⟨n,p,c⟩
  | _ => none

private def included (xs : List Axiom) (p r : ObjPropExpr) : Bool :=
  decide (p = r) || xs.any fun
    | .subObjectPropertyOf _ (.single a) b => decide (p = a ∧ r = b)
    | _ => false

private def hasRange (xs : List Axiom) (p : ObjPropExpr) (a : ClassExpr) : Bool :=
  sameClass a (.cls DS.thing) || xs.any fun
    | .objectPropertyRange _ q b => decide (p = q) && sameClass a b
    | _ => false

private def separates (xs : List Axiom) (p q : ObjPropExpr) : Axiom → Bool
  | .disjointObjectProperties _ ps => decide (p ≠ q ∧ p ∈ ps ∧ q ∈ ps)
  | .disjointClasses _ cs =>
    cs.any fun a => hasRange xs p a && cs.any fun b => !sameClass a b && hasRange xs q b
  | _ => false

private def enough (xs : List Axiom) (r : ObjPropExpr) (k : Nat) (u w : Lower) : Bool :=
  decide (k ≤ u.n + w.n) && included xs u.p r && included xs w.p r &&
    xs.any (separates xs u.p w.p)

private def goal (xs : List Axiom) : Axiom → Bool
  | .subClassOf _ (.intersection cs) (.minCard k r t) =>
    let bounds := cs.filterMap lower
    t.all (hasRange xs r) && bounds.any fun u => bounds.any (enough xs r k u)
  | .declaration .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => true
  | _ => false

/-- Inputs enumerate resolved axiom closures. A successful check
covers the entire conclusion. Failure is inconclusive. -/
def check (xs ys : List Axiom) : Bool := ys.all (goal xs)

/-- The result is invariant under permutations and repetitions of axioms. -/
theorem check_congr {xs xs' ys ys' : List Axiom}
    (left : ∀ a, a ∈ xs ↔ a ∈ xs') (right : ∀ a, a ∈ ys ↔ a ∈ ys') :
    check xs ys = check xs' ys' := by
  have inc : included xs = included xs' := by
    funext p r
    apply Bool.eq_iff_iff.mpr
    simp only [included, Bool.or_eq_true, List.any_eq_true, left]
  have rng : hasRange xs = hasRange xs' := by
    funext p c
    apply Bool.eq_iff_iff.mpr
    simp only [hasRange, Bool.or_eq_true, List.any_eq_true, left]
  have sep : separates xs = separates xs' := by
    funext p q a
    unfold separates
    split <;> first | rfl | simp only [rng]
  have test : enough xs = enough xs' := by
    funext r k u w
    apply Bool.eq_iff_iff.mpr
    simp only [enough, Bool.and_eq_true, List.any_eq_true, left, inc, sep]
  have goals : goal xs = goal xs' := by
    funext a
    unfold goal
    split <;> first | rfl | simp only [test, rng]
  apply Bool.eq_iff_iff.mpr
  simp only [check, List.all_eq_true, goals, right]

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {I : DS.Interpretation v Obj Data} {p q r : ObjPropExpr} {x : Obj}
    {xs : List Axiom} (sat : I.Satisfies fun a => a ∈ xs)

private theorem lower_sound {cs : List ClassExpr} {u : Lower}
    (mem : I.expr (.intersection cs) x) (hit : u ∈ cs.filterMap lower) :
    I.expr (.minCard u.n u.p u.qualifier) x := by
  obtain ⟨c, hc, h⟩ := List.mem_filterMap.mp hit
  rw [DS.Interpretation.expr] at mem
  unfold lower at h
  split at h <;> cases h
  · exact mem _ hc
  · exact ((I.exact_iff_bounds ..).mp (mem _ hc)).1

include sat in
private theorem included_sound (h : included xs p r = true) :
    ∀ x y, I.op p x y → I.op r x y := by
  simp only [included, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with rfl | ⟨ax, ha, hit⟩
  · exact fun _ _ h => h
  · split at hit <;> try contradiction
    obtain ⟨rfl, rfl⟩ := of_decide_eq_true hit
    exact (I.holds_sub_single ..).mp (sat _ ha)

include sat in
private theorem range_sound {a : ClassExpr} (h : hasRange xs p a = true) :
    ∀ x y, I.op p x y → I.expr a y := by
  simp only [hasRange, Bool.or_eq_true, sameClass_iff, List.any_eq_true] at h
  rcases h with top | ⟨ax, ha, hit⟩
  · rw [I.expr_congr top]
    intro _ y _
    rw [DS.Interpretation.expr]
    exact I.thing y
  · split at hit <;> try contradiction
    simp only [Bool.and_eq_true, decide_eq_true_eq, sameClass_iff] at hit
    obtain ⟨rfl, same⟩ := hit
    rw [I.expr_congr same]
    exact sat _ ha

include sat in
private theorem separates_sound (h : xs.any (separates xs p q) = true) :
    ∀ x y, I.op p x y → I.op q x y → False := by
  obtain ⟨ax, ha, hit⟩ := List.any_eq_true.mp h
  unfold separates at hit
  split at hit
  · obtain ⟨ne, hp, hq⟩ := of_decide_eq_true hit
    exact fun x y l r => sat _ ha p hp q hq ne x y ⟨l,r⟩
  · simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
      sameClass_iff] at hit
    obtain ⟨a, h₁, left, b, h₂, ne, right⟩ := hit
    exact I.disjoint_of_ranges (range_sound sat left) (range_sound sat right)
      (sat _ ha) h₁ h₂ ne
  · contradiction

include sat in
private theorem goal_sound {ax : Axiom} (h : goal xs ax = true) : I.holds ax := by
  unfold goal at h
  split at h
  · simp only [Bool.and_eq_true, List.any_eq_true, enough, decide_eq_true_eq] at h
    obtain ⟨qualified, u, hu, w, hw, ⟨⟨le, left⟩, right⟩, dis⟩ := h
    intro x mem
    apply I.minCard_weaken le
    refine I.minCard_add_of_disjoint (lower_sound mem hu) (lower_sound mem hw)
      (included_sound sat left) (included_sound sat right) (separates_sound sat ?_) ?_
    · exact List.any_eq_true.mpr dis
    · intro s t edge c hc
      subst_vars
      exact range_sound sat qualified s t edge
  all_goals first | exact True.intro | contradiction

theorem sound (v : DS.Vocabulary D) {xs ys : List Axiom} (h : check xs ys = true) :
    DS.Entails v (fun a => a ∈ xs) (fun a => a ∈ ys) := by
  apply (DS.entails_iff_satisfaction v ..).mpr
  intro U W J sat
  exact J.satisfies_model fun a ha => goal_sound sat (List.all_eq_true.mp h a ha)

#print axioms check_congr
#print axioms sound

end L4Factoidal.OWL.DisjointBoundsCheck

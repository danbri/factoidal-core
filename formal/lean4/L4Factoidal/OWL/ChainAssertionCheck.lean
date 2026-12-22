/-
A sufficient ground entailment check for OWL 2 Direct Semantics, Tables
1, 6 and 10. https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

One application of a subproperty axiom to asserted edges. The property
sequence can have any legal length. Premise paths may pass through
anonymous individuals in the standardised axiom closure.
-/
import L4Factoidal.OWL.DirectChainAssertion

namespace L4Factoidal.OWL.ChainAssertionCheck
open Struct

local instance : DecidableEq Individual := by
  intro a b
  cases a <;> cases b <;> simp <;> infer_instance

local instance : DecidableEq ObjPropExpr := by
  intro a b
  cases a <;> cases b <;> simp <;> infer_instance

private abbrev Edge := ObjPropExpr × Individual × Individual

private def edges : Axiom → List Edge
  | .objectPropertyAssertion _ p a b => [(p, a, b), (DL.inv p, b, a)]
  | _ => []

/-- Keep the reachable individuals at each position. Branching and
cycles never require enumerating all possible paths. -/
private def step (es : List Edge) (p : ObjPropExpr) (starts : List Individual) :
    List Individual :=
  (es.filterMap fun (q, a, b) => if p = q ∧ a ∈ starts then some b else none).eraseDups

private def reach (es : List Edge) : List ObjPropExpr → List Individual → List Individual
  | [], starts => starts
  | p :: ps, starts => reach es ps (step es p starts)

private def legal : SubObjProp → Bool
  | .single _ => true
  | .chain ps => decide (2 ≤ ps.length)

private def via (es : List Edge) (p : ObjPropExpr) (a b : Individual) : Axiom → Bool
  | .subObjectPropertyOf _ sub q =>
    legal sub &&
    ((decide (p = q) && decide (b ∈ reach es (Structural.subOperands sub) [a])) ||
     (decide (p = DL.inv q) && decide (a ∈ reach es (Structural.subOperands sub) [b])))
  | _ => false

private def goal (xs : List Axiom) (es : List Edge) : Axiom → Bool
  | .objectPropertyAssertion _ p (.named a) (.named b) =>
    decide ((p, .named a, .named b) ∈ es) || xs.any (via es p (.named a) (.named b))
  | .declaration .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => true
  | _ => false

/-- Inputs enumerate resolved axiom closures. A negative result leaves
entailment open. -/
def check (xs ys : List Axiom) : Bool := ys.all (goal xs (xs.flatMap edges))

variable {xs : List Axiom} {p : ObjPropExpr} {a b : Individual}

private theorem edge_iff :
    (p, a, b) ∈ xs.flatMap edges ↔ DS.AssertedStep (fun x => x ∈ xs) p a b := by
  constructor
  · intro h
    obtain ⟨ax, mem, edge⟩ := List.mem_flatMap.mp h
    unfold edges at edge
    split at edge
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at edge
      rcases edge with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact .inl ⟨_, mem⟩
      · exact .inr ⟨_, by simpa only [DL.inv_inv] using mem⟩
    · contradiction
  · rintro (⟨anns, h⟩ | ⟨anns, h⟩)
    · exact List.mem_flatMap.mpr ⟨_, h, by simp [edges]⟩
    · exact List.mem_flatMap.mpr ⟨_, h, by simp [edges]⟩

private theorem step_iff {starts : List Individual} :
    b ∈ step (xs.flatMap edges) p starts ↔
      ∃ a ∈ starts, DS.AssertedStep (fun x => x ∈ xs) p a b := by
  rw [step, List.mem_eraseDups, List.mem_filterMap]
  constructor
  · rintro ⟨⟨q, x, y⟩, mem, hit⟩
    change (if p = q ∧ x ∈ starts then some y else none) = some b at hit
    split at hit
    · next h =>
      obtain ⟨rfl, hx⟩ := h
      cases hit
      exact ⟨x, hx, edge_iff.mp mem⟩
    · contradiction
  · rintro ⟨x, hx, he⟩
    exact ⟨(p, x, b), edge_iff.mpr he, by simp [hx]⟩

private theorem reach_iff (ps : List ObjPropExpr) (starts : List Individual) :
    b ∈ reach (xs.flatMap edges) ps starts ↔
      ∃ a ∈ starts, DS.AssertedPath (fun x => x ∈ xs) ps a b := by
  induction ps generalizing starts with
  | nil => simp [reach, DS.AssertedPath]
  | cons p ps ih =>
    rw [reach, ih]
    constructor
    · rintro ⟨c, hc, path⟩
      obtain ⟨x, hx, edge⟩ := step_iff.mp hc
      exact ⟨x, hx, c, edge, path⟩
    · rintro ⟨x, hx, c, edge, path⟩
      exact ⟨c, step_iff.mpr ⟨x, hx, edge⟩, path⟩

private theorem path_iff {ps : List ObjPropExpr} :
    b ∈ reach (xs.flatMap edges) ps [a] ↔
      DS.AssertedPath (fun x => x ∈ xs) ps a b := by
  simp only [reach_iff, List.mem_singleton, exists_eq_left]

/-- Permuting or repeating axioms on either side has no effect. -/
theorem check_congr {xs xs' ys ys' : List Axiom}
    (left : ∀ a, a ∈ xs ↔ a ∈ xs') (right : ∀ a, a ∈ ys ↔ a ∈ ys') :
    check xs ys = check xs' ys' := by
  have same : (fun x => x ∈ xs) = (fun x => x ∈ xs') := funext fun x => propext (left x)
  have rule : via (xs.flatMap edges) = via (xs'.flatMap edges) := by
    funext q x y ax
    unfold via
    split
    · rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, path_iff, same]
    · rfl
  have goals : goal xs (xs.flatMap edges) = goal xs' (xs'.flatMap edges) := by
    funext ax
    unfold goal
    split
    · rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq, edge_iff, left, rule]
    all_goals rfl
  rw [Bool.eq_iff_iff]
  simp only [check, List.all_eq_true, goals, right]

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {I : DS.Interpretation v Obj Data}

private theorem via_sound (sat : I.Satisfies (fun x => x ∈ xs)) {ax : Axiom} (mem : ax ∈ xs)
    (h : via (xs.flatMap edges) p a b ax = true) :
    I.op p (I.individual a) (I.individual b) := by
  unfold via at h
  split at h
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, path_iff] at h
    rcases h.2 with ⟨rfl, path⟩ | ⟨rfl, path⟩
    · exact I.chain_assertion sat mem path []
    · exact (I.op_inv _ _ _).mpr (I.chain_assertion sat mem path [])
  · contradiction

theorem sound (v : DS.Vocabulary D) {xs ys : List Axiom} (h : check xs ys = true) :
    DS.Entails v (fun a => a ∈ xs) (fun a => a ∈ ys) := by
  apply (DS.entails_iff_satisfaction v _ _).mpr
  intro o d J sat
  apply J.satisfies_model
  intro ax mem
  have ok := List.all_eq_true.mp h ax mem
  unfold goal at ok
  split at ok
  · simp only [Bool.or_eq_true, decide_eq_true_eq, edge_iff, List.any_eq_true] at ok
    rcases ok with edge | ⟨rule, present, hit⟩
    · exact J.asserted_step sat edge
    · exact via_sound sat present hit
  all_goals first | exact True.intro | contradiction

#print axioms check_congr
#print axioms sound

end L4Factoidal.OWL.ChainAssertionCheck

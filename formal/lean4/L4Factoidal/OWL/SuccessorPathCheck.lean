/-
A sufficient OWL 2 Direct Semantics entailment check, Tables 4, 5
and 10, for anonymous paths of arbitrary finite length.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

A named member of C and C ⊑ ∃R.C (possibly via class equivalence)
supply a path. Compute tentative levels for the requested anonymous
labels, then check every goal against the same source, class, property
and levels. Only the final checks are used to prove entailment.
-/
import L4Factoidal.OWL.DirectSuccessorPath
import L4Factoidal.OWL.StructuralComparison

namespace L4Factoidal.OWL.SuccessorPathCheck
open L4Factoidal.RDF Struct Struct.Structural

local instance : DecidableEq ObjPropExpr := by
  intro x y
  cases x <;> cases y <;> simp <;> infer_instance

private def link : Axiom → Option (Individual × String)
  | .objectPropertyAssertion _ _ i (.anon b) => some (i,b)
  | _ => none

private def lookup (rs : List (String × Nat)) (b : String) : Nat :=
  ((rs.filterMap fun (t,n) => if t = b then some n else none).max?).getD 0

private def position (rs : List (String × Nat)) : Individual → Nat
  | .named _ => 0
  | .anon b => lookup rs b

/-- One round propagates levels by one edge, taking the greatest
candidate at every target. Materialise each round before the next. -/
private def propagate (edges : List (Individual × String)) : Nat → List (String × Nat)
  | 0 => []
  | n + 1 =>
    let rs := propagate edges n
    edges.map fun (i,b) => (b, position rs i + 1)

/-- A simple path cannot visit more different targets than occur in
the goal. A cycle will fail the final strict increment checks. -/
private def levels (ys : List Axiom) : String → Nat :=
  let edges := ys.filterMap link
  lookup (propagate edges (edges.map Prod.snd).eraseDups.length)

private def goal (level : String → Nat) (a : WfIri) (p : ObjPropExpr) (c : ClassExpr) :
    Axiom → Bool
  | .objectPropertyAssertion _ q (.named b) (.anon t) =>
    decide (q = p ∧ b = a ∧ level t = 1)
  | .objectPropertyAssertion _ q (.anon s) (.anon t) =>
    decide (q = p ∧ level t = level s + 1)
  | .classAssertion _ (.cls d) (.named b) =>
    d == DS.thing || (sameClass c (.cls d) && b == a)
  | .classAssertion _ (.cls d) (.anon _) => d == DS.thing || sameClass c (.cls d)
  | .declaration .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => true
  | _ => false

private def step (ys : List Axiom) (level : String → Nat) (a : WfIri) (c : ClassExpr) :
    ClassExpr → Bool
  | .someValuesFrom p d => sameClass c d && ys.all (goal level a p c)
  | _ => false

private def rule (ys : List Axiom) (level : String → Nat) (a : WfIri) (c : ClassExpr) :
    Axiom → Bool
  | .subClassOf _ d e => sameClass c d && step ys level a c e
  | .equivalentClasses _ cs => cs.any (sameClass c) && cs.any (step ys level a c)
  | _ => false

private def source (xs ys : List Axiom) (level : String → Nat) : Axiom → Bool
  | .classAssertion _ c (.named a) => xs.any (rule ys level a c)
  | _ => false

/-- Inputs enumerate resolved axiom closures. Failure is inconclusive. -/
def check (xs ys : List Axiom) : Bool := xs.any (source xs ys (levels ys))

private theorem lookup_congr {rs ss : List (String × Nat)} (same : ∀ z, z ∈ rs ↔ z ∈ ss) :
    position rs = position ss := by
  funext i
  cases i with
  | named => rfl
  | anon b =>
    simp only [position, lookup]
    apply congrArg (fun o : Option Nat => o.getD 0)
    apply Option.ext
    intro n
    simp only [List.max?_eq_some_iff, List.mem_filterMap, same]

private theorem unique (bs : List String) : bs.eraseDups.Nodup := by
  match bs with
  | [] => simp
  | b :: rest =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, unique (rest.filter fun z => !z == b)⟩
termination_by bs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem levels_congr {ys zs : List Axiom} (same : ∀ a, a ∈ ys ↔ a ∈ zs) :
    levels ys = levels zs := by
  have edges (e) : e ∈ ys.filterMap link ↔ e ∈ zs.filterMap link := by
    simp only [List.mem_filterMap, same]
  have perm : ((ys.filterMap link).map Prod.snd).eraseDups.Perm
      ((zs.filterMap link).map Prod.snd).eraseDups := by
    apply (List.perm_ext_iff_of_nodup (unique _) (unique _)).mpr
    intro b
    simp only [List.mem_eraseDups, List.mem_map, edges]
  have rounds (n : Nat) (z) : z ∈ propagate (ys.filterMap link) n ↔
      z ∈ propagate (zs.filterMap link) n := by
    induction n generalizing z with
    | zero => rfl
    | succ n ih => simp only [propagate, List.mem_map, edges, lookup_congr ih]
  funext b
  simp only [levels, perm.length_eq]
  exact congrFun (lookup_congr (rounds _)) (.anon b)

/-- The result depends only on the two sets of axioms. -/
theorem check_congr {xs xs' ys ys' : List Axiom}
    (left : ∀ a, a ∈ xs ↔ a ∈ xs') (right : ∀ a, a ∈ ys ↔ a ∈ ys') :
    check xs ys = check xs' ys' := by
  have same (a : WfIri) (c : ClassExpr) : step ys (levels ys) a c = step ys' (levels ys') a c := by
    funext d
    unfold step
    split
    · apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, List.all_eq_true, right, levels_congr right]
    · rfl
  have rules (a : WfIri) (c : ClassExpr) : rule ys (levels ys) a c = rule ys' (levels ys') a c := by
    funext ax
    unfold rule
    split <;> first | rfl | simp only [same]
  have src : source xs ys (levels ys) = source xs' ys' (levels ys') := by
    funext ax
    unfold source
    split
    · apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, left, rules]
    · rfl
  apply Bool.eq_iff_iff.mpr
  simp only [check, List.any_eq_true, src, left]

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {I : DS.Interpretation v Obj Data} {a : WfIri} {p : ObjPropExpr} {c d : ClassExpr}
    {level : String → Nat} {ys : List Axiom}

private theorem goal_sound {ax : Axiom} (ok : goal level a p c ax = true) :
    DS.SuccessorPath.Goal a p c level ax := by
  unfold goal at ok
  split at ok
  · obtain ⟨rfl, rfl, atOne⟩ := of_decide_eq_true ok
    exact ⟨rfl, 0, ⟨rfl, rfl⟩, atOne⟩
  · obtain ⟨rfl, next⟩ := of_decide_eq_true ok
    exact ⟨rfl, _, rfl, next⟩
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, sameClass_iff] at ok
    exact ok.imp_right fun h => ⟨h.1, 0, h.2, rfl⟩
  · simp only [Bool.or_eq_true, beq_iff_eq, sameClass_iff] at ok
    exact ok.imp_right fun h => ⟨h, _, rfl⟩
  all_goals first | exact True.intro | contradiction

private theorem step_sound (start : I.expr c (I.named a))
    (inc : ∀ x, I.expr c x → I.expr d x) (ok : step ys level a c d = true) :
    I.Model (fun ax => ax ∈ ys) := by
  unfold step at ok
  split at ok <;> try contradiction
  rename_i p e
  obtain ⟨same, goals⟩ := Bool.and_eq_true_iff.mp ok
  have next : ∀ x, I.expr c x → I.expr (.someValuesFrom p c) x := by
    intro x hx
    have h := inc x hx
    rw [DS.Interpretation.expr] at h ⊢
    rwa [I.expr_congr ((sameClass_iff ..).mp same)]
  exact I.model_subset (I.successor_path_model start next level)
    (fun ax ha => goal_sound (List.all_eq_true.mp goals ax ha))

theorem sound (v : DS.Vocabulary D) {xs ys : List Axiom} (h : check xs ys = true) :
    DS.Entails v (fun a => a ∈ xs) (fun a => a ∈ ys) := by
  apply (DS.entails_iff_satisfaction v ..).mpr
  intro U W J sat
  obtain ⟨ax, ha, ok⟩ := List.any_eq_true.mp h
  unfold source at ok
  split at ok <;> try contradiction
  rename_i ann c a
  have start : J.expr c (J.named a) := sat _ ha
  obtain ⟨r, hr, hit⟩ := List.any_eq_true.mp ok
  unfold rule at hit
  split at hit
  · obtain ⟨same, pass⟩ := Bool.and_eq_true_iff.mp hit
    apply step_sound start _ pass
    rw [J.expr_congr ((sameClass_iff ..).mp same)]
    exact sat _ hr
  · obtain ⟨member, found⟩ := Bool.and_eq_true_iff.mp hit
    obtain ⟨d, hd, same⟩ := List.any_eq_true.mp member
    obtain ⟨e, he, pass⟩ := List.any_eq_true.mp found
    apply step_sound start _ pass
    rw [J.expr_congr ((sameClass_iff ..).mp same)]
    exact fun x => (sat _ hr d hd e he x).mp
  · contradiction

#print axioms check_congr
#print axioms sound

end L4Factoidal.OWL.SuccessorPathCheck

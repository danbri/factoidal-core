/-
A sufficient entailment test for object cardinalities in OWL 2 Direct
Semantics (2012), Tables 4 and 5.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

For a hypothetical member of the subclass, collect conjuncts from
its immediate superclasses. Split exact cardinalities into bounds.
A conflict rules out that member. All conclusions must follow under
the same assignment of individuals. Failure leaves entailment open.
-/
import L4Factoidal.OWL.DirectCardinalBounds
import L4Factoidal.OWL.StructuralComparison

namespace L4Factoidal.OWL.CardinalBoundsCheck
open Struct Struct.Structural

private def bounds : ClassExpr → List ClassExpr
  | .exactCard n p q => [.minCard n p q, .maxCard n p q]
  | c => [c]

private def parts : ClassExpr → List ClassExpr
  | .intersection cs => cs.flatMap bounds
  | c => bounds c

private def source (a : ClassExpr) : Axiom → List ClassExpr
  | .subClassOf _ b c => if sameClass a b then parts c else []
  | .equivalentClasses _ cs => if cs.any (sameClass a) then cs.flatMap parts else []
  | _ => []

private def facts (xs : List Axiom) (a : ClassExpr) : List ClassExpr :=
  parts a ++ xs.flatMap (source a)

-- Compare at a common cardinality so both the property expression and
-- the optional qualifier must have the same structural identity.
private def lower (k : Nat) (p : ObjPropExpr) (q : Option ClassExpr) : ClassExpr → Bool
  | .minCard n r d => decide (k ≤ n) && sameClass (.minCard n p q) (.minCard n r d)
  | _ => false

private def upper (k : Nat) (p : ObjPropExpr) (q : Option ClassExpr) : ClassExpr → Bool
  | .maxCard n r d => decide (n ≤ k) && sameClass (.maxCard n p q) (.maxCard n r d)
  | _ => false

private def derives (fs : List ClassExpr) : ClassExpr → Bool
  | .minCard k p q => fs.any (lower k p q)
  | .maxCard k p q => fs.any (upper k p q)
  | c => fs.any (sameClass c)

private def conflict (fs : List ClassExpr) : ClassExpr → Bool
  | .maxCard n p q => fs.any (lower (n+1) p q)
  | _ => false

private def follows (xs : List Axiom) (a b : ClassExpr) : Bool :=
  let fs := facts xs a
  sameClass a (.cls DS.nothing) || (parts b).all (derives fs) || fs.any (conflict fs)

private def goal (xs : List Axiom) : Axiom → Bool
  | .subClassOf _ a b => follows xs a b
  | .equivalentClasses _ cs => cs.all fun a => cs.all (follows xs a)
  | .declaration .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => true
  | _ => false

def check (xs ys : List Axiom) : Bool := ys.all (goal xs)

/-- The two lists enumerate sets of axioms. Order and repetition do not matter. -/
theorem check_congr {xs xs' ys ys' : List Axiom}
    (left : ∀ a, a ∈ xs ↔ a ∈ xs') (right : ∀ a, a ∈ ys ↔ a ∈ ys') :
    check xs ys = check xs' ys' := by
  have member (a c : ClassExpr) : c ∈ facts xs a ↔ c ∈ facts xs' a := by
    simp only [facts, List.mem_append, List.mem_flatMap, left]
  have anySame (a : ClassExpr) (f : ClassExpr → Bool) :
      (facts xs a).any f = (facts xs' a).any f := by
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, member]
  have same (a : ClassExpr) : derives (facts xs a) = derives (facts xs' a) := by
    funext c
    unfold derives
    split <;> apply anySame
  have clash (a : ClassExpr) : conflict (facts xs a) = conflict (facts xs' a) := by
    funext c
    unfold conflict
    split <;> first | rfl | apply anySame
  have eq : follows xs = follows xs' := by
    funext a b
    simp only [follows, same, clash, anySame]
  have eq' : goal xs = goal xs' := by
    funext ax
    unfold goal
    split <;> first | rfl | simp only [eq]
  rw [Bool.eq_iff_iff]
  simp only [check, List.all_eq_true, right, eq']

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {I : DS.Interpretation v Obj Data} {xs : List Axiom} {x : Obj}

private theorem bounds_iff (I : DS.Interpretation v Obj Data) (x : Obj) (c : ClassExpr) :
    I.expr c x ↔ ∀ d ∈ bounds c, I.expr d x := by
  unfold bounds
  split
  · simp [I.exact_iff_bounds]
  · simp

private theorem parts_iff (I : DS.Interpretation v Obj Data) (x : Obj) (c : ClassExpr) :
    I.expr c x ↔ ∀ d ∈ parts c, I.expr d x := by
  unfold parts
  split
  · rw [DS.Interpretation.expr]
    constructor
    · intro h d hd
      obtain ⟨b,hb,mem⟩ := List.mem_flatMap.mp hd
      exact (bounds_iff I x b).mp (h b hb) d mem
    · intro h b hb
      exact (bounds_iff I x b).mpr fun d hd => h d (List.mem_flatMap.mpr ⟨b,hb,hd⟩)
  · exact bounds_iff I x _

private theorem facts_sound (sat : I.Satisfies fun a => a ∈ xs)
    {a : ClassExpr} (ma : I.expr a x) : ∀ d ∈ facts xs a, I.expr d x := by
  intro d hd
  rcases List.mem_append.mp hd with ha | rest
  · exact (parts_iff I x a).mp ma d ha
  obtain ⟨ax,mem,h⟩ := List.mem_flatMap.mp rest
  unfold source at h
  split at h
  · split at h
    · rename_i eq
      rw [I.expr_congr ((sameClass_iff _ _).mp eq)] at ma
      exact (parts_iff I x _).mp (sat _ mem x ma) d h
    · contradiction
  · split at h
    · rename_i ok
      obtain ⟨b,hb,eq⟩ := List.any_eq_true.mp ok
      obtain ⟨c,hc,hd⟩ := List.mem_flatMap.mp h
      rw [I.expr_congr ((sameClass_iff _ _).mp eq)] at ma
      exact (parts_iff I x c).mp ((sat _ mem b hb c hc x).mp ma) d hd
    · contradiction
  · contradiction

variable {fs : List ClassExpr} (known : ∀ d ∈ fs, I.expr d x)
    {k : Nat} {p : ObjPropExpr} {q : Option ClassExpr}

include known in
private theorem lower_sound (h : fs.any (lower k p q) = true) :
    I.expr (.minCard k p q) x := by
  obtain ⟨c,mem,ok⟩ := List.any_eq_true.mp h
  unfold lower at ok
  split at ok
  · simp only [Bool.and_eq_true, decide_eq_true_eq, sameClass_iff] at ok
    apply I.minCard_weaken ok.1
    rw [I.expr_congr ok.2]
    exact known _ mem
  · contradiction

include known in
private theorem upper_sound (h : fs.any (upper k p q) = true) :
    I.expr (.maxCard k p q) x := by
  obtain ⟨c,mem,ok⟩ := List.any_eq_true.mp h
  unfold upper at ok
  split at ok
  · simp only [Bool.and_eq_true, decide_eq_true_eq, sameClass_iff] at ok
    apply I.maxCard_weaken ok.1
    rw [I.expr_congr ok.2]
    exact known _ mem
  · contradiction

include known in
private theorem derives_sound {c : ClassExpr} (h : derives fs c = true) : I.expr c x := by
  unfold derives at h
  split at h
  · exact lower_sound known h
  · exact upper_sound known h
  · obtain ⟨d,mem,eq⟩ := List.any_eq_true.mp h
    rw [I.expr_congr ((sameClass_iff _ _).mp eq)]
    exact known d mem

private theorem follows_sound (sat : I.Satisfies fun a => a ∈ xs)
    {a b : ClassExpr} (h : follows xs a b = true) (ma : I.expr a x) : I.expr b x := by
  have holds := facts_sound sat ma
  simp only [follows, Bool.or_eq_true, List.all_eq_true, List.any_eq_true] at h
  rcases h with (bot | every) | ⟨c,mem,ok⟩
  · rw [I.expr_congr ((sameClass_iff _ _).mp bot), DS.Interpretation.expr] at ma
    exact False.elim (I.nothing x ma)
  · exact (parts_iff I x b).mpr fun d hd => derives_sound holds (every d hd)
  · unfold conflict at ok
    split at ok
    · exact False.elim (I.incompatible_bounds (Nat.lt_succ_self _)
        (lower_sound holds ok) (holds _ mem))
    · contradiction

private theorem goal_sound (sat : I.Satisfies fun a => a ∈ xs)
    {ax : Axiom} (h : goal xs ax = true) : I.holds ax := by
  unfold goal at h
  split at h
  · exact fun _ ma => follows_sound sat h ma
  · simp only [List.all_eq_true] at h
    intro a ha b hb x
    exact ⟨follows_sound sat (h a ha b hb), follows_sound sat (h b hb a ha)⟩
  all_goals first | exact True.intro | contradiction

/-- Empty in the *same* interpretation and anonymous assignment as the
premises. This can be used under another restriction, at every successor. -/
def empty (xs : List Axiom) (c : ClassExpr) : Bool :=
  follows xs c (.cls DS.nothing)

theorem empty_sound (sat : I.Satisfies fun a => a ∈ xs) {c : ClassExpr}
    (h : empty xs c = true) : ∀ y, ¬ I.expr c y := by
  intro y mem
  have no : I.expr (.cls DS.nothing) y := follows_sound sat h mem
  rw [DS.Interpretation.expr] at no
  exact I.nothing y no

#print axioms empty_sound
theorem sound (v : DS.Vocabulary D) {xs ys : List Axiom} (h : check xs ys = true) :
    DS.Entails v (fun a => a ∈ xs) (fun a => a ∈ ys) := by
  apply (DS.entails_iff_satisfaction v ..).mpr
  intro U W J sat
  exact J.satisfies_model fun a mem => goal_sound sat (List.all_eq_true.mp h a mem)

#print axioms sound
#print axioms check_congr
end L4Factoidal.OWL.CardinalBoundsCheck

/-
Sufficient conditions for OWL 2 Direct Semantics entailments using
object properties with enumerated ranges (Tables 4, 5, 6 and 10).
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Enumerations bound the range, never the entire universe. A loop at
every written individual covers every denotation even without unique
names. All goal axioms use a single assignment of anonymous individuals.
-/
import L4Factoidal.OWL.DirectNominalRelations
import L4Factoidal.OWL.DirectExpressionLaws
import L4Factoidal.OWL.StructuralComparison

namespace L4Factoidal.OWL.NominalRelationCheck
open Struct Struct.Structural

local instance : DecidableEq ObjPropExpr := by
  intro x y
  cases x <;> cases y <;> simp <;> infer_instance

local instance : DecidableEq Individual := by
  intro x y
  cases x <;> cases y <;> simp <;> infer_instance

private def rangeOf (p : ObjPropExpr) : Axiom → Option ClassExpr
  | .objectPropertyRange _ q c => if p = q then some c else none
  | _ => none

private def supers (c : ClassExpr) : Axiom → List ClassExpr
  | .subClassOf _ d e => if sameClass c d then [e] else []
  | .equivalentClasses _ cs => if cs.any (sameClass c) then cs else []
  | _ => []

private def enumeration : ClassExpr → Option (List Individual)
  | .oneOf is => some is
  | _ => none

/-- Direct range descriptions and their immediate superclasses. A
single cover suffices even when there are several independent bounds. -/
private def covers (xs : List Axiom) (p : ObjPropExpr) : List (List Individual) :=
  ((xs.filterMap (rangeOf p)).flatMap fun c => c :: xs.flatMap (supers c)).filterMap enumeration

private def given (p : ObjPropExpr) (k : ObjPropChar) : Axiom → Bool
  | .objectPropertyCharacteristic _ l q => decide (p = q ∧ k = l)
  | _ => false

private def target (p : ObjPropExpr) (i : Individual) : Axiom → Option Individual
  | .objectPropertyAssertion _ q j k => if p = q ∧ i = j then some k else none
  | _ => none

private def loops (xs : List Axiom) (p : ObjPropExpr) (is : List Individual) : Bool :=
  is.all fun i => (xs.filterMap (target p i)).contains i

private def diagonal (xs : List Axiom) (p : ObjPropExpr) : Bool :=
  xs.any (given p .inverseFunctional) && (covers xs p).any (loops xs p)

private def symmetric (xs : List Axiom) (p : ObjPropExpr) : Bool :=
  xs.any (given p .symmetric) || diagonal xs p

private def transitive (xs : List Axiom) (p : ObjPropExpr) : Bool :=
  xs.any (given p .transitive) || diagonal xs p ||
    (xs.any (given p .symmetric) && (covers xs p).any fun is =>
      decide (is.eraseDups.length ≤ 2) && loops xs p is)

private def within (xs : List Axiom) (p : ObjPropExpr) (js : List Individual) : Bool :=
  (covers xs p).any fun is => is.all (js.contains ·)

private def goal (xs : List Axiom) : Axiom → Bool
  | .objectPropertyCharacteristic _ .symmetric p => symmetric xs p
  | .objectPropertyCharacteristic _ .transitive p => transitive xs p
  | .objectPropertyDomain _ p (.oneOf js) => symmetric xs p && within xs p js
  | .objectPropertyRange _ p (.oneOf js) => within xs p js
  | .objectPropertyAssertion _ p i j => (xs.filterMap (target p i)).contains j
  | .classAssertion _ (.cls c) _ => c == DS.thing
  | .classAssertion _ (.someValuesFrom p (.cls c)) i =>
      c == DS.thing && (xs.filterMap (target p i)).any (fun _ => true)
  | .declaration .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => true
  | _ => false

/-- Premise and goal are presentations of axiom closures. A negative
check makes no assertion about entailment. -/
def check (xs ys : List Axiom) : Bool := ys.all (goal xs)

theorem check_congr {xs xs' ys ys' : List Axiom}
    (left : ∀ a, a ∈ xs ↔ a ∈ xs') (right : ∀ a, a ∈ ys ↔ a ∈ ys') :
    check xs ys = check xs' ys' := by
  have same (p is) : is ∈ covers xs p ↔ is ∈ covers xs' p := by
    simp only [covers, List.mem_filterMap, List.mem_flatMap, List.mem_cons, left]
  have eq : goal xs = goal xs' := by
    funext a
    unfold goal
    split <;> first
      | rfl
      | apply Bool.eq_iff_iff.mpr
        simp only [symmetric, transitive, diagonal, within, loops, Bool.and_eq_true,
          Bool.or_eq_true, List.any_eq_true, List.all_eq_true, List.contains_iff_mem,
          List.mem_filterMap, same, left]
  apply Bool.eq_iff_iff.mpr
  simp only [check, List.all_eq_true, right, eq]

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {I : DS.Interpretation v Obj Data} {xs : List Axiom} {p : ObjPropExpr}
    {is js : List Individual} (sat : I.Satisfies fun a => a ∈ xs)

include sat

private theorem cover_sound (mem : is ∈ covers xs p) :
    ∀ x y, I.op p x y → I.expr (.oneOf is) y := by
  obtain ⟨d,hd,read⟩ := List.mem_filterMap.mp mem
  have eq : d = .oneOf is := by cases d <;> simp_all only [enumeration, reduceCtorEq, Option.some.injEq]
  subst d
  obtain ⟨c,hc,use⟩ := List.mem_flatMap.mp hd
  obtain ⟨ax,hax,range⟩ := List.mem_filterMap.mp hc
  intro x y edge
  have inRange : I.expr c y := by
    unfold rangeOf at range
    split at range
    · split at range
      · rename_i same
        cases same
        cases range
        exact sat _ hax x y edge
      · contradiction
    · contradiction
  rcases List.mem_cons.mp use with equal | other
  · rw [equal]; exact inRange
  obtain ⟨s,hs,link⟩ := List.mem_flatMap.mp other
  unfold supers at link
  split at link
  · split at link
    · rename_i same
      rw [I.expr_congr ((sameClass_iff ..).mp same)] at inRange
      rw [List.mem_singleton.mp link]
      exact sat _ hs y inRange
    · contradiction
  · split at link
    · rename_i any
      obtain ⟨e,he,same⟩ := List.any_eq_true.mp any
      rw [I.expr_congr ((sameClass_iff ..).mp same)] at inRange
      exact (sat _ hs e he _ link y).mp inRange
    · contradiction
  · contradiction

private theorem given_sound {k : ObjPropChar} (ok : xs.any (given p k) = true) :
    I.characteristic k p := by
  obtain ⟨a,ha,found⟩ := List.any_eq_true.mp ok
  unfold given at found
  split at found
  · obtain ⟨rfl,rfl⟩ := of_decide_eq_true found
    exact sat _ ha
  · contradiction

private theorem edge_sound {i j : Individual} (mem : j ∈ xs.filterMap (target p i)) :
    I.op p (I.individual i) (I.individual j) := by
  obtain ⟨a,ha,found⟩ := List.mem_filterMap.mp mem
  unfold target at found
  split at found
  · split at found
    · rename_i eq
      obtain ⟨rfl,rfl⟩ := eq
      cases found
      exact sat _ ha
    · contradiction
  · contradiction

private theorem loops_sound (ok : loops xs p is = true) :
    ∀ x, I.expr (.oneOf is) x → I.op p x x := by
  intro x hx
  rw [DS.Interpretation.expr] at hx
  obtain ⟨i,hi,rfl⟩ := hx
  exact edge_sound sat (List.contains_iff_mem.mp (List.all_eq_true.mp ok i hi))

private theorem diagonal_sound (ok : diagonal xs p = true) :
    ∀ x y, I.op p x y → x = y := by
  obtain ⟨inv,someLoops⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,mem,all⟩ := List.any_eq_true.mp someLoops
  exact I.diagonal_of_inverseFunctional (given_sound sat inv) (cover_sound sat mem) (loops_sound sat all)

private theorem symmetric_sound (ok : symmetric xs p = true) :
    I.characteristic .symmetric p := by
  rcases Bool.or_eq_true_iff.mp ok with sym | diag
  · exact given_sound sat sym
  · exact I.symmetric_of_diagonal (diagonal_sound sat diag)

private theorem transitive_sound (ok : transitive xs p = true) :
    I.characteristic .transitive p := by
  simp only [transitive, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true,
    decide_eq_true_eq] at ok
  rcases ok with (givenAx | diag) | ⟨sym, is, mem, bound, all⟩
  · exact given_sound sat (List.any_eq_true.mpr givenAx)
  · exact I.transitive_of_diagonal (diagonal_sound sat diag)
  · refine I.transitive_of_symmetric_small_range (given_sound sat (List.any_eq_true.mpr sym))
      (cover_sound sat mem) (loops_sound sat all) ?_
    intro many
    have cover : ∀ i ∈ is, i ∈ is.eraseDups := fun _ h => List.mem_eraseDups.mpr h
    exact (by decide : ¬ 3 ≤ 2) (Nat.le_trans (I.oneOf_upper cover many) bound)

private theorem within_sound (ok : within xs p js = true) :
    ∀ x y, I.op p x y → I.expr (.oneOf js) y := by
  simp only [within, List.any_eq_true, List.all_eq_true, List.contains_iff_mem] at ok
  obtain ⟨is,mem,sub⟩ := ok
  intro x y edge
  have hy := cover_sound sat mem x y edge
  rw [DS.Interpretation.expr] at hy ⊢
  obtain ⟨i,hi,rfl⟩ := hy
  exact ⟨i, sub i hi, rfl⟩

private theorem goal_sound {a : Axiom} (ok : goal xs a = true) : I.holds a := by
  unfold goal at ok
  split at ok
  · exact symmetric_sound sat ok
  · exact transitive_sound sat ok
  · obtain ⟨sym,bound⟩ := Bool.and_eq_true_iff.mp ok
    exact I.domain_of_symmetric (symmetric_sound sat sym) (within_sound sat bound)
  · exact within_sound sat ok
  · exact edge_sound sat (List.contains_iff_mem.mp ok)
  · cases eq_of_beq ok
    rw [DS.Interpretation.holds, DS.Interpretation.expr]
    exact I.thing _
  · obtain ⟨top,edge⟩ := Bool.and_eq_true_iff.mp ok
    cases eq_of_beq top
    obtain ⟨_,mem,_⟩ := List.any_eq_true.mp edge
    rw [DS.Interpretation.holds, DS.Interpretation.expr]
    refine ⟨_, edge_sound sat mem, ?_⟩
    rw [DS.Interpretation.expr]
    exact I.thing _
  all_goals first | exact True.intro | contradiction

omit sat in
theorem sound (v : DS.Vocabulary D) {xs ys : List Axiom} (h : check xs ys = true) :
    DS.Entails v (fun a => a ∈ xs) (fun a => a ∈ ys) := by
  apply (DS.entails_iff_satisfaction v ..).mpr
  intro o d J premise
  exact J.satisfies_model fun a mem => goal_sound premise (List.all_eq_true.mp h a mem)

#print axioms sound
#print axioms check_congr

end L4Factoidal.OWL.NominalRelationCheck

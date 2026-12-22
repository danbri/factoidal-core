/-
A sufficient inconsistency test for OWL 2 Direct Semantics, Tables 4–6
and 10. The input enumerates a resolved axiom closure in one scope.

At each asserted class and one existential step below it, collect
mandatory existential restrictions. An inverse link makes the parent
a known successor of the child. Search for pairwise disjoint filler
classes in excess of an unqualified cardinality bound.
-/
import L4Factoidal.OWL.DirectDisjointFillers
import L4Factoidal.OWL.InverseTransferClash

namespace L4Factoidal.OWL.DisjointFillersCheck
open Struct

local instance : DecidableEq ObjPropExpr := by
  intro a b
  cases a <;> cases b <;> simp <;> infer_instance

private def filler (p : ObjPropExpr) : ClassExpr → Option ClassExpr
  | .someValuesFrom q c => if q = p then some c else none
  | _ => none

private def apart (xs : List Axiom) (c d : ClassExpr) : Bool :=
  ImpliedClash.checkAt xs 0 [c,d]

/-- Greedily retain a class only when it is provably disjoint from
every class already retained. Losing a larger family to the choice of
order can only leave the result undecided. -/
private def select (xs : List Axiom) : List ClassExpr → List ClassExpr
  | [] => []
  | c :: cs =>
    let rest := select xs cs
    if rest.all (apart xs c) then c :: rest else rest

private abbrev Extras := ObjPropExpr → List ClassExpr

private def conflict (xs : List Axiom) (here : List ClassExpr) (extra : Extras) : ClassExpr → Bool
  | .maxCard n p none | .exactCard n p none =>
    let cs := extra p ++ here.filterMap (filler p)
    decide (n < cs.length) && decide (n < (select xs cs).length)
  | _ => false

private def child (xs : List Axiom) (here : List ClassExpr) : ClassExpr → Bool
  | .someValuesFrom p c =>
    let there := ImpliedClash.consequencesAt xs [c]
    let extra := fun q => if q ∈ InverseTransferClash.backward xs p then [.intersection here] else []
    there.any (conflict xs there extra)
  | _ => false

private def root (xs : List Axiom) : Axiom → Bool
  | .classAssertion _ c _ =>
    let here := ImpliedClash.consequencesAt xs [c]
    here.any (conflict xs here (fun _ => [])) || here.any (child xs here)
  | _ => false

/-- A negative result carries no satisfiability claim. -/
def check (xs : List Axiom) : Bool := xs.any (root xs)

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {I : DS.Interpretation v Obj Data} {xs : List Axiom} {x : Obj}
    {here : List ClassExpr} {p q : ObjPropExpr}
    (sat : I.Satisfies fun a => a ∈ xs) (all : ∀ c ∈ here, I.expr c x)

include sat in
private theorem select_sound (cs : List ClassExpr) :
    select xs cs ⊆ cs ∧
    (select xs cs).Pairwise (fun c d => ∀ z, I.expr c z → I.expr d z → False) := by
  induction cs with
  | nil => exact ⟨fun _ h => h, List.Pairwise.nil⟩
  | cons c cs ih =>
    rw [select]
    split
    · rename_i ok
      refine ⟨List.cons_subset_cons _ ih.1, List.pairwise_cons.mpr ⟨?_,ih.2⟩⟩
      intro d hd z left right
      exact ImpliedClash.checkAt_sound sat (x := z) (cs := [c,d])
        (by simp [left,right]) (List.all_eq_true.mp ok d hd)
    · exact ⟨fun _ h => List.mem_cons_of_mem c (ih.1 h), ih.2⟩

include sat all

private theorem conflict_sound {extra : Extras}
    (ok : ∀ p, ∀ c ∈ extra p, I.expr (.someValuesFrom p c) x)
    (hit : here.any (conflict xs here extra) = true) : False := by
  have over (n : Nat) (p : ObjPropExpr)
      (cap : I.expr (.maxCard n p none) x)
      (lt : n < (select xs (extra p ++ here.filterMap (filler p))).length) : False := by
    obtain ⟨sub, disjoint⟩ := select_sound sat (extra p ++ here.filterMap (filler p))
    apply I.exceeds_of_disjoint_fillers _ disjoint cap lt
    intro c hc
    rcases List.mem_append.mp (sub hc) with old | new
    · exact ok p c old
    obtain ⟨d,hd,h⟩ := List.mem_filterMap.mp new
    unfold filler at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    subst_vars
    exact all _ hd
  obtain ⟨c,hc,h⟩ := List.any_eq_true.mp hit
  have mem := all c hc
  unfold conflict at h
  split at h <;> try contradiction
  · exact over _ _ mem (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2)
  · exact over _ _ ((I.exact_iff_bounds ..).mp mem).2
      (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2)

private theorem child_sound (hit : here.any (child xs here) = true) : False := by
  obtain ⟨c,hc,h⟩ := List.any_eq_true.mp hit
  have mem := all c hc
  unfold child at h
  split at h <;> try contradiction
  rename_i p d
  rw [DS.Interpretation.expr] at mem
  obtain ⟨y,edge,inside⟩ := mem
  have there := ImpliedClash.consequencesAt_sound sat (x := y) (cs := [d]) (by simpa)
  refine conflict_sound sat there ?_ h
  intro q f hf
  split at hf <;> try contradiction
  cases List.mem_singleton.mp hf
  exact I.predecessor_filler all edge (fun _ _ e => InverseTransferClash.backward_sound sat e q (by assumption))

omit sat all in
theorem sound (v : DS.Vocabulary D) {xs : List Axiom} (h : check xs = true) :
    ¬ DS.Satisfiable v (fun a => a ∈ xs) := by
  rw [DS.satisfiable_iff_satisfied]
  rintro ⟨Obj,Data,I,sat⟩
  obtain ⟨a,ha,hit⟩ := List.any_eq_true.mp h
  unfold root at hit
  split at hit <;> try contradiction
  rename_i anns c i
  have seed : I.expr c (I.individual i) := sat _ ha
  have facts := ImpliedClash.consequencesAt_sound sat (x := I.individual i) (cs := [c]) (by simpa)
  rcases Bool.or_eq_true_iff.mp hit with atRoot | atChild
  · exact conflict_sound sat facts (extra := fun _ => []) (by simp) atRoot
  · exact child_sound sat facts atChild

#print axioms sound
end L4Factoidal.OWL.DisjointFillersCheck

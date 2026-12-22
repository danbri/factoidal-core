/-
A sufficient inconsistency check for OWL 2 Direct Semantics, Tables
4–6 and 10. A common target supplied by a nominal and a universal
inclusion can force a bound on every object's outgoing degree.

The input enumerates a resolved axiom closure in a single scope.
A failed search gives no satisfiability result.
-/
import L4Factoidal.OWL.DirectDomainBound
import L4Factoidal.OWL.InverseTransferClash

namespace L4Factoidal.OWL.DomainBoundCheck
open Struct Struct.Structural

local instance : DecidableEq Individual := by
  intro a b
  cases a <;> cases b <;> simp <;> infer_instance

local instance : DecidableEq ObjPropExpr := by
  intro a b
  cases a <;> cases b <;> simp <;> infer_instance

private def nominal (p : ObjPropExpr) : ClassExpr → Option (ObjPropExpr × Individual)
  | .oneOf [i] => some (p,i)
  | _ => none

private def links (xs : List Axiom) : ClassExpr → List (ObjPropExpr × Individual)
  | .hasValue p i => [(p,i)]
  | .someValuesFrom p c => (ImpliedClash.consequencesAt xs [c]).filterMap (nominal p)
  | _ => []

private def larger (n : Nat) : ClassExpr → Bool
  | .minCard k _ _ | .exactCard k _ _ => decide (n < k)
  | _ => false

private def needs (xs : List Axiom) (n : Nat) : Axiom → Bool
  | .classAssertion _ c _ => (ImpliedClash.consequencesAt xs [c]).any (larger n)
  | _ => false

/-- A qualified upper bound constrains the domain only after the
qualifier has independently been shown to cover every object. -/
private def conflict (xs : List Axiom) (every : List ClassExpr) (q : ObjPropExpr) :
    ClassExpr → Bool
  | .maxCard n p c | .exactCard n p c =>
    decide (p = q) && c.all (fun d => every.any (sameClass d)) &&
      (decide (n = 0) || xs.any (needs xs n))
  | _ => false

private def cap (xs : List Axiom) (every : List ClassExpr)
    (q : ObjPropExpr) (i : Individual) : Axiom → Bool
  | .classAssertion _ c j => decide (i = j) &&
    (ImpliedClash.consequencesAt xs [c]).any (conflict xs every q)
  | _ => false

def check (xs : List Axiom) : Bool :=
  let every := ImpliedClash.consequencesAt xs []
  (every.flatMap (links xs)).any fun (p,i) =>
    (InverseTransferClash.backward xs p).any fun q => xs.any (cap xs every q i)

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {I : DS.Interpretation v Obj Data} {xs : List Axiom} {p q : ObjPropExpr}
    {c : ClassExpr} {i : Individual} {x : Obj} {n : Nat}
    (sat : I.Satisfies fun a => a ∈ xs)

include sat

private theorem link_sound (inside : I.expr c x) (h : (p,i) ∈ links xs c) :
    I.op p x (I.individual i) := by
  unfold links at h
  split at h <;> try contradiction
  · cases List.mem_singleton.mp h
    rwa [DS.Interpretation.expr] at inside
  · rename_i r a
    rw [DS.Interpretation.expr] at inside
    obtain ⟨y, edge, mem⟩ := inside
    obtain ⟨d,hd,hit⟩ := List.mem_filterMap.mp h
    have holds := ImpliedClash.consequencesAt_sound sat (x := y) (cs := [a]) (by simpa) d hd
    unfold nominal at hit
    split at hit <;> cases hit
    rwa [(I.singleton_filler _ _).mp holds]

private theorem larger_sound (hit : xs.any (needs xs n) = true) :
    Direct.AtLeast (n+1) (fun _ : Obj => True) := by
  obtain ⟨a,ha,test⟩ := List.any_eq_true.mp hit
  unfold needs at test
  split at test <;> try contradiction
  rename_i anns c i
  obtain ⟨d,hd,yes⟩ := List.any_eq_true.mp test
  have member : I.expr c (I.individual i) := sat _ ha
  have lo := ImpliedClash.consequencesAt_sound sat (x := I.individual i)
    (cs := [c]) (by simpa) d hd
  unfold larger at yes
  split at yes <;> try contradiction
  · exact (I.minCard_domain lo).weaken (of_decide_eq_true yes) fun _ h => h
  · exact (I.minCard_domain ((I.exact_iff_bounds ..).mp lo).1).weaken
      (of_decide_eq_true yes) fun _ h => h

private theorem conflict_sound {every : List ClassExpr}
    (global : ∀ y, ∀ d ∈ every, I.expr d y) (reach : ∀ y, I.op q x y)
    (mem : I.expr c x) (hit : conflict xs every q c = true) : False := by
  have impossible (k : Nat) (qual : Option ClassExpr)
      (hi : I.expr (.maxCard k q qual) x)
      (covers : ∀ d ∈ qual, ∃ t ∈ every, sameClass d t = true)
      (yes : k = 0 ∨ xs.any (needs xs k) = true) : False := by
    have full : ∀ y, ∀ d ∈ qual, I.expr d y := by
      intro y d hd
      obtain ⟨t,ht,eq⟩ := covers d hd
      rw [I.expr_congr ((sameClass_iff ..).mp eq)]
      exact global y t ht
    apply I.domain_bound reach full hi
    rcases yes with rfl | more
    · obtain ⟨w⟩ := I.objNonempty
      exact ⟨fun _ => w, fun i j _ => Fin.ext (by omega), fun _ => trivial⟩
    · exact larger_sound sat more
  unfold conflict at hit
  split at hit <;> try contradiction
  all_goals
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Option.all_eq_true, List.any_eq_true] at hit
    obtain ⟨⟨rfl,covered⟩,enough⟩ := hit
  · exact impossible _ _ mem covered (enough.imp_right List.any_eq_true.mpr)
  · exact impossible _ _ ((I.exact_iff_bounds ..).mp mem).2 covered
      (enough.imp_right List.any_eq_true.mpr)

omit sat in
theorem sound (v : DS.Vocabulary D) {xs : List Axiom} (h : check xs = true) :
    ¬ DS.Satisfiable v (fun a => a ∈ xs) := by
  rw [DS.satisfiable_iff_satisfied]
  rintro ⟨Obj,Data,I,sat⟩
  obtain ⟨⟨p,i⟩,link,test⟩ := List.any_eq_true.mp h
  obtain ⟨c,hc,hi⟩ := List.mem_flatMap.mp link
  obtain ⟨q,hq,hit⟩ := List.any_eq_true.mp test
  obtain ⟨a,ha,upper⟩ := List.any_eq_true.mp hit
  have global (y : Obj) := ImpliedClash.consequencesAt_sound sat (x := y) (cs := []) (by simp)
  have reach (y : Obj) : I.op q (I.individual i) y :=
    InverseTransferClash.backward_sound sat (link_sound sat (global y c hc) hi) q hq
  unfold cap at upper
  split at upper <;> try contradiction
  rename_i anns d j
  obtain ⟨eq,yes⟩ := Bool.and_eq_true_iff.mp upper
  cases of_decide_eq_true eq
  obtain ⟨e,he,ok⟩ := List.any_eq_true.mp yes
  have member : I.expr d (I.individual i) := sat _ ha
  exact conflict_sound sat global reach
    (ImpliedClash.consequencesAt_sound sat (x := I.individual i) (cs := [d]) (by simpa) e he) ok

#print axioms sound
end L4Factoidal.OWL.DomainBoundCheck

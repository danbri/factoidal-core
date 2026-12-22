/-
A sufficient inconsistency check for disjoint classes and self edges.
The result is independent of the order of the axioms. Failure gives
no answer to the consistency question.
-/
import L4Factoidal.OWL.DirectSelf
import L4Factoidal.OWL.StructuralComparison

namespace L4Factoidal.OWL.SelfClash
open Struct Struct.Structural

local instance : DecidableEq Individual := by
  intro x y
  cases x <;> cases y <;> simp <;> infer_instance

private def loop (p : ObjPropExpr) (s : Individual) : Axiom → Bool
  | .objectPropertyAssertion _ q a b =>
    decide (DS.selfProperty p = DS.selfProperty q ∧ s = a ∧ s = b)
  | _ => false

private def conflict (xs : List Axiom) (cs : List ClassExpr) : ClassExpr → Bool
  | .hasSelf p => cs.any fun c =>
    decide (sameClass c (.hasSelf p) ≠ true) && xs.any fun
      | .classAssertion _ d s => sameClass c d && xs.any (loop p s)
      | _ => false
  | _ => false

def check (xs : List Axiom) : Bool :=
  xs.any fun
    | .disjointClasses _ cs => cs.any (conflict xs cs)
    | _ => false

theorem sound {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D)
    {xs : List Axiom} (h : check xs = true) :
    ¬ DS.Satisfiable v (fun a => a ∈ xs) := by
  obtain ⟨e,dis,ok⟩ := List.any_eq_true.mp h
  split at ok <;> try contradiction
  obtain ⟨r,hp,yes⟩ := List.any_eq_true.mp ok
  unfold conflict at yes
  split at yes <;> try contradiction
  obtain ⟨c,hc,ine⟩ := List.any_eq_true.mp yes
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at ine
  obtain ⟨distinct,f,fact,mem⟩ := ine
  split at mem <;> try contradiction
  simp only [Bool.and_eq_true, sameClass_iff, List.any_eq_true] at mem
  obtain ⟨eq,g,edge,matched⟩ := mem
  unfold loop at matched
  split at matched <;> try contradiction
  obtain ⟨same,rfl,rfl⟩ := of_decide_eq_true matched
  exact DS.self_conflict v dis hc hp (mt (sameClass_iff _ _).mpr distinct) fact eq edge same

/-- Repeated axioms and order have no effect on the verdict. -/
theorem check_congr {xs ys : List Axiom} (same : ∀ a, a ∈ xs ↔ a ∈ ys) :
    check xs = check ys := by
  have any (test : Axiom → Bool) : xs.any test = ys.any test := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, same]
  have each (cs : List ClassExpr) : conflict xs cs = conflict ys cs := by
    funext r
    unfold conflict
    split <;> simp only [any]
  simp only [check, each, any]

#print axioms sound
#print axioms check_congr
end L4Factoidal.OWL.SelfClash

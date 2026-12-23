/-
OWL 2 Structural Specification §11.2, second edition, 11 December 2012.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#The_Restrictions_on_the_Axiom_Closure

Enumerate the strict comparisons required directly by property chains.
The input is a finite presentation of the supplied axiom set. Closing
these comparisons under the order conditions is a separate step.
-/
import L4Factoidal.OWL.GlobalHierarchy
import L4Factoidal.OWL.Structure

namespace L4Factoidal.OWL.RoleComparisons
open Struct Struct.Structural Struct.DL

local instance : DecidableEq ObjPropExpr := by
  intro x y
  cases x <;> cases y <;> simp <;> infer_instance

/-- Removing a recursive end can exempt only the target. If it occurs
at both ends of a longer chain, either removal leaves an occurrence.
The two-term transitivity case is handled separately. -/
private def keepTarget (ps : List ObjPropExpr) (q : ObjPropExpr) : Bool :=
  decide ((ps = q :: ps.tail → q ∈ ps.tail) ∧
    (ps = ps.dropLast ++ [q] → q ∈ ps.dropLast))

private theorem ends_iff (ps : List ObjPropExpr) (p q : ObjPropExpr) (mem : p ∈ ps) :
    (p ≠ q ∨ keepTarget ps q = true) ↔
      (∀ rest, ps = q :: rest → p ∈ rest) ∧ (∀ init, ps = init ++ [q] → p ∈ init) := by
  by_cases eq : p = q
  · subst p
    simp only [ne_eq, not_true_eq_false, false_or, keepTarget, decide_eq_true_eq]
    constructor
    · rintro ⟨left, right⟩
      constructor
      · intro rest e
        simpa only [e, List.tail_cons] using left (by simp [e])
      · intro init e
        simpa only [e, List.dropLast_concat] using right (by simp [e])
    · exact fun ⟨left, right⟩ => ⟨left _, right _⟩
  · refine iff_of_true (.inl eq) ⟨?_, ?_⟩
    · intro rest e
      simpa [e, eq] using mem
    · intro init e
      simpa [e, eq] using mem

/-- Test the ordered operands before forgetting repetitions. Only the
named top property has the unconditional exemption. -/
private def smaller (ps : List ObjPropExpr) (q : ObjPropExpr) : List ObjPropExpr :=
  if 2 ≤ ps.length ∧ q ≠ .prop DS.topObject ∧ ps ≠ [q, q] then
    let keep := keepTarget ps q
    ps.filter fun p => p != q || keep
  else []

private theorem mem_smaller (ps : List ObjPropExpr) (p q : ObjPropExpr) :
    p ∈ smaller ps q ↔ 2 ≤ ps.length ∧ Required ps q p := by
  simp only [smaller, List.mem_ite_nil_right, List.mem_filter, Bool.or_eq_true,
    bne_iff_ne, Required, and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right (ends_iff ps p q)

private def fromAxiom : Axiom → List (ObjPropExpr × ObjPropExpr)
  | .subObjectPropertyOf _ sub q => (smaller (subOperands sub) q).map (·, q)
  | _ => []

/-- Pairs of chain operand and target, keeping the direction of both
expressions. Only membership in this enumeration is significant. -/
def comparisons (o : Ontology) : List (ObjPropExpr × ObjPropExpr) :=
  o.axioms.flatMap fromAxiom

theorem mem_comparisons (o : Ontology) (p q : ObjPropExpr) :
    (p, q) ∈ comparisons o ↔ Comparison (ontologyId o.written).axioms p q := by
  rw [comparisons, List.mem_flatMap]
  constructor
  · rintro ⟨a, mem, pair⟩
    unfold fromAxiom at pair
    split at pair
    · obtain ⟨_, selected, eq⟩ := List.mem_map.mp pair
      cases eq
      exact ⟨_, _, ⟨_, mem, rfl⟩, (mem_smaller ..).mp selected⟩
    · contradiction
  · rintro ⟨_, _, ⟨a, mem, eq⟩, required⟩
    cases a <;> cases eq
    exact ⟨_, mem, List.mem_map.mpr ⟨_, (mem_smaller ..).mpr required, rfl⟩⟩

#print axioms mem_comparisons
end L4Factoidal.OWL.RoleComparisons

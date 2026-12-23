/-
OWL 2 Structural Specification, second edition, §§11.1–11.2.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#The_Restrictions_on_the_Axiom_Closure

Regularity is a restriction on the structural axiom closure. It is
independent of the validity of a chain implication in a model.
-/
import L4Factoidal.OWL.GlobalHierarchy

namespace L4Factoidal.OWL.Struct.DL
open L4Factoidal.RDF Structural

variable {ax : AxiomId → Prop} {p q : WfIri} {ann : Annotations}

/-- When all comparisons have one named target, a return path to
either orientation of an operand is the only possible obstruction.
The axiom set can contain arbitrary single-property inclusions,
equivalences, inverse and symmetry axioms. -/
theorem regular_one_target
    (one : ∀ u v, Comparison ax u v → v = .prop p) :
    Regular ax ↔ ∀ u, Comparison ax u (.prop p) →
      ¬ Reach ax (.prop p) u ∧ ¬ Reach ax (.prop p) (inv u) := by
  constructor
  · intro ok u h
    have lt := Forced.chain h
    refine ⟨fun r => lt.conflict r ok,?_⟩
    cases u with
    | prop => exact fun r => lt.forward.conflict r ok
    | inverse => exact fun r => lt.backward.conflict r ok
  · intro noReturn
    have bounds {u v} (h : Forced ax u v) :
        v = .prop p ∧ ¬ Reach ax (.prop p) u ∧ ¬ Reach ax (.prop p) (inv u) := by
      induction h with
      | chain c =>
        obtain rfl := one _ _ c
        exact ⟨rfl,noReturn _ c⟩
      | forward _ ih | backward _ ih => exact ⟨ih.1,ih.2.2,ih.2.1⟩
      | trans _ _ a b => exact ⟨b.1,a.2⟩
    apply (regular_iff ax).mpr
    intro u v h
    obtain ⟨rfl,stop,_⟩ := bounds h
    exact stop

variable (chain : ax (.subObjectPropertyOf ann [.prop p,.prop q] (.prop p)))
include chain

/-- The target and both orientations of its superproperties on
the hierarchy are non-simple. This includes the self-chain. -/
theorem chain_super_not_simple {r : ObjPropExpr} (reach : Reach ax (.prop p) r) :
    ¬ Simple ax r ∧ ¬ Simple ax (inv r) := by
  have gen : Generated ax (.prop p) := ⟨ann,.inr ⟨_,by simp,chain⟩⟩
  exact ⟨fun h => h _ reach (.inr (.inr (.inl gen))),
    fun h => h _ reach.invert (.inr (.inr (.inr gen)))⟩

/-- The necessary direction holds even with unrelated chains present. -/
theorem recursive_no_return (ordinary : p ≠ DS.topObject) (diff : p ≠ q)
    (ok : Regular ax) :
    ¬ Reach ax (.prop p) (.prop q) ∧ ¬ Reach ax (.prop p) (.inverse q) := by
  have cmp : Comparison ax (.prop q) (.prop p) := by
    refine ⟨_,_,chain,by simp,by simpa using ordinary,by simp [Ne.symm diff],
      by simp,?_,?_⟩
    · rintro rest e
      rw [← (List.cons.inj e).2]
      simp
    · intro init e
      have bad := congrArg List.reverse e
      simp [Ne.symm diff] at bad
  have lt := Forced.chain cmp
  exact ⟨fun r => lt.conflict r ok,fun r => lt.forward.conflict r ok⟩

/-- For a sole chain form [p,q] ⊑ p this test is also sufficient.
The exception for owl:topObjectProperty and the self-chain exception
apply even when the rest of the hierarchy contains cycles. -/
theorem recursive_regular_iff
    (only : ∀ a ps r, ax (.subObjectPropertyOf a ps r) → 2 ≤ ps.length →
      ps = [.prop p,.prop q] ∧ r = .prop p) :
    Regular ax ↔ p = DS.topObject ∨ p = q ∨
      (¬ Reach ax (.prop p) (.prop q) ∧ ¬ Reach ax (.prop p) (.inverse q)) := by
  constructor
  · intro ok
    by_cases top : p = DS.topObject
    · exact .inl top
    by_cases eq : p = q
    · exact .inr (.inl eq)
    exact .inr (.inr (recursive_no_return chain top eq ok))
  · intro law
    have one : ∀ u v, Comparison ax u v → v = .prop p := by
      rintro u v ⟨a,ps,h,n,_⟩
      exact (only a ps v h n).2
    apply (regular_one_target one).mpr
    rintro u ⟨a,ps,h,n,req⟩
    obtain ⟨rfl,_⟩ := only _ _ _ h n
    rcases law with top | eq | paths
    · exact False.elim (req.1 (congrArg ObjPropExpr.prop top))
    · subst q
      exact False.elim (req.2.1 rfl)
    · have hu := List.mem_singleton.mp (req.2.2.2.1 [.prop q] rfl)
      rw [hu]
      exact paths

#print axioms regular_one_target
#print axioms chain_super_not_simple
#print axioms recursive_no_return
#print axioms recursive_regular_iff
end L4Factoidal.OWL.Struct.DL

/-
OWL 2 Structural Specification §11.2, Restriction on the Property Hierarchy.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#The_Restrictions_on_the_Axiom_Closure

This theorem starts with a resolved sequence of named properties and
the corresponding structural inclusion in the axiom closure. The caller
must justify the RDF collection, its order and the mapping to the axiom.
It gives no claim about blank-node expressions or the other diagnostics.
-/
import L4Factoidal.OWL.SyntaxDL
import L4Factoidal.OWL.GlobalRestrictions

namespace L4Factoidal.OWL.HierarchyRefinement
open L4Factoidal.RDF Struct Structural DL

/-- The implementation's string keys are injective on named properties.
The top-property test agrees with the distinguished structural IRI. -/
theorem interior_iff (t : WfIri) (xs : List WfIri) :
    SyntaxDL.interiorSelfViolations ("I" ++ t.val) (xs.map Term.iri) ≠ [] ↔
      t ≠ DS.topObject ∧ t ∈ xs.tail.dropLast := by
  rw [SyntaxDL.interiorSelfViolations_iff, ← List.map_tail, ← List.map_dropLast]
  apply and_congr
  · apply not_congr
    rw [String.append_right_inj]
    exact ⟨fun h => Subtype.ext h, fun h => h ▸ rfl⟩
  · constructor
    · rintro ⟨m, hm, eq⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
      have same : i = t := Subtype.ext ((String.append_right_inj "I").mp (Option.some.inj eq))
      exact same ▸ hi
    · intro ht
      exact ⟨.iri t, List.mem_map.mpr ⟨t, ht, rfl⟩, rfl⟩

/-- An interior occurrence survives deletion of either endpoint, and
excludes the exception for a two-step transitivity axiom. -/
private theorem required_self {t : ObjPropExpr} {ps : List ObjPropExpr}
    (ordinary : t ≠ .prop DS.topObject) (inside : t ∈ ps.tail.dropLast) :
    2 ≤ ps.length ∧ Required ps t t := by
  have n : 2 < ps.length := by
    have pos := List.length_pos_of_mem inside
    rw [List.length_dropLast, List.length_tail] at pos
    omega
  have left : t ∈ ps.tail := List.dropLast_subset _ inside
  have right : t ∈ ps.dropLast := List.mem_of_mem_tail (by rwa [List.tail_dropLast])
  refine ⟨Nat.le_of_lt n, ordinary, ?_, List.mem_of_mem_tail left, ?_, ?_⟩
  · rintro rfl
    simp at n
  · rintro rest rfl
    exact left
  · rintro init rfl
    rwa [List.dropLast_concat] at right

variable {ax : AxiomId → Prop} {anns : Annotations} {xs : List WfIri} {t : WfIri}

theorem interior_forced
    (chain : ax (.subObjectPropertyOf anns (xs.map ObjPropExpr.prop) (.prop t)))
    (hit : SyntaxDL.interiorSelfViolations ("I" ++ t.val) (xs.map Term.iri) ≠ []) :
    Forced ax (.prop t) (.prop t) := by
  obtain ⟨ordinary, inside⟩ := (interior_iff t xs).mp hit
  apply Forced.chain
  refine ⟨anns, _, chain, required_self (fun eq => ordinary (ObjPropExpr.prop.inj eq)) ?_⟩
  rw [← List.map_tail, ← List.map_dropLast]
  exact List.mem_map.mpr ⟨t, inside, rfl⟩

theorem interior_not_regular
    (chain : ax (.subObjectPropertyOf anns (xs.map ObjPropExpr.prop) (.prop t)))
    (hit : SyntaxDL.interiorSelfViolations ("I" ++ t.val) (xs.map Term.iri) ≠ []) :
    ¬ Regular ax :=
  (interior_forced chain hit).no_cycle

theorem interior_not_global
    (chain : ax (.subObjectPropertyOf anns (xs.map ObjPropExpr.prop) (.prop t)))
    (hit : SyntaxDL.interiorSelfViolations ("I" ++ t.val) (xs.map Term.iri) ≠ []) :
    ¬ Global ax :=
  fun h => interior_not_regular chain hit h.hierarchy

/-- Both the executable test and the first alternative in §11.2
exempt the named top property, regardless of its position. -/
theorem top_agrees (xs : List WfIri) (lt : RoleRelation) :
    SyntaxDL.interiorSelfViolations ("I" ++ DS.topObject.val) (xs.map Term.iri) = [] ∧
      ChainCondition lt (xs.map ObjPropExpr.prop) (.prop DS.topObject) :=
  ⟨(SyntaxDL.topObject_chain _ []).1, .inl rfl⟩

/-- When every chain has the exempt target the order can be empty.
This does not decide any of the other global restrictions. -/
theorem only_top_regular
    (only : ∀ a ps p, ax (.subObjectPropertyOf a ps p) →
      2 ≤ ps.length → p = .prop DS.topObject) : Regular ax := by
  apply regular_of_no_comparisons
  rintro q p ⟨a, ps, chain, len, ordinary, _⟩
  exact ordinary (only a ps p chain len)

/-- A non-top target at both ends of [t, u, t] still requires t < t.
If u differs from t, the interior diagnostic alone is silent. -/
theorem silent_cycle {u : WfIri} (ordinary : t ≠ DS.topObject) (ne : t ≠ u)
    (chain : ax (.subObjectPropertyOf anns [.prop t, .prop u, .prop t] (.prop t))) :
    SyntaxDL.interiorSelfViolations ("I" ++ t.val) [.iri t, .iri u, .iri t] = [] ∧
      ¬ Regular ax := by
  constructor
  · apply Classical.byContradiction
    intro hit
    have inside := ((interior_iff t [t, u, t]).mp hit).2
    exact ne (List.mem_singleton.mp inside)
  · apply Forced.no_cycle (p := .prop t)
    apply Forced.chain
    refine ⟨anns, _, chain, by simp, (fun h => ordinary (ObjPropExpr.prop.inj h)),
      ?_, by simp, ?_, ?_⟩
    · intro eq
      have len := congrArg List.length eq
      simp at len
    · intro rest h
      rw [← (List.cons.inj h).2]
      simp
    · intro init h
      have eq : init = [.prop t, .prop u] := List.append_cancel_right h.symm
      rw [eq]
      simp

section
private def p : WfIri := ⟨"urn:p", rfl⟩
private def q : WfIri := ⟨"urn:q", rfl⟩

#guard !(SyntaxDL.interiorSelfViolations ("I" ++ p.val) [.iri q, .iri p, .iri q]).isEmpty
#guard (SyntaxDL.interiorSelfViolations ("I" ++ p.val) [.iri p, .iri p]).isEmpty
#guard (SyntaxDL.interiorSelfViolations ("I" ++ p.val) [.iri p, .iri q, .iri p]).isEmpty
#guard (SyntaxDL.interiorSelfViolations ("I" ++ DS.topObject.val)
  [.iri q, .iri DS.topObject, .iri q]).isEmpty
end

#print axioms silent_cycle
#print axioms only_top_regular
#print axioms interior_iff
#print axioms interior_not_regular
#print axioms interior_not_global
#print axioms top_agrees

end L4Factoidal.OWL.HierarchyRefinement

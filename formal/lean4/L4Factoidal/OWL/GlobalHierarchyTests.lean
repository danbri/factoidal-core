/-
OWL 2 Structural Specification §11.2 examples and alternatives.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/
-/
import L4Factoidal.OWL.DLImports

namespace L4Factoidal.OWL.Struct.DL.HierarchyTests
open Structural L4Factoidal.RDF

private def noneAnn : Annotations := fun _ => False
private def father : ObjPropExpr := .prop ⟨"urn:father", rfl⟩
private def child : ObjPropExpr := .prop ⟨"urn:child", rfl⟩
private def brother : ObjPropExpr := .prop ⟨"urn:brother", rfl⟩
private def uncle : ObjPropExpr := .prop ⟨"urn:uncle", rfl⟩
private def wife : ObjPropExpr := .prop ⟨"urn:wife", rfl⟩
private def aunt : ObjPropExpr := .prop ⟨"urn:auntInLaw", rfl⟩
private def includePair (a b c : ObjPropExpr) :=
  AxiomId.subObjectPropertyOf noneAnn [a, b] c

private def first := includePair father brother uncle
private def second := includePair uncle wife aunt
private def cyclic := includePair child uncle brother

private theorem distinct : brother ≠ uncle := by simp only [brother, uncle, ne_eq, ObjPropExpr.prop.injEq]; decide
private theorem ordinary : uncle ≠ .prop DS.topObject := by simp only [uncle, ne_eq, ObjPropExpr.prop.injEq]; decide
private theorem ordinaryBrother : brother ≠ .prop DS.topObject := by simp only [brother, ne_eq, ObjPropExpr.prop.injEq]; decide

private def family : AxiomId → Prop := fun a => a = first ∨ a = second

private def rankName (i : WfIri) : Nat :=
  if i.val = "urn:auntInLaw" then 2 else if i.val = "urn:uncle" then 1 else 0
private def rank : ObjPropExpr → Nat
  | .prop i | .inverse i => rankName i

/-- The components of a chain have to be smaller in the order.
A chain alone does not make either component a subproperty. -/
theorem family_regular : Regular family := by
  apply regular_of_rank rank (fun _ => rfl)
  · intro p q step
    exfalso
    induction step with
    | invert _ ih => exact ih
    | _ => simp [family, first, second, includePair] at *
  · rintro anns ps q (h | h) _
    · obtain ⟨rfl, rfl, rfl⟩ := AxiomId.subObjectPropertyOf.inj h
      right; right; left
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> decide
    · obtain ⟨rfl, rfl, rfl⟩ := AxiomId.subObjectPropertyOf.inj h
      right; right; left
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> decide

private theorem force_last {ax : AxiomId → Prop} {a b c : ObjPropExpr}
    (h : ax (includePair a b c)) (ne : b ≠ c) (ordinary : c ≠ .prop DS.topObject) : Forced ax b c := by
  refine .chain ⟨noneAnn, [a,b], h, by simp, ?_⟩
  -- The top exception requires a separate premise.
  unfold Required
  exact ⟨ordinary, by simp [ne], by simp,
    fun rest eq => by rw [← (List.cons.inj eq).2]; simp,
    fun init eq => (ne (by simpa using congrArg List.getLast? eq)).elim⟩

/-- The cyclic example in §11.2 violates transitivity and
irreflexivity together, even with no single-property inclusions. -/
theorem cyclic_pair {ax : AxiomId → Prop} (one : ax first) (two : ax cyclic) :
    ¬ Regular ax :=
  ((force_last one distinct ordinary).trans
    (force_last two (Ne.symm distinct) ordinaryBrother)).no_cycle

/-- A single inclusion in the opposite direction also suffices. -/
theorem reverse_inclusion {ax : AxiomId → Prop} (one : ax first)
    (two : ax (.subObjectPropertyOf noneAnn [uncle] brother)) : ¬ Regular ax :=
  (force_last one distinct ordinary).conflict (Step.sub two).reach

/-- Closing the order under inversion of a left property matters. -/
theorem inverse_conflict {ax : AxiomId → Prop} (one : ax first)
    (two : ax (.subObjectPropertyOf noneAnn [uncle] (inv brother))) : ¬ Regular ax := by
  have h := force_last one distinct ordinary
  exact h.forward.conflict (Step.sub two).reach

theorem top_interior (lt : RoleRelation) (a b : ObjPropExpr) :
    ChainCondition lt [a, .prop DS.topObject, b] (.prop DS.topObject) :=
  .inl rfl

theorem self_interior {ax : AxiomId → Prop} {a b t : ObjPropExpr}
    (h : ax (.subObjectPropertyOf noneAnn [a,t,b] t)) (ordinary : t ≠ .prop DS.topObject) :
    ¬ Regular ax := by
  apply Forced.no_cycle (p := t)
  refine .chain ⟨noneAnn, [a,t,b], h, by simp, ordinary, by simp, by simp, ?_, ?_⟩
  · intro tail eq
    rw [← (List.cons.inj eq).2]
    simp
  · intro init eq
    have aux := congrArg List.dropLast eq
    simp at aux
    rw [← aux]
    simp

theorem transitivity (lt : RoleRelation) (p : ObjPropExpr) :
    ChainCondition lt [p,p] p := .inr (.inl rfl)

theorem left_recursion (lt : RoleRelation) (a p : ObjPropExpr) (h : lt a p) :
    ChainCondition lt [p,a] p :=
  .inr (.inr (.inr (.inl ⟨[a], rfl, by simpa using h⟩)))

theorem right_recursion (lt : RoleRelation) (a p : ObjPropExpr) (h : lt a p) :
    ChainCondition lt [a,p] p :=
  .inr (.inr (.inr (.inr ⟨[a], rfl, by simpa using h⟩)))

/-- In a pair of sources the ranking for each local chain may
exist, yet their union forces a cycle. -/
theorem separate_chains :
    Regular (fun a => a = first) ∧ Regular (fun a => a = cyclic) ∧
      ¬ Regular (fun a => a = first ∨ a = cyclic) := by
  refine ⟨family_regular.subset (fun _ h => .inl h), ?_, cyclic_pair (.inl rfl) (.inr rfl)⟩
  let rankB : ObjPropExpr → Nat
    | .prop i | .inverse i => if i.val = "urn:brother" then 1 else 0
  apply regular_of_rank rankB (fun _ => rfl)
  · intro p q step
    exfalso
    induction step with
    | invert _ ih => exact ih
    | _ => simp [cyclic, includePair] at *
  · intro anns ps q h _
    obtain ⟨rfl, rfl, rfl⟩ := AxiomId.subObjectPropertyOf.inj h
    right; right; left
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> unfold rankB <;> decide

/-- The import can be indirect. The annotations chosen here are
empty, so these written chains denote first and cyclic exactly. -/
theorem cross_source_cycle {Id V : Type} {D : DS.DatatypeMap V}
    {F : Family Id} {root o : Id} (path : Imports.Closure F.edge root o)
    (one : (F.doc root).axioms (.subObjectPropertyOf [] (.chain [father, brother]) uncle))
    (two : (F.doc o).axioms (.subObjectPropertyOf [] (.chain [child, uncle]) brother)) :
    ¬ F.Conditions D root := by
  have empty : images annotationId [] = noneAnn := by
    funext x
    simp [images, image, members, noneAnn]
  have a : F.identities root first :=
    ⟨_, ⟨root, .self, one⟩, by simp [axiomId, empty, first, includePair, subOperands]⟩
  have b : F.identities root cyclic :=
    ⟨_, ⟨o, path, two⟩, by simp [axiomId, empty, cyclic, includePair, subOperands]⟩
  exact fun ok => cyclic_pair a b ok.atRoot.closure.global.hierarchy

#print axioms separate_chains
#print axioms cross_source_cycle
#print axioms family_regular
#print axioms cyclic_pair
#print axioms reverse_inclusion
#print axioms inverse_conflict
#print axioms self_interior

end L4Factoidal.OWL.Struct.DL.HierarchyTests

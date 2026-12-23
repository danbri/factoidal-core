/-
OWL 2 Structural Specification (2012), §§11.1–11.2.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Property_Hierarchy_and_Simple_Object_Property_Expressions

On the supplied axiom closure, propagate non-simplicity from each
composite property to its superproperties, then check the restricted
positions. Regularity of property chains is a separate condition.
-/
import L4Factoidal.OWL.RoleEdges
import L4Factoidal.OWL.RolePositions
import L4Factoidal.OWL.MappingReach

namespace L4Factoidal.OWL.RoleSimplicity
open Struct Struct.Structural Struct.DL

local instance : DecidableEq ObjPropExpr := by
  intro x y
  cases x <;> cases y <;> simp <;> infer_instance

def reachable (o : Ontology) (p : ObjPropExpr) : List ObjPropExpr :=
  Mapping.Reach.vertices (RoleEdges.edges o) p

/-- The generic walk always includes its start. OWL reflexivity
requires membership of AllOPE. Either endpoint suffices because
each nonempty path itself witnesses usage of both endpoints. -/
private theorem reachable_iff (o : Ontology) (p q : ObjPropExpr)
    (known : AllOPE (ontologyId o.written).axioms p ∨ AllOPE (ontologyId o.written).axioms q) :
    q ∈ reachable o p ↔ Reach (ontologyId o.written).axioms p q := by
  rw [reachable,Mapping.Reach.mem_vertices]
  constructor
  · intro path
    induction path with
    | self => exact .refl (known.elim id id)
    | step _ e ih =>
      have edge := (RoleEdges.mem_edges o _ _).mp e
      exact .step (ih (.inr edge.ends.1)) edge
  · clear known
    intro path
    induction path with
    | refl _ => exact .self
    | step _ e ih => exact .step ih ((RoleEdges.mem_edges o _ _).mpr e)

theorem mem_reachable (o : Ontology) {p : ObjPropExpr}
    (h : AllOPE (ontologyId o.written).axioms p) (q : ObjPropExpr) :
    q ∈ reachable o p ↔ Reach (ontologyId o.written).axioms p q :=
  reachable_iff o p q (.inl h)

/-- Only the two named built-ins are unconditional. Transitivity
and chain targets contribute both orientations. -/
private def composite (o : Ontology) : List ObjPropExpr :=
  let gs := RoleEdges.generated o
  .prop DS.topObject :: .prop DS.bottomObject :: (gs ++ gs.map inv)

private theorem mem_composite (o : Ontology) (p : ObjPropExpr) :
    p ∈ composite o ↔ Composite (ontologyId o.written).axioms p := by
  have inverse (xs : List ObjPropExpr) : p ∈ xs.map inv ↔ inv p ∈ xs := by
    rw [List.mem_map]
    constructor
    · rintro ⟨x,h,rfl⟩
      simpa only [inv_inv] using h
    · exact fun h => ⟨inv p,h,inv_inv p⟩
  simp only [composite,List.mem_cons,List.mem_append,inverse,RoleEdges.mem_generated,Composite]

def check (o : Ontology) : Bool :=
  let supers := (composite o).eraseDups.flatMap (reachable o)
  (RolePositions.required o).all fun p => !supers.contains p

theorem check_iff (o : Ontology) :
    check o = true ↔ SimplePositions (Simple (ontologyId o.written).axioms)
      (ontologyId o.written).axioms := by
  rw [← RolePositions.required_iff]
  simp only [check,List.all_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    List.contains_iff_mem,List.mem_flatMap,List.mem_eraseDups,mem_composite]
  refine forall_congr' fun p => forall_congr' fun hp => ?_
  have known := RolePositions.present o hp
  constructor
  · intro no q path gen
    exact no ⟨q,gen,(reachable_iff o q p (.inr known)).mpr path⟩
  · rintro simple ⟨q,gen,path⟩
    exact simple q ((reachable_iff o q p (.inr known)).mp path) gen

#print axioms mem_reachable
#print axioms check_iff
end L4Factoidal.OWL.RoleSimplicity

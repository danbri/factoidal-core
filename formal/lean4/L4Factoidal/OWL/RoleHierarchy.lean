/-
OWL 2 Structural Specification §11.2, Restriction on the Property Hierarchy.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#The_Restrictions_on_the_Axiom_Closure

The order is existential in the specification. The client decides it
by computing exactly the forced comparisons, then checking for paths
back along the §11.1 property hierarchy. Neither a path length limit
nor a guessed ranking is a parameter of the decision.
-/
import L4Factoidal.OWL.GlobalOrderPaths
import L4Factoidal.OWL.RoleComparisons
import L4Factoidal.OWL.RoleSimplicity

namespace L4Factoidal.OWL.RoleHierarchy
open Struct Struct.Structural Struct.DL RoleComparisons

local instance : DecidableEq ObjPropExpr := by
  intro x y
  cases x <;> cases y <;> simp <;> infer_instance

private def oriented (o : Ontology) :=
  comparisons o ++ (comparisons o).map (fun e => (inv e.1, e.2))

private theorem mem_oriented (o : Ontology) (p q : ObjPropExpr) :
    (p,q) ∈ oriented o ↔ Oriented (ontologyId o.written).axioms p q := by
  rw [oriented, List.mem_append, mem_comparisons, Oriented]
  apply or_congr Iff.rfl
  rw [List.mem_map, ← mem_comparisons]
  constructor
  · rintro ⟨⟨a,b⟩,h,e⟩
    cases e
    simpa using h
  · exact fun h => ⟨(inv p,q),h,by simp⟩

/-- A changed orientation can be justified at a named intermediate.
Its remaining path may be empty. -/
private def suffix (o : Ontology) : ObjPropExpr → List ObjPropExpr
  | .prop i => Mapping.Reach.vertices (comparisons o) (.prop i)
  | .inverse _ => []

private theorem mem_suffix (o : Ontology) (x q : ObjPropExpr) :
    q ∈ suffix o x ↔ ∃ i, x = .prop i ∧
      Imports.Closure (Comparison (ontologyId o.written).axioms) (.prop i) q := by
  cases x <;> simp [suffix,Mapping.Reach.mem_vertices,mem_comparisons]

def forced (o : Ontology) (p : ObjPropExpr) :=
  (Mapping.Reach.targets (comparisons o) p ++
    (Mapping.Reach.targets (oriented o) p).flatMap (suffix o)).eraseDups

theorem mem_forced (o : Ontology) (p q : ObjPropExpr) :
    q ∈ forced o p ↔ Forced (ontologyId o.written).axioms p q := by
  simp only [forced, List.mem_eraseDups, List.mem_append, List.mem_flatMap,
    Mapping.Reach.mem_targets, mem_comparisons, mem_oriented, mem_suffix,
    forced_iff_paths, RolePath.last_iff]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨_,path,i,rfl,tail⟩
    exact ⟨i,path,tail⟩
  · rintro ⟨i,path,tail⟩
    exact ⟨_,path,i,rfl,tail⟩

/-- With no strict comparisons, the empty order works. With any
comparisons, only their potential left endpoints need to be visited. -/
def check (o : Ontology) : Bool :=
  ((oriented o).map Prod.fst).eraseDups.all fun p =>
    (forced o p).all fun q => !(RoleSimplicity.reachable o q).contains p

theorem check_iff (o : Ontology) :
    check o = true ↔ Regular (ontologyId o.written).axioms := by
  rw [regular_iff]
  simp only [check,List.all_eq_true,List.mem_eraseDups,mem_forced,
    Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem]
  constructor
  · intro good p q path back
    obtain ⟨r,edge⟩ := path.first
    exact good p (List.mem_map.mpr ⟨(p,r),(mem_oriented ..).mpr edge,rfl⟩) q path
      ((RoleSimplicity.mem_reachable o path.ends.2 p).mpr back)
  · intro good p _ q path back
    exact good p q path ((RoleSimplicity.mem_reachable o path.ends.2 p).mp back)

theorem check_congr {o t : Ontology}
    (same : (ontologyId o.written).axioms = (ontologyId t.written).axioms) :
    check o = check t := by
  apply Bool.eq_iff_iff.mpr
  rw [check_iff,check_iff,same]

#print axioms mem_forced
#print axioms check_iff
#print axioms check_congr
end L4Factoidal.OWL.RoleHierarchy

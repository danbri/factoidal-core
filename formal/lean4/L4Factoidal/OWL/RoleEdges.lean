/-
OWL 2 Structural Specification (2012), §11.1.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Property_Hierarchy_and_Simple_Object_Property_Expressions

Enumerate direct arrows and generators on a written presentation of
the axiom closure. Only membership is significant. Chains with two or
more positions generate a composite property without adding an arrow.
-/
import L4Factoidal.OWL.GlobalRoles
import L4Factoidal.OWL.Structure

namespace L4Factoidal.OWL.RoleEdges
open Struct Struct.Structural Struct.DL

local instance : DecidableEq ObjPropExpr := by
  intro x y
  cases x <;> cases y <;> simp <;> infer_instance

private def inclusion (ps : List ObjPropExpr) (q : ObjPropExpr) : List (ObjPropExpr × ObjPropExpr) :=
  match ps with
  | [p] => [(p,q)]
  | _ => []

private theorem inclusion_iff (ps : List ObjPropExpr) (r p q : ObjPropExpr) :
    (p,q) ∈ inclusion ps r ↔ ps = [p] ∧ r = q := by
  match ps with
  | [] | [_] | _ :: _ :: _ => simp [inclusion,eq_comm]

private def equivalent (ps : List ObjPropExpr) : List (ObjPropExpr × ObjPropExpr) :=
  ps.flatMap fun p => (ps.filter fun q => p != q).map fun q => (p,q)

private theorem equivalent_iff (ps : List ObjPropExpr) (p q : ObjPropExpr) :
    (p,q) ∈ equivalent ps ↔ p ∈ ps ∧ q ∈ ps ∧ p ≠ q := by
  simp [equivalent,and_assoc]
  constructor
  · rintro ⟨_,hp,_,hq,ne,rfl,rfl⟩
    exact ⟨hp,hq,ne⟩
  · rintro ⟨hp,hq,ne⟩
    exact ⟨p,hp,q,hq,ne,rfl,rfl⟩

private def arrows : Axiom → List (ObjPropExpr × ObjPropExpr)
  | .subObjectPropertyOf _ sub q => inclusion (subOperands sub) q
  | .equivalentObjectProperties _ ps => equivalent ps
  | .inverseObjectProperties _ p q => [(p,inv q),(inv q,p)]
  | .objectPropertyCharacteristic _ .symmetric p => [(p,inv p)]
  | _ => []

private theorem arrow_sound {o : Ontology} {a : Axiom} {p q : ObjPropExpr}
    (mem : a ∈ o.axioms) (h : (p,q) ∈ arrows a) :
    Step (ontologyId o.written).axioms p q := by
  unfold arrows at h
  split at h
  · rename_i anns sub r
    obtain ⟨eq,rfl⟩ := (inclusion_iff ..).mp h
    exact .sub (anns := images annotationId anns) ⟨_,mem,by simp only [axiomId,eq]⟩
  · obtain ⟨hp,hq,ne⟩ := (equivalent_iff ..).mp h
    exact .equiv ⟨_,mem,rfl⟩ hp hq ne
  · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inverse₁ ⟨_,mem,rfl⟩
    · exact .inverse₂ ⟨_,mem,rfl⟩
  · simp only [List.mem_singleton,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact .symmetric ⟨_,mem,rfl⟩
  · contradiction

/-- Inversion preserves the direction of the arrow, and a second
inversion recovers the original pair. -/
def edges (o : Ontology) : List (ObjPropExpr × ObjPropExpr) :=
  let xs := o.axioms.flatMap arrows
  xs ++ xs.map fun e => (inv e.1,inv e.2)

private theorem edges_iff (o : Ontology) (p q : ObjPropExpr) :
    (p,q) ∈ edges o ↔ (p,q) ∈ o.axioms.flatMap arrows ∨ (inv p,inv q) ∈ o.axioms.flatMap arrows := by
  simp only [edges,List.mem_append,List.mem_map]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨⟨x,y⟩,mem,eq⟩
    cases eq
    simpa only [inv_inv] using mem
  · exact fun mem => ⟨_,mem,by simp⟩

theorem mem_edges (o : Ontology) (p q : ObjPropExpr) :
    (p,q) ∈ edges o ↔ Step (ontologyId o.written).axioms p q := by
  rw [edges_iff]
  constructor
  · rintro (h | h)
    · obtain ⟨_,mem,hit⟩ := List.mem_flatMap.mp h
      exact arrow_sound mem hit
    · obtain ⟨_,mem,hit⟩ := List.mem_flatMap.mp h
      simpa only [inv_inv] using (arrow_sound (o := o) mem hit).invert
  · intro h
    induction h with
    | sub ax =>
      obtain ⟨a,mem,eq⟩ := ax
      left
      refine List.mem_flatMap.mpr ⟨a,mem,?_⟩
      cases a <;> simp only [axiomId,reduceCtorEq,AxiomId.subObjectPropertyOf.injEq] at eq <;>
        try contradiction
      exact (inclusion_iff ..).mpr eq.2
    | equiv ax hp hq ne =>
      obtain ⟨a,mem,eq⟩ := ax
      left
      refine List.mem_flatMap.mpr ⟨a,mem,?_⟩
      cases a <;> cases eq
      exact (equivalent_iff ..).mpr ⟨hp,hq,ne⟩
    | inverse₁ ax | inverse₂ ax | symmetric ax =>
      obtain ⟨a,mem,eq⟩ := ax
      left
      refine List.mem_flatMap.mpr ⟨a,mem,?_⟩
      cases a <;> cases eq <;> simp [arrows]
    | invert _ ih => simpa only [inv_inv] using ih.symm

private def generator : Axiom → Option ObjPropExpr
  | .objectPropertyCharacteristic _ .transitive p => some p
  | .subObjectPropertyOf _ sub p => if 1 < (subOperands sub).length then some p else none
  | _ => none

/-- The directly generated expressions. The separate definition of
Composite adds their inverses and the two named built-ins. -/
def generated (o : Ontology) : List ObjPropExpr := o.axioms.filterMap generator

theorem mem_generated (o : Ontology) (p : ObjPropExpr) :
    p ∈ generated o ↔ Generated (ontologyId o.written).axioms p := by
  rw [generated,List.mem_filterMap,Generated]
  constructor
  · rintro ⟨a,mem,hit⟩
    unfold generator at hit
    split at hit
    · cases hit
      exact ⟨_,.inl ⟨_,mem,rfl⟩⟩
    · split at hit
      · rename_i longer
        cases hit
        exact ⟨_,.inr ⟨_,longer,_,mem,rfl⟩⟩
      · contradiction
    · contradiction
  · rintro ⟨_,⟨a,mem,eq⟩ | ⟨_,longer,a,mem,eq⟩⟩
    · refine ⟨a,mem,?_⟩
      cases a <;> cases eq
      rfl
    · refine ⟨a,mem,?_⟩
      cases a <;> cases eq
      exact if_pos longer

#print axioms mem_edges
#print axioms mem_generated
end L4Factoidal.OWL.RoleEdges

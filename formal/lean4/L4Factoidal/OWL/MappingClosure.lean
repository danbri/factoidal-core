/-
OWL 2 Structural Specification §3.4. For each member of a resolved
family provide a written presentation of its own axiom closure.
The key bound follows from the completed family traversal even for
cycles or several access IRIs resolving to the same key.
-/
import L4Factoidal.OWL.MappingResolveDirect

namespace L4Factoidal.OWL.Mapping.Resolve.Result
open L4Factoidal.RDF Struct Struct.Imports Struct.Structural

variable {r : Retrieval} {start : WfIri} (out : Result r start)

theorem keys_iff (i : WfIri) :
    i ∈ out.keys ↔ Closure out.family.edge out.root i :=
  (out.reachable i).trans out.linked.closure.symm

private def edges (o : WfIri) : List WfIri := (out.docs o).imports.filterMap r.resolve

private theorem walks (o i : WfIri) :
    Closure (fun x y => y ∈ out.edges x) o i ↔ Closure out.family.edge o i := by
  have equal : (fun x y => y ∈ out.edges x) = out.family.edge := by
    funext x y
    apply propext
    simp only [edges,List.mem_filterMap,DL.Family.edge,Directly,family,out.resolution,Ontology.written]
  rw [equal]

private theorem enough (o : WfIri) (mem : o ∈ out.keys) :
    (Reach.closure out.edges out.keys.length o).isSome := by
  apply (Reach.closure_iff ..).mpr
  refine ⟨out.keys,Nat.le_refl _,?_⟩
  intro i path
  apply (out.keys_iff i).mpr
  exact least ((out.keys_iff _).mp mem) (fun _ _ p e => .step p e) _ ((out.walks o i).mp path)

/-- For each key from the original traversal the second traversal is
total. No failure or exhausted bound is interpreted as an empty set.
The root reuses the established enumeration. -/
def fromKey (o : WfIri) (mem : o ∈ out.keys) : List WfIri :=
  if o = out.root then out.keys
  else ((Reach.closure out.edges out.keys.length o).get (out.enough o mem)).val

theorem fromKey_iff {o : WfIri} (mem : o ∈ out.keys) (i : WfIri) :
    i ∈ out.fromKey o mem ↔ Closure out.family.edge o i := by
  unfold fromKey
  by_cases e : o = out.root
  · subst o
    rw [if_pos rfl]
    exact out.keys_iff i
  · rw [if_neg e]
    exact (((Reach.closure out.edges out.keys.length o).get (out.enough o mem)).property i).trans
      (out.walks o i)

/-- Logical projection of the closure. Headers and annotations of
each source must still be read from the original documents. -/
def closureAt (o : WfIri) (mem : o ∈ out.keys) : Ontology :=
  { axioms := (out.fromKey o mem).flatMap (fun i => (out.docs i).axioms) }

theorem root_mem : out.root ∈ out.keys := (out.keys_iff _).mpr .self

theorem closureAt_root : out.closureAt out.root out.root_mem = out.logical := by
  simp [closureAt,fromKey,logical]

theorem closureAt_eq {o : WfIri} (mem : o ∈ out.keys) :
    (out.closureAt o mem).written.axioms = out.family.axiomSet o := by
  funext a
  apply propext
  change a ∈ (out.fromKey o mem).flatMap _ ↔ ∃ i, Closure out.family.edge o i ∧ _
  rw [List.mem_flatMap]
  exact exists_congr fun i => and_congr (out.fromKey_iff mem i) Iff.rfl

theorem closureAt_ids {o : WfIri} (mem : o ∈ out.keys) :
    (ontologyId (out.closureAt o mem).written).axioms = out.family.identities o := by
  change image axiomId (out.closureAt o mem).written.axioms = image axiomId (out.family.axiomSet o)
  rw [out.closureAt_eq mem]

theorem imports_resolved {o : WfIri} (path : Closure out.family.edge out.root o)
    (i : WfIri) (used : (out.family.doc o).imports i) :
    ∃ p, out.family.resolve i = some p := by
  obtain ⟨p,res,_⟩ := out.mapping.requires (out.linked.closure.mp path) (i := i) used
  exact ⟨p,res⟩

#print axioms keys_iff
#print axioms fromKey_iff
#print axioms root_mem
#print axioms closureAt_root
#print axioms closureAt_eq
#print axioms closureAt_ids
#print axioms imports_resolved
end L4Factoidal.OWL.Mapping.Resolve.Result

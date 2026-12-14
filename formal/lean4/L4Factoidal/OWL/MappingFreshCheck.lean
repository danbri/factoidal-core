/-
Finite witness for the OWL 2 Mapping §3.1.1 include step.
Prefix every incoming blank label by a string longer than every
blank label already in the graph. The choice of prefix is local to
this implementation. FreshCopy specifies the required properties.
-/
import L4Factoidal.OWL.MappingIncludes
import L4Factoidal.RDF.BnodeTransport

namespace L4Factoidal.OWL.Mapping.Include
open L4Factoidal.RDF

private theorem subject_mem {s : Subject} {b : BNodeId} : b ∈ s.bnodes ↔ s = .bnode b := by
  cases s <;> simp [Subject.bnodes, eq_comm]

private theorem term_mem {t : Term} {b : BNodeId} : b ∈ t.bnodes ↔ InTerm b t := by
  induction t <;> simp_all [Term.bnodes, InTerm, subject_mem]

private theorem occurs_iff {xs : List Triple} {b : BNodeId} :
    Occurs (.ofList xs) b ↔ b ∈ xs.flatMap Triple.bnodes := by
  simp [Occurs, List.mem_flatMap, Triple.bnodes, subject_mem, term_mem]

private def longest (base : List Triple) : Nat :=
  (0 :: (base.flatMap Triple.bnodes).map String.length).max (by simp)

private theorem longest_le_iff {base : List Triple} {n : Nat} :
    longest base ≤ n ↔ ∀ b, Occurs (.ofList base) b → b.length ≤ n := by
  rw [longest, List.max_le_iff]
  simp only [List.forall_mem_cons, Nat.zero_le, true_and, List.forall_mem_map, occurs_iff]

private def freshPrefix (base : List Triple) (scope : String) : String :=
  scope ++ String.ofList (List.replicate (longest base + 1) 'x')

private theorem freshLabel_absent (base : List Triple) (scope : String) (b : BNodeId) :
    ¬ Occurs (.ofList base) (freshPrefix base scope ++ b) := by
  intro seen
  have le := longest_le_iff.mp (Nat.le_refl _) _ seen
  simp [freshPrefix, String.length_ofList] at le
  omega

/-- Use the same renaming in all positions, including nested triple terms. -/
def freshCopy (base source : List Triple) (scope : String := "") : List Triple :=
  let pre := freshPrefix base scope
  source.map (Triple.renameBnodes (fun b => pre ++ b))

private theorem renamed_term (f : BNodeId → BNodeId) (o : Term) :
    TermInst (fun b => .bnode (f b)) o (o.renameBnodes f) := by
  induction o with
  | iri | bnode | literal => rfl
  | tripleTerm s p o ih => exact ⟨_, _, rfl, by cases s <;> rfl, ih⟩

private theorem renamed_triple (f : BNodeId → BNodeId) (t : Triple) :
    TripleInst (fun b => .bnode (f b)) t (t.renameBnodes f) :=
  ⟨rfl, by cases t with | mk s p o => cases s <;> rfl, renamed_term f t.o⟩

theorem freshCopy_sound (base source : List Triple) (scope : String := "") :
    FreshCopy (.ofList base) (.ofList source) (.ofList (freshCopy base source scope)) := by
  constructor
  · intro b old new
    obtain ⟨u, hu, hb⟩ := List.mem_flatMap.mp (occurs_iff.mp new)
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hu
    rw [Triple.bnodes_renameBnodes] at hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb
    exact freshLabel_absent base scope x old
  · refine ⟨fun b => freshPrefix base scope ++ b, fun b c _ _ h => (String.append_right_inj _).mp h, ?_, ?_⟩
    · intro t ht
      exact ⟨_, List.mem_map_of_mem ht, renamed_triple _ t⟩
    · intro u hu
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
      exact ⟨t, ht, renamed_triple _ t⟩

theorem freshCopy_congr_base {base base' : List Triple}
    (same : GraphDen.ofList base = .ofList base') (source : List Triple)
    (scope : String := "") :
    freshCopy base source scope = freshCopy base' source scope := by
  have eq : longest base = longest base' := by
    apply Nat.le_antisymm
    · rw [longest_le_iff, same, ← longest_le_iff]
      exact Nat.le_refl _
    · rw [longest_le_iff, ← same, ← longest_le_iff]
      exact Nat.le_refl _
  simp only [freshCopy, freshPrefix, eq]

theorem freshCopy_congr {base base' source source' : List Triple}
    (same : GraphDen.ofList base = .ofList base')
    (sameSource : GraphDen.ofList source = .ofList source') (scope : String := "") :
    GraphDen.ofList (freshCopy base source scope) = .ofList (freshCopy base' source' scope) := by
  rw [freshCopy_congr_base same source scope]
  exact GraphDen.ofList_eq_iff.mpr fun t => by
    simp only [freshCopy, List.mem_map, GraphDen.ofList_eq_iff.mp sameSource]

#print axioms freshCopy_sound
#print axioms freshCopy_congr_base
#print axioms freshCopy_congr

end L4Factoidal.OWL.Mapping.Include

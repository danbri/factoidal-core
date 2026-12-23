/-
SPARQL 1.2 Query §18.3.2.2, Working Draft 22 December 2026.
https://www.w3.org/TR/2026/WD-sparql12-query-20261222/#replaceBlankNodes

Each witness for a finite basic graph pattern extends the visible
mapping by assigning its blank-node values to fresh variable names.
The resulting mapping has finite domain even on an infinite graph.
-/
import L4Factoidal.SPARQL.BgpReplacement

namespace L4Factoidal.SPARQL.BgpSpec.Replacement
open L4Factoidal.RDF BagSpec

private def label : Slot → List BNodeId
  | .blank b => [b]
  | _ => []

theorem extend {fresh : BNodeId → String} {ps : PatternSet} {g : GraphDen}
    {μ : Mapping} {σ : Assignment} (hf : Fresh fresh ps)
    (finite : ∃ xs : List Pattern, ∀ p ∈ ps, p ∈ xs)
    (h : Semantics.Witness ps g μ σ) : ∃ ν, Extends fresh μ σ ν := by
  classical
  let value (v : String) :=
    if e : ∃ b, fresh b = v then σ (Classical.choose e) else μ.value v
  have atLabel (b : BNodeId) : value (fresh b) = σ b := by
    have e : ∃ x, fresh x = fresh b := ⟨b,rfl⟩
    unfold value
    rw [dif_pos e,hf.1 _ _ (Classical.choose_spec e)]
  have elsewhere (v : String) (outside : ∀ b, fresh b ≠ v) : value v = μ.value v := by
    exact dif_neg (fun ⟨b,hb⟩ => outside b hb)
  obtain ⟨xs,bound⟩ := finite
  obtain ⟨vs,dom⟩ := μ.finite
  let labels := xs.flatMap fun p => label p.s ++ label p.o
  refine ⟨⟨value,vs ++ labels.map fresh,?_⟩,atLabel,elsewhere⟩
  intro v present
  apply List.mem_append.mpr
  by_cases e : ∃ b, fresh b = v
  · obtain ⟨b,rfl⟩ := e
    rw [atLabel] at present
    obtain ⟨p,hp,used⟩ := (h.2.1 b).mp (Option.isSome_iff_ne_none.mpr present)
    right
    apply List.mem_map_of_mem
    refine List.mem_flatMap.mpr ⟨p,bound p hp,?_⟩
    rcases used with eq | eq <;> simp [eq,label]
  · rw [elsewhere v (fun b hb => e ⟨b,hb⟩)] at present
    exact .inl (dom v present)

/-- Extensional uniqueness includes variables outside the domain. -/
theorem Extends.unique {fresh : BNodeId → String} {μ ν ν' : Mapping} {σ : Assignment}
    (h : Extends fresh μ σ ν) (k : Extends fresh μ σ ν') : ν = ν' := by
  apply Mapping.ext
  intro v
  by_cases e : ∃ b, fresh b = v
  · obtain ⟨b,rfl⟩ := e
    exact (h.1 b).trans (k.1 b).symm
  · have outside : ∀ b, fresh b ≠ v := fun b hb => e ⟨b,hb⟩
    exact (h.2 v outside).trans (k.2 v outside).symm

#print axioms extend
#print axioms Extends.unique
end L4Factoidal.SPARQL.BgpSpec.Replacement

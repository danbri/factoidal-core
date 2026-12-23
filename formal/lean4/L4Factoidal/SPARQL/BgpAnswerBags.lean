/-
SPARQL 1.1 Query §§18.3.1, 18.5.
https://www.w3.org/TR/2013/REC-sparql11-query-20130321/

Relate the multiplicities of finite answer rows to bags of partial
functions. This refinement needs no assumptions on the storage backend.
-/
import L4Factoidal.SPARQL.BagRefinement
import L4Factoidal.SPARQL.BgpAnswers

namespace L4Factoidal.SPARQL.BagRefinement
open BagSpec
open scoped Classical
open L4Factoidal.RDF

private theorem witness_iff (ps : BgpSpec.PatternSet) (g : GraphDen) (x : Binding)
    (σ : BgpSpec.Assignment) :
    BgpSpec.Semantics.Witness ps g (mapping x) σ ↔ BgpSpec.Witness ps g x σ :=
  Iff.rfl

private theorem unit_sum (ws : List BgpSpec.Assignment) :
    (ws.map (fun _ => 1 : BgpSpec.Assignment → Nat)).sum = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => simp [List.map_cons, List.sum_cons, ih, Nat.add_comm]

/-- Every finite-domain partial function has a row presentation. Thus
agreement on presentations is agreement on every mapping in §18.3.1.
This includes multiplicities of zero and rows in any variable order. -/
theorem answers_iff {ps : BgpSpec.PatternSet} {g : GraphDen} {xs : SolutionSeq} :
    BgpSpec.Answers ps g xs ↔ BgpSpec.Semantics.Answers ps g (bag xs) := by
  constructor
  · intro h μ
    obtain ⟨x, _, rfl⟩ := present_mapping μ
    obtain ⟨ws, nd, mem, count⟩ := h x
    refine ⟨ws, nd, fun σ => (mem σ).trans (witness_iff _ _ _ _).symm, ?_⟩
    rw [card_mapping, unit_sum, count]
  · intro h x
    obtain ⟨ws, nd, mem, count⟩ := h (mapping x)
    rw [card_mapping, unit_sum] at count
    exact ⟨ws, nd, fun σ => (mem σ).trans (witness_iff _ _ _ _), count⟩

/-- The result for a lowered BGP, including scoping and projection of
its internal blank-node variables, realises the independent answer bag. -/
theorem evalGraph_spec {b : Bgp} {ps : BgpSpec.PatternSet}
    (same : BgpSpec.SamePattern b ps) (g : Graph) :
    BgpSpec.Semantics.Answers ps (.ofList g) (bag (BgpSpec.evalGraph b g)) :=
  answers_iff.mp (BgpSpec.evalGraph_answers same g)

#print axioms answers_iff
#print axioms evalGraph_spec
end L4Factoidal.SPARQL.BagRefinement

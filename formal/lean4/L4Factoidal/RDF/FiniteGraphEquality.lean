/-
Executable equality for finite graphs in a shared blank-node scope.
RDF 1.1 Concepts §3, https://www.w3.org/TR/rdf11-concepts/#section-rdf-graph

Compare both inclusions. No sorting or deduplication is required.
The two lifts ensure the result is independent of the presentation
chosen for either graph.
-/
import L4Factoidal.RDF.FiniteGraph

namespace L4Factoidal.RDF.FiniteGraph

private def same (xs ys : List Triple) : Bool :=
  xs.all (fun t => decide (t ∈ ys)) && ys.all (fun t => decide (t ∈ xs))

private theorem same_iff (xs ys : List Triple) :
    same xs ys = true ↔ GraphDen.ofList xs = GraphDen.ofList ys := by
  simp only [same,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,GraphDen.ofList_eq_iff]
  exact ⟨fun ⟨f,g⟩ t => ⟨f t,g t⟩,fun h => ⟨fun t => (h t).mp,fun t => (h t).mpr⟩⟩

private def compareWith (xs : List Triple) : FiniteGraph → Bool :=
  lift (same xs) (by
    intro ys zs eq
    exact Bool.eq_iff_iff.mpr (by rw [same_iff,same_iff,eq]))

def equal : FiniteGraph → FiniteGraph → Bool :=
  lift compareWith (by
    intro xs ys eq
    funext g
    induction g using induction with
    | each zs =>
      change same xs zs = same ys zs
      exact Bool.eq_iff_iff.mpr (by rw [same_iff,same_iff,eq]))

/-- Equality.
Says: the decision agrees with extensional graph equality on both arguments.
Does not say: the graphs have been compared modulo blank-node renaming. -/
theorem equal_iff (g h : FiniteGraph) : equal g h = true ↔ g = h := by
  induction g using induction with
  | each xs =>
    induction h using induction with
    | each ys =>
      exact (same_iff xs ys).trans ⟨fun eq => ext eq,fun eq => congrArg denote eq⟩

instance : DecidableEq FiniteGraph :=
  fun g h => decidable_of_iff (equal g h = true) (equal_iff g h)

#print axioms same_iff
#print axioms equal_iff
end L4Factoidal.RDF.FiniteGraph

/-
Client of OWL 2 RDF-Based Semantics, Tables 5.6 and 5.12.
Local bounds guard witness identification separately at each point.
Only the finite search here has a path length or split budget.
-/
import L4Factoidal.OWL.RdfBased.CardinalityAugment
import L4Factoidal.OWL.RdfBased.LimitEdges

namespace L4Factoidal.OWL.RdfBased.LocalMaximumCheck
open L4Factoidal.RDF Spec2004 CardinalityInput LimitIndex
open SharedRestrictionCheck (resourceOnly)

private def run (xs graph : List Triple) : Bool :=
  let ks := limits xs graph
  !ks.isEmpty && (PointCheck.attempts graph).any
    (PointCheck.searchWith (LimitEdges.branchWith graph ks) graph)

def clash (xs : List Triple) : Bool :=
  let rs := resources xs ++ CardinalityAugment.links xs
  CardinalityAugment.withinBudget xs && AliasProjection.compatible xs && resourceOnly rs && run xs (Legacy.ordered rs)

variable {xs ys : List Triple}

theorem clash_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : clash xs = clash ys := by
  have eq : ∀ t, t ∈ resources xs ++ CardinalityAugment.links xs ↔
      t ∈ resources ys ++ CardinalityAugment.links ys := by
    intro t
    simp only [List.mem_append,resources_congr same,CardinalityAugment.links_congr same]
  simp only [clash,CardinalityAugment.budget_congr same,AliasProjection.compatible_congr same,← Legacy.resource_congr eq]
  by_cases h : resourceOnly (resources xs ++ CardinalityAugment.links xs) = true
  · simp only [run,Legacy.ordered_congr eq h,limits_congr same]
  · simp [h]

theorem clash_sound (o : JointDatatypes.Options) (iri : WfIri → Prop) (tag : String → Prop)
    (r : Reading) (multiple : Bool) (ok : clash xs = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
      ¬ Rdf2004.Consistent (JointDatatypes.rdf o iri tag r) multiple (· = g) := by
  simp only [clash,run,Bool.and_eq_true] at ok
  refine ⟨AliasProjection.exists_compatible ok.1.1.2,?_⟩
  intro g pg proj consistent
  obtain ⟨v,i,l,p,embed,sem,cover,a,sat⟩ := Rdf2004.consistent_singleton.mp consistent
  let rs := resources xs ++ CardinalityAugment.links xs
  let graph := Legacy.ordered rs
  have holds : GraphDen.HoldsAll i a (.ofList graph) :=
    fun t ht => CardinalityAugment.sound sem proj cover sat t ((Legacy.mem_ordered t rs).mp ht)
  have good : ∀ k ∈ limits xs graph, Sound i a k := LimitIndex.sound sem proj cover sat
  obtain ⟨budget,_,hit⟩ := List.any_eq_true.mp ok.2.2
  exact PointCheck.searchWith_false sem.tables holds (budget := budget)
    (edges := LimitEdges.branchWith graph (limits xs graph))
    (fun _ _ _ hr => LimitEdges.branchWith_sound sem.tables holds good hr) hit

#print axioms clash_congr
#print axioms clash_sound
end L4Factoidal.OWL.RdfBased.LocalMaximumCheck

/-
SPARQL 1.1 §18.3.1. Each full mapping occurs at most once when
the evaluator scans a duplicate-free enumeration of the scoping graph.
Projection away from pattern blank nodes can still produce repeated
visible answers, one for each distinct instance mapping.
-/
import L4Factoidal.SPARQL.BgpRefinement
import L4Factoidal.SPARQL.AlgebraRefinement

namespace L4Factoidal.SPARQL.BgpSpec

open L4Factoidal.RDF
open AlgebraSpec

/-- Implication.
Says: extensional equality preserves every binding.
Does not say: one-way extension implies equality. -/
private theorem extends_of_eq {m n : Binding} (eq : SMapEq m n) : Extends m n := by
  intro v t h
  rw [AlgebraRefinement.binding_lookup_eq_sval, ← eq v,
    ← AlgebraRefinement.binding_lookup_eq_sval]
  exact h

/-- Invariant.
Says: later matches preserve the triple that started each branch.
Does not say: every branch succeeds. -/
private theorem grounds {tp : TriplePattern} {t : Triple} {seed mid row : Binding}
    {g : Graph} {rest : Bgp} (first : tpMatch tp t seed = some mid)
    (later : row ∈ evalBgpFrom g rest mid) : instTriple id row tp = some t := by
  obtain ⟨u, hu, he⟩ := tpMatch_inst first
  rw [← (Triple.eqb_iff_eq u t).mp he]
  exact instTriple_mono (evalBgpFrom_extends rest later) hu

/-- Invariant.
Says: from one seed, distinct paths through a set give different full mappings.
Does not say: different seeds give different results. -/
private theorem evalBgpFrom_distinct (b : Bgp) (g : Graph) (h : g.Nodup) (seed : Binding) :
    (evalBgpFrom g b seed).Pairwise (fun m n => ¬ SMapEq m n) := by
  induction b generalizing seed with
  | nil => exact List.pairwise_singleton _ _
  | cons tp rest ih =>
    rw [evalBgpFrom, List.pairwise_flatMap]
    refine ⟨fun mid _ => ih mid, ?_⟩
    rw [evalTP, List.pairwise_filterMap]
    apply List.Pairwise.imp _ h
    intro t u hne mid hm mid' hm' m hrow n hrow' eq
    have ht : instTriple id n tp = some t :=
      instTriple_mono (extends_of_eq eq) (grounds hm hrow)
    have hu : instTriple id n tp = some u := grounds hm' hrow'
    exact hne (Option.some.inj (ht.symm.trans hu))

/-- Uniqueness.
Says: each full mapping occurs at most once when scanning each triple once.
Does not say: visible mappings remain distinct after hiding blank-node bindings. -/
theorem evalBgp_distinct (b : Bgp) (g : Graph) (h : g.Nodup) :
    (evalBgp b g).Pairwise (fun m n => ¬ AlgebraSpec.SMapEq m n) :=
  evalBgpFrom_distinct b g h Binding.empty

#print axioms evalBgp_distinct

end L4Factoidal.SPARQL.BgpSpec

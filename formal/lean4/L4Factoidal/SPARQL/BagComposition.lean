/-
Composition of SPARQL 1.1 §§18.3.1 and 18.5. Evaluation of each BGP
provides the key uniqueness that the natural join refinement needs.
The last two theorems also relate the algebra evaluator and a backend
reading an active graph to the same mathematical operation on bags.
-/
import L4Factoidal.SPARQL.BagRefinement
import L4Factoidal.SPARQL.BgpAnswers
import L4Factoidal.Storage.BackendAgreement

namespace L4Factoidal.SPARQL.BagRefinement

open BagSpec
open scoped Classical
open L4Factoidal.RDF
open L4Factoidal.Storage
open BackendAgreement (Nd nd_empty nd_bind evalBgpFrom_nd)

theorem evalBgp_ok (b : Bgp) (g : Graph) : RowsOK (evalBgp b g) :=
  fun x h => (smapWf_iff x).mpr (evalBgpFrom_nd b nd_empty x h)

private theorem merge_nd (y : Binding) {x : Binding} (hx : Nd x) : Nd (x.merge y) := by
  induction y generalizing x with
  | nil => exact hx
  | cons p y ih =>
    obtain ⟨v, t⟩ := p
    rw [Binding.merge]
    split
    · exact ih hx
    · rename_i miss
      exact ih (nd_bind hx miss t)

/-- A join result is itself suitable as the left input of another join. -/
theorem RowsOK.join {xs : SolutionSeq} (hx : RowsOK xs) (ys : SolutionSeq) :
    RowsOK (SPARQL.join xs ys) := by
  intro z hz
  obtain ⟨x, h, y, _, _, rfl⟩ := AlgebraRefinement.mem_join hz
  exact (smapWf_iff _).mpr (merge_nd y ((smapWf_iff x).mp (hx x h)))

theorem evalGraph_ok (b : Bgp) (g : Graph) : RowsOK (BgpSpec.evalGraph b g) := by
  intro m hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  apply (smapWf_iff _).mpr
  exact (List.filter_sublist.map Prod.fst).nodup ((smapWf_iff x).mp (evalBgp_ok _ _ x hx))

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

/-- The two input bags are determined solely by the pattern and graph
sets. The implementation chooses how to enumerate and join them. -/
theorem bgp_join_spec {l r : Bgp} {ps qs : BgpSpec.PatternSet}
    (left : BgpSpec.SamePattern l ps) (right : BgpSpec.SamePattern r qs)
    {g h : Graph} {a b : Bag}
    (ha : BgpSpec.Semantics.Answers ps (.ofList g) a)
    (hb : BgpSpec.Semantics.Answers qs (.ofList h) b) :
    Join a b (bag (hashJoin (BgpSpec.evalGraph l g) (BgpSpec.evalGraph r h))) := by
  rw [ha.unique (evalGraph_spec left g), hb.unique (evalGraph_spec right h)]
  exact hashJoin_spec (evalGraph_ok _ _) _

#print axioms answers_iff
#print axioms evalGraph_spec
#print axioms bgp_join_spec

/-- Join of two BGP answer bags with independently scoped blank nodes.
Any presentations satisfying the witness counts are admissible, even
if neither uses the evaluator's row order or variable order. The graphs
may have been supplied with repeated triples. -/
theorem bgp_join {l r : Bgp} {ps qs : BgpSpec.PatternSet}
    (left : BgpSpec.SamePattern l ps) (right : BgpSpec.SamePattern r qs)
    {g h : Graph} {xs ys : SolutionSeq}
    (a : BgpSpec.Answers ps (.ofList g) xs) (b : BgpSpec.Answers qs (.ofList h) ys) :
    Join (bag xs) (bag ys) (bag (hashJoin (BgpSpec.evalGraph l g) (BgpSpec.evalGraph r h))) := by
  exact bgp_join_spec left right (answers_iff.mp a) (answers_iff.mp b)

/-- The actual algebra evaluation of Join(BGP, BGP) uses the hash join
over indexed scans. The BGP arguments here are the lowered patterns,
including any internal variables. -/
theorem evalIn_bgp_join (ds : Dataset) (g : Graph) (l r : Bgp) :
    Join (bag (evalBgp l g)) (bag (evalBgp r g))
      (bag ((GraphPattern.join (.bgp l) (.bgp r)).evalIn ds g)) := by
  rw [GraphPattern.evalIn, evalIn_bgp, evalIn_bgp]
  exact hashJoin_spec (evalBgp_ok l g) _
  all_goals simp

open Sbm11.IdGroup (SolEquiv BindEq Pw)

private theorem map_eq_of_pw {xs ys : SolutionSeq} (h : Pw BindEq xs ys) :
    xs.map mapping = ys.map mapping := by
  induction h with
  | nil => rfl
  | cons same _ ih =>
    rw [List.map_cons, List.map_cons, ih]
    congr 1
    apply mapping_eq.mpr
    intro v
    rw [← AlgebraRefinement.binding_lookup_eq_sval, ← AlgebraRefinement.binding_lookup_eq_sval]
    exact same v

theorem bag_eq_of_solEquiv {xs ys : SolutionSeq} (h : SolEquiv xs ys) : bag xs = bag ys := by
  obtain ⟨zs, perm, pw⟩ := h
  apply Bag.ext
  intro μ
  change (xs.map mapping).count μ = (ys.map mapping).count μ
  rw [(perm.map mapping).count_eq, map_eq_of_pw pw]

open StoreBackend StoreDataset
open BackendRefinement (NamedRel GraphRel)

/-- The backend evaluator satisfies the same sum of products for a join
of ordinary lowered BGPs. Its graph indices must read the supplied graphs.
Full-text search has separate evaluation rules. -/
theorem backend_bgp_join (env : EvalEnv) (dsb : DatasetBackend) (ds : Dataset)
    (hn : NamedRel dsb.named ds.named) (hnd : (dsb.named.map (·.name)).Nodup)
    (gb : GraphBackend) (g : Graph) (hr : GraphRel gb g)
    (l r : Bgp) (hl : bgpHasFulltext l = false) (hr' : bgpHasFulltext r = false) :
    Join (bag (evalBgp l g)) (bag (evalBgp r g))
      (bag (evalPatternBackend env dsb (.join (.bgp l) (.bgp r)) gb)) := by
  have h := BackendAgreement.evalPatternBackend_ref env dsb ds hn hnd
    (.join (.bgp l) (.bgp r)) ⟨hl, hr'⟩ gb g hr
  rw [bag_eq_of_solEquiv h.toSolEquiv,
      Sbm11.IdGroup.refSol_join_eq (l := .bgp l) (r := .bgp r) _ _ _ trivial trivial,
      Sbm11.IdLeaf.refSol_bgp _ _ _ _ hl, Sbm11.IdLeaf.refSol_bgp _ _ _ _ hr']
  exact join_spec (evalBgp_ok _ _) _

#print axioms RowsOK.join
#print axioms bgp_join
#print axioms evalIn_bgp_join
#print axioms backend_bgp_join

end L4Factoidal.SPARQL.BagRefinement

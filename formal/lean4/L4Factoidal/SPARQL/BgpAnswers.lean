/-
SPARQL 1.1 Query §18.3.1. Count the distinct instance mappings on the
blank nodes of an original pattern, for a fixed visible solution mapping.
The reference evaluator enumerates the triples of the scoping graph
once each. A hidden binding may be erased only after this enumeration.
-/
import L4Factoidal.SPARQL.BgpNames
import L4Factoidal.SPARQL.BgpDistinct
import L4Factoidal.Storage.Sbm11.IdExistsTheorems
import L4Factoidal.RDF.GraphRefinement

namespace L4Factoidal.SPARQL.BgpSpec

open L4Factoidal.RDF
open L4Factoidal.Unified
open AlgebraSpec
open AlgebraRefinement (binding_lookup_eq_sval)

/-- The components of a full result binding are the mapping visible to
the query and the hidden RDF instance mapping. -/
private def visible (m : Binding) : Binding :=
  m.filter (fun vt => !isSyntheticBnodeVar vt.1)

private def hidden (m : Binding) : Assignment :=
  fun k => m.lookup (syntheticBnodeVar k)

/-- Projection.
Says: filtering erases precisely the generated keys.
Does not say: the input row has unique keys. -/
private theorem visible_lookup (m : Binding) (v : String) :
    sval v (visible m) = if isSyntheticBnodeVar v then none else m.lookup v := by
  rw [← binding_lookup_eq_sval]
  induction m with
  | nil => simp [visible, Binding.lookup]
  | cons x tail ih =>
    obtain ⟨w,t⟩ := x
    by_cases e : w = v
    · subst w
      cases hv : isSyntheticBnodeVar v <;> simp [visible, Binding.lookup, hv] at ih ⊢
      exact ih
    · unfold visible at ih ⊢
      cases hw : isSyntheticBnodeVar w <;> simp [Binding.lookup, hw, e, ih]

/-- Reconstruction.
Says: the two components recover each lookup of a full row.
Does not say: they recover the list order. -/
private theorem reassemble (m : Binding) (v : String) :
    m.lookup v = value (visible m) (hidden m) v := by
  cases hv : isSyntheticBnodeVar v with
  | true =>
    obtain ⟨k, rfl⟩ := (isSyntheticBnodeVar_iff _).mp hv
    rw [blank_value]
    rfl
  | false => simp [value, hv, visible_lookup]

/-- Congruence.
Says: any extensionally equal visible mapping gives the same reconstruction.
Does not say: the visible mapping alone determines the row. -/
private theorem full_mapping {m : Binding} {mu : SMap}
    (eq : SMapEq mu (visible m)) (v : String) : m.lookup v = value mu (hidden m) v := by
  rw [reassemble m v]
  simp only [value, eq v]

/-- Injectivity.
Says: agreement on both components implies equality on all lookups.
Does not say: the association lists are identical. -/
private theorem components_injective {m n : Binding} {mu : SMap}
    (hm : SMapEq mu (visible m)) (hn : SMapEq mu (visible n))
    (hh : hidden m = hidden n) : SMapEq m n := by
  intro v
  rw [← binding_lookup_eq_sval, ← binding_lookup_eq_sval, full_mapping hm, full_mapping hn, hh]

/-- Domain invariant.
Says: the full row binds exactly the keys of the rewritten pattern.
Does not say: every such binding matches the graph. -/
private theorem full_domain {b ps} (same : SamePattern b ps) {g : Graph} {m : Binding}
    (row : m ∈ evalBgp (b.map rewriteBnodeTriple) g) (v : String) :
    (m.lookup v).isSome = true ↔ v ∈ bgpVars (b.map rewriteBnodeTriple) := by
  constructor
  · intro bound
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp bound
    have h := L4Factoidal.Storage.Sbm11.IdExists.evalBgpFrom_dom g _ row hu
    exact h.resolve_left (by simp [Binding.empty, Binding.lookup])
  · intro hv
    obtain ⟨_, _, bound⟩ := bgp_eval_complete (ttFree same) (bgp_eval_sound row)
    obtain ⟨u, _, hu, _⟩ := bound v hv
    exact Option.isSome_iff_exists.mpr ⟨u, hu⟩

/-- Uniqueness.
Says: each fixed visible mapping has distinct hidden assignments on a set.
Does not say: the visible mappings occur only once. -/
private theorem rows_unique {b : Bgp} {g : Graph} (hg : g.Nodup) (mu : SMap) :
    (((evalBgp b g).filter fun m => smapEqb mu (visible m)).map hidden).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ ((evalBgp_distinct b g hg).filter _)
  intro m n hm hn diff eq
  exact diff (components_injective (smapEqb_sound (List.mem_filter.mp hm).2)
    (smapEqb_sound (List.mem_filter.mp hn).2) eq)

/-- Soundness.
Says: each full row determines a witness for its visible mapping.
Does not say: two rows have different visible mappings. -/
private theorem row_witness {b ps} (same : SamePattern b ps) {g : Graph} {m : Binding}
    (row : m ∈ evalBgp (b.map rewriteBnodeTriple) g) {mu : SMap}
    (eq : SMapEq mu (visible m)) : Witness ps (GraphDen.ofList g) mu (hidden m) := by
  apply (witness_iff_returned same g mu (hidden m)).mpr
  refine ⟨?_, ?_, m, row, fun v _ => full_mapping eq v⟩
  · intro v
    rw [eq, visible_lookup, ← visible_iff same, ← full_domain same row]
    cases isSyntheticBnodeVar v <;> simp
  · intro k
    exact (full_domain same row _).trans (hidden_iff same k)

/-- Domain lemma.
Says: two partial values agree at an absent key.
Does not say: they agree at present keys. -/
private theorem none_of_iff {x y : Option Term} {P : Prop} (none : ¬ P)
    (hx : x.isSome = true ↔ P) (hy : y.isSome = true ↔ P) : x = y := by
  cases x <;> cases y <;> simp_all

/-- Completeness.
Says: an original witness fixes both components of a returned row
on every key, including absent ones.
Does not say: the association lists have the same order. -/
private theorem witness_row {b ps} (same : SamePattern b ps) {g : Graph}
    {mu : SMap} {σ : Assignment} (w : Witness ps (GraphDen.ofList g) mu σ) :
    ∃ m ∈ evalBgp (b.map rewriteBnodeTriple) g, SMapEq mu (visible m) ∧ hidden m = σ := by
  obtain ⟨hmu, hσ, m, row, agree⟩ := (witness_iff_returned same g mu σ).mp w
  have out := row_witness same row (SMapEq.refl _)
  refine ⟨m, row, ?_, ?_⟩
  · intro v
    by_cases h : ∃ p ∈ ps, p.usesVar v
    · obtain ⟨hv, ok⟩ := (visible_iff same v).mpr h
      rw [visible_lookup, agree _ hv]
      simp [value, ok]
    · exact none_of_iff h (hmu v) (out.1 v)
  · funext k
    by_cases h : ∃ p ∈ ps, p.usesBlank k
    · rw [hidden, agree _ ((hidden_iff same k).mpr h), blank_value]
    · exact none_of_iff h (out.2.1 k) (hσ k)

/-- Refinement.
Says: when each triple occurs once, the reference BGP evaluator with name
rewriting and projection gives the §18.3.1 multiplicity of every mapping.
Does not say: a duplicate in a raw input list is harmless. -/
theorem evalBgp_answers {b ps} (same : SamePattern b ps) (g : Graph) (hg : g.Nodup) :
    Answers ps (GraphDen.ofList g)
      (stripSyntheticBnodeVars (evalBgp (b.map rewriteBnodeTriple) g)) := by
  intro mu
  let rows := evalBgp (b.map rewriteBnodeTriple) g
  refine ⟨(rows.filter fun m => smapEqb mu (visible m)).map hidden, rows_unique hg mu, ?_, ?_⟩
  · intro σ
    constructor
    · intro h
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
      obtain ⟨row, eq⟩ := List.mem_filter.mp hm
      exact row_witness same row (smapEqb_sound eq)
    · intro h
      obtain ⟨m, row, eq, hm⟩ := witness_row same h
      exact List.mem_map.mpr ⟨m, List.mem_filter.mpr ⟨row, smapEqb_complete eq⟩, hm⟩
  · rw [mult, stripSyntheticBnodeVars, List.filter_map, List.length_map, List.length_map]
    rfl

/-- With a successful N-Quads read, the ordinary scan of the default
graph already has the required multiplicity. This uses the reader's
storage invariant and assumes the default graph is active. -/
theorem nquads_default_answers {b ps} (same : SamePattern b ps) {text : String} {ds : Dataset}
    (parsed : L4Factoidal.Syntax.parseNQuadsFast text .rdf11 = .ok ds) :
    Answers ps (ds.den.graphAt none)
      (stripSyntheticBnodeVars (evalBgp (b.map rewriteBnodeTriple) ds.default)) := by
  rw [Dataset.default_graph]
  exact evalBgp_answers same _ (parseNQuadsFast_isSet _ _ _ parsed).default.nodup

/-- When a stored named graph is active, the dataset's uniqueness
invariant identifies its entire set of triples and prevents overcounting. -/
theorem named_graph_answers {b ps} (same : SamePattern b ps) {ds : Dataset} (hs : ds.IsSet)
    {ng : NamedGraph} (hn : ng ∈ ds.named) :
    Answers ps (ds.den.graphAt (some ng.name))
      (stripSyntheticBnodeVars (evalBgp (b.map rewriteBnodeTriple) ng.graph)) := by
  obtain ⟨nd, keys⟩ := hs.den_named hn
  have eq : ds.den.graphAt (some ng.name) = GraphDen.ofList ng.graph := by
    apply GraphDen.ext
    intro t
    exact (keys t).trans ((Graph.mem_iff_keys t ng.graph).symm.trans (Graph.mem_iff t ng.graph))
  rw [eq]
  exact evalBgp_answers same _ nd.nodup

#print axioms nquads_default_answers
#print axioms named_graph_answers

/-- A finite enumeration supplied directly by a caller may repeat a
triple. Remove duplicates before scanning, never from the visible rows. -/
def evalGraph (b : Bgp) (g : Graph) : SolutionSeq :=
  stripSyntheticBnodeVars (evalBgp (b.map rewriteBnodeTriple) g.toSet)

/-- Refinement.
Says: any finite enumeration of the scoping graph gives the required
witness counts.
Does not say: the scoping graph was chosen correctly. -/
theorem evalGraph_answers {b ps} (same : SamePattern b ps) (g : Graph) :
    Answers ps (GraphDen.ofList g) (evalGraph b g) := by
  have h := evalBgp_answers same _ (Graph.toSet_keyNodup g).nodup
  rw [GraphDen.ofList_toSet] at h
  exact h

/-- Invariance under equal sets of patterns and triples.
Says: rearranging or repeating patterns, triples or both preserves every count.
Does not say: the sequence of returned rows is unchanged. -/
theorem evalGraph_congr {b b' ps} (same : SamePattern b ps) (same' : SamePattern b' ps)
    {g g' : Graph} (eq : GraphDen.ofList g = GraphDen.ofList g') (mu : SMap) :
    mult mu (evalGraph b g) = mult mu (evalGraph b' g') := by
  have h := evalGraph_answers same g
  rw [eq] at h
  exact h.mult_eq (evalGraph_answers same' g') mu

/-- Invariance under equal scoping graphs.
Says: any two enumerations of a scoping graph give the same counts.
Does not say: graphs with unrelated blank-node scopes are interchangeable. -/
theorem evalGraph_mult_eq {b ps} (same : SamePattern b ps) {g g' : Graph}
    (eq : GraphDen.ofList g = GraphDen.ofList g') (mu : SMap) :
    mult mu (evalGraph b g) = mult mu (evalGraph b g') :=
  evalGraph_congr same same eq mu

#print axioms evalGraph_congr
#print axioms evalGraph_mult_eq
#print axioms evalBgp_answers
#print axioms evalGraph_answers

end L4Factoidal.SPARQL.BgpSpec

/-
A regression at the boundary between the original BGP semantics and the
engine, for one query. The witness count is independent of the variable
name used to represent a blank node during evaluation.
-/
import L4Factoidal.SPARQL.BagComposition
import L4Factoidal.SPARQL.Query

namespace L4Factoidal.SPARQL.BgpSpec.Tests

open L4Factoidal.RDF
open AlgebraSpec

private def a : WfIri := ⟨"urn:a", rfl⟩
private def b : WfIri := ⟨"urn:b", rfl⟩
private def c : WfIri := ⟨"urn:c", rfl⟩
private def p : WfIri := ⟨"urn:p", rfl⟩
private def dataGraph : Graph :=
  [⟨.iri a, p, .iri b⟩, ⟨.iri c, p, .iri b⟩]

-- SELECT * WHERE { _:x <urn:p> ?_bnode_x }
private def pattern : PatternSet := PatternSet.ofList [⟨.blank "x", .inl p, .var "_bnode_x"⟩]
private def query : Bgp := [⟨.bnode "x", .iri p, .var "_bnode_x"⟩]
private def answer : SMap := [("_bnode_x", .iri b)]
private def assign (i : WfIri) : Assignment :=
  fun k => if k = "x" then some (.iri i) else none

private theorem answer_value (v : String) :
    sval v answer = if v = "_bnode_x" then some (.iri b) else none := by
  by_cases h : v = "_bnode_x"
  · simp [sval, answer, h]
  · simp [sval, answer, List.lookup, h, beq_eq_false_iff_ne.mpr h]

private theorem witnesses (mu : SMap) (σ : Assignment) :
    Witness pattern (GraphDen.ofList dataGraph) mu σ ↔
      SMapEq mu answer ∧ (σ = assign a ∨ σ = assign c) := by
  simp [Witness, pattern, dataGraph, Pattern.usesVar, Pattern.usesBlank, Instance,
    denote, Subject.toTerm]
  constructor
  · rintro ⟨hv, hk, hmatch⟩
    have hvar (h : sval "_bnode_x" mu = some (.iri b)) : SMapEq mu answer := by
      intro v
      rw [answer_value]
      split
      · subst v
        exact h
      · rename_i hne
        simpa [hne, Ne.symm hne] using hv v
    have hb (i : WfIri) (h : σ "x" = some (.iri i)) : σ = assign i := by
      funext k
      unfold assign
      split
      · subst k
        exact h
      · rename_i hne
        simpa [hne, Ne.symm hne] using hk k
    rcases hmatch with ⟨ha, h⟩ | ⟨hc, h⟩
    · exact ⟨hvar h, .inl (hb a ha)⟩
    · exact ⟨hvar h, .inr (hb c hc)⟩
  · rintro ⟨he, rfl | rfl⟩ <;> unfold SMapEq at he <;>
      simp only [he, answer_value, assign] <;> simp <;>
      exact ⟨fun _ => eq_comm, fun _ => eq_comm⟩

private theorem same : SamePattern query pattern := by
  have read : Reads ⟨.bnode "x", .iri p, .var "_bnode_x"⟩
      ⟨.blank "x", .inl p, .var "_bnode_x"⟩ :=
    ⟨.blank _, .iri _, .var _ (isSyntheticBnodeVar_false (by decide))⟩
  simpa [SamePattern, query, pattern] using read

-- Apply the general lowering result to the colliding spellings. This
-- checks that the admission conditions include the regression input.
example (i : WfIri) (hi : i = a ∨ i = c) :
    ∃ m ∈ evalBgp (query.map rewriteBnodeTriple) dataGraph,
      ∀ v ∈ L4Factoidal.Unified.bgpVars (query.map rewriteBnodeTriple),
        m.lookup v = value answer (assign i) v := by
  have hw := (witnesses answer (assign i)).mpr
    ⟨SMapEq.refl _, hi.imp (congrArg assign) (congrArg assign)⟩
  exact ((witness_iff_returned same dataGraph answer (assign i)).mp hw).2.2

private theorem distinct_assignments : assign a ≠ assign c :=
  fun he => absurd (congrFun he "x") (by decide)

/-- Merely returning the right set of solutions is insufficient. -/
theorem rejects_lost_duplicate : ¬ Answers pattern (GraphDen.ofList dataGraph) [answer] := by
  intro h
  obtain ⟨ws, _, hall, hcount⟩ := h answer
  have ha := (hall (assign a)).mpr ((witnesses _ _).mpr ⟨SMapEq.refl _, .inl rfl⟩)
  have hc := (hall (assign c)).mpr ((witnesses _ _).mpr ⟨SMapEq.refl _, .inr rfl⟩)
  have hl : ws.length = 1 := by rw [← hcount]; decide
  obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp hl
  exact distinct_assignments ((List.mem_singleton.mp ha).trans (List.mem_singleton.mp hc).symm)

private def fullRow (i : WfIri) := answer ++ [(syntheticBnodeVar "x", .iri i)]

/-- Computation.
Says: erasing the synthetic variable retains the similarly spelled query variable.
Does not say: reading arbitrary user names as synthetic is sound. -/
private theorem erase_row (i : WfIri) :
    (fullRow i).filter (fun vt => !isSyntheticBnodeVar vt.1) = answer := by
  have keep : isSyntheticBnodeVar "_bnode_x" = false :=
    isSyntheticBnodeVar_false (by decide)
  have drop : isSyntheticBnodeVar (syntheticBnodeVar "x") = true :=
    (isSyntheticBnodeVar_iff _).mpr ⟨"x", rfl⟩
  simp [fullRow, answer, keep, drop]

/-- Computation.
Says: two distinct witnesses on this graph give two copies of the visible answer.
Does not say: the full bindings coincide. -/
private theorem two_rows :
    stripSyntheticBnodeVars (evalBgp (query.map rewriteBnodeTriple) dataGraph) =
      [answer, answer] := by
  have raw : evalBgp (query.map rewriteBnodeTriple) dataGraph =
      [fullRow a, fullRow c] := by decide
  simp [raw, stripSyntheticBnodeVars, erase_row]

theorem two_witnesses :
    Answers pattern (GraphDen.ofList dataGraph)
      (stripSyntheticBnodeVars (evalBgp (query.map rewriteBnodeTriple) dataGraph)) := by
  rw [two_rows]
  intro mu
  by_cases hm : SMapEq mu answer
  · refine ⟨[assign a, assign c], by simp [distinct_assignments], ?_, ?_⟩
    · simp [witnesses, hm]
    · simp [mult, smapEqb_complete hm]
  · have he : smapEqb mu answer = false := by
      cases h : smapEqb mu answer
      · rfl
      · exact absurd (smapEqb_sound h) hm
    refine ⟨[], by simp, ?_, ?_⟩
    · simp [witnesses, hm]
    · simp [mult, he]

-- One triple written twice gives one witness. Two distinct subjects
-- projecting to the same visible mapping give two, even when the
-- pattern is repeated and every input triple appears twice.
private def redundant : Graph := dataGraph.reverse ++ dataGraph
#guard mult answer (evalGraph query [⟨.iri a, p, .iri b⟩, ⟨.iri a, p, .iri b⟩]) == 1
#guard mult answer (evalGraph query redundant) == 2
#guard mult answer (evalGraph (query ++ query) redundant) == 2

/-- Set equality.
Says: both enumerations represent the same scoping graph.
Does not say: they are permutations of each other. -/
private theorem redundant_graph : GraphDen.ofList redundant = GraphDen.ofList dataGraph := by
  rw [redundant, GraphDen.ofList_append, GraphDen.ofList_perm (List.reverse_perm dataGraph),
    GraphDen.union_self]

example (mu : SMap) : mult mu (evalGraph query redundant) =
    mult mu (evalGraph query dataGraph) :=
  evalGraph_mult_eq same redundant_graph mu

-- The repeated executable pattern still denotes one set of patterns.
example (g : Graph) (mu : SMap) :
    mult mu (evalGraph (query ++ query) g) = mult mu (evalGraph query g) := by
  have doubled : SamePattern (query ++ query) pattern := by
    simpa [SamePattern] using same
  exact evalGraph_congr doubled same rfl mu

-- Negative control. Scanning the unnormalized list violates the
-- duplicate-free input condition of evalBgp_answers.
#guard mult answer
  (stripSyntheticBnodeVars (evalBgp (query.map rewriteBnodeTriple) redundant)) == 4

/-- Counterexample.
Says: counting duplicate input triples fails the required multiplicity.
Does not say: the evaluator fails on a duplicate-free graph enumeration. -/
theorem rejects_counting_repeated_triples :
    ¬ Answers pattern (GraphDen.ofList redundant)
      (stripSyntheticBnodeVars (evalBgp (query.map rewriteBnodeTriple) redundant)) := by
  intro h
  have raw : evalBgp (query.map rewriteBnodeTriple) redundant =
      [fullRow c, fullRow a, fullRow a, fullRow c] := by decide
  rw [redundant_graph] at h
  have counts := h.mult_eq two_witnesses answer
  rw [two_rows] at counts
  simp [raw, stripSyntheticBnodeVars, erase_row] at counts
  exact absurd counts (by decide)

open BagRefinement in
/-- The same check at the independent interface. Repeating the data
does not change the graph. Two distinct blank-node assignments still
contribute twice to the same partial function. -/
theorem two_in_bag {a : BagSpec.Bag}
    (h : Semantics.Answers pattern (.ofList redundant) a) :
    a.card (mapping answer) = 2 := by
  rw [redundant_graph] at h
  rw [h.unique (answers_iff.mp two_witnesses), card_mapping, two_rows]
  decide

#print axioms two_in_bag
#print axioms rejects_counting_repeated_triples
#print axioms rejects_lost_duplicate
#print axioms two_witnesses

end L4Factoidal.SPARQL.BgpSpec.Tests

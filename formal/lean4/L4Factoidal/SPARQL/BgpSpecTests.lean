/-
A regression at the boundary between the original BGP semantics and the
engine, for one query. The witness count is independent of the variable
name used to represent a blank node during evaluation.
-/
import L4Factoidal.SPARQL.BgpSpec
import L4Factoidal.SPARQL.BgpLowering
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
private def pattern : List Pattern := [⟨.blank "x", .inl p, .var "_bnode_x"⟩]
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
    Witness pattern dataGraph mu σ ↔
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
theorem rejects_lost_duplicate : ¬ Answers pattern dataGraph [answer] := by
  intro h
  obtain ⟨ws, _, hall, hcount⟩ := h answer
  have ha := (hall (assign a)).mpr ((witnesses _ _).mpr ⟨SMapEq.refl _, .inl rfl⟩)
  have hc := (hall (assign c)).mpr ((witnesses _ _).mpr ⟨SMapEq.refl _, .inr rfl⟩)
  have hl : ws.length = 1 := by rw [← hcount]; decide
  obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp hl
  exact distinct_assignments ((List.mem_singleton.mp ha).trans (List.mem_singleton.mp hc).symm)

theorem two_witnesses :
    Answers pattern dataGraph
      (stripSyntheticBnodeVars (evalBgp (query.map rewriteBnodeTriple) dataGraph)) := by
  have hrows : stripSyntheticBnodeVars (evalBgp (query.map rewriteBnodeTriple) dataGraph)
      = [answer, answer] := by
    have raw : evalBgp (query.map rewriteBnodeTriple) dataGraph =
        [answer ++ [(syntheticBnodeVar "x", .iri a)],
         answer ++ [(syntheticBnodeVar "x", .iri c)]] := by decide
    have keep : isSyntheticBnodeVar "_bnode_x" = false :=
      isSyntheticBnodeVar_false (by decide)
    have drop : isSyntheticBnodeVar (syntheticBnodeVar "x") = true :=
      (isSyntheticBnodeVar_iff _).mpr ⟨"x", rfl⟩
    simp [raw, answer, stripSyntheticBnodeVars, keep, drop]
  rw [hrows]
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

#print axioms rejects_lost_duplicate
#print axioms two_witnesses

end L4Factoidal.SPARQL.BgpSpec.Tests

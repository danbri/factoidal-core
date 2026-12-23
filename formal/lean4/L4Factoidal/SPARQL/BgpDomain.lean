/-
SPARQL 1.1 Query §18.3.1, basic graph pattern matching.
https://www.w3.org/TR/2013/REC-sparql11-query-20130321/

Variable-domain bounds for the reference evaluator, shared by the
answer-bag refinement and the indexed FILTER EXISTS proof.
-/
import L4Factoidal.Unified.SparqlAdequacy
import L4Factoidal.SPARQL.Query

namespace L4Factoidal.SPARQL.BgpDomain
open L4Factoidal.RDF
open L4Factoidal.Unified (bgpVars tpVars patternSubjectVars patternTermVars)

/-! ## The variables a solution binds -/

theorem tryBindSubject_dom {ps : PatternSubject} {s : Subject} {mu mu' : Binding}
    (h : tryBindSubject ps s mu = some mu') {v : VarName} {t : Term}
    (hv : mu'.lookup v = some t) : (mu.lookup v).isSome ∨ v ∈ patternSubjectVars ps := by
  cases ps with
  | iri i =>
    cases s <;> simp only [tryBindSubject] at h
    · split at h
      · cases h; simp [hv]
      · cases h
    · cases h
  | bnode b =>
    cases s <;> simp only [tryBindSubject] at h
    · cases h
    · split at h
      · cases h; simp [hv]
      · cases h
  | tripleTerm _ _ _ => simp [tryBindSubject] at h
  | var w =>
    simp only [tryBindSubject] at h
    cases hw : mu.lookup w with
    | some ex =>
      rw [hw] at h
      simp only at h
      by_cases hc : ex.eqb s.toTerm = true
      · rw [if_pos hc] at h; cases h; simp [hv]
      · rw [if_neg hc] at h; cases h
    | none =>
      rw [hw] at h
      cases h
      simp only [Binding.bind, Binding.lookup] at hv
      by_cases hwv : w = v
      · right; simp [patternSubjectVars, hwv]
      · rw [if_neg hwv] at hv; simp [hv]

theorem tryBindTerm_dom : ∀ {pt : PatternTerm} {t : Term} {mu mu' : Binding},
    tryBindTerm pt t mu = some mu' → ∀ {v : VarName} {u : Term},
      mu'.lookup v = some u → (mu.lookup v).isSome ∨ v ∈ patternTermVars pt := by
  intro pt
  induction pt with
  | iri i =>
    intro t mu mu' h v u hv
    cases t <;> simp only [tryBindTerm] at h
    case iri i' =>
      split at h
      · cases h; simp [hv]
      · cases h
    all_goals cases h
  | bnode b =>
    intro t mu mu' h v u hv
    cases t <;> simp only [tryBindTerm] at h
    case bnode b' =>
      split at h
      · cases h; simp [hv]
      · cases h
    all_goals cases h
  | literal l =>
    intro t mu mu' h v u hv
    cases t <;> simp only [tryBindTerm] at h
    case literal l' =>
      split at h
      · cases h; simp [hv]
      · cases h
    all_goals cases h
  | var w =>
    intro t mu mu' h v u hv
    simp only [tryBindTerm] at h
    cases hw : mu.lookup w with
    | some ex =>
      rw [hw] at h
      simp only at h
      by_cases hc : ex.eqb t = true
      · rw [if_pos hc] at h; cases h; simp [hv]
      · rw [if_neg hc] at h; cases h
    | none =>
      rw [hw] at h
      cases h
      simp only [Binding.bind, Binding.lookup] at hv
      by_cases hwv : w = v
      · right; simp [patternTermVars, hwv]
      · rw [if_neg hwv] at hv; simp [hv]
  | tripleTerm ps pp po ihs ihp iho =>
    intro t mu mu' h v u hv
    cases t <;> simp only [tryBindTerm] at h
    case tripleTerm s p o =>
      cases h1 : tryBindTerm ps s.toTerm mu with
      | none => rw [h1] at h; cases h
      | some mu1 =>
        rw [h1] at h
        simp only at h
        cases h2 : tryBindTerm pp (.iri p) mu1 with
        | none => rw [h2] at h; cases h
        | some mu2 =>
          rw [h2] at h
          simp only at h
          rcases iho h hv with h3 | h3
          · obtain ⟨u2, hu2⟩ := Option.isSome_iff_exists.mp h3
            rcases ihp h2 hu2 with h4 | h4
            · obtain ⟨u1, hu1⟩ := Option.isSome_iff_exists.mp h4
              rcases ihs h1 hu1 with h5 | h5
              · exact Or.inl h5
              · right; simp [patternTermVars, h5]
            · right; simp [patternTermVars, h4]
          · right; simp [patternTermVars, h3]
    all_goals cases h

theorem tpMatch_dom {tp : TriplePattern} {t : Triple} {mu mu' : Binding}
    (h : tpMatch tp t mu = some mu') {v : VarName} {u : Term}
    (hv : mu'.lookup v = some u) : (mu.lookup v).isSome ∨ v ∈ tpVars tp := by
  simp only [tpMatch] at h
  cases h1 : tryBindSubject tp.s t.s mu with
  | none => rw [h1] at h; cases h
  | some mu1 =>
    rw [h1] at h
    simp only at h
    cases h2 : tryBindTerm tp.p (.iri t.p) mu1 with
    | none => rw [h2] at h; cases h
    | some mu2 =>
      rw [h2] at h
      simp only at h
      rcases tryBindTerm_dom h hv with h3 | h3
      · obtain ⟨u2, hu2⟩ := Option.isSome_iff_exists.mp h3
        rcases tryBindTerm_dom h2 hu2 with h4 | h4
        · obtain ⟨u1, hu1⟩ := Option.isSome_iff_exists.mp h4
          rcases tryBindSubject_dom h1 hu1 with h5 | h5
          · exact Or.inl h5
          · right; simp [tpVars, h5]
        · right; simp [tpVars, h4]
      · right; simp [tpVars, h3]

/-- Domain containment.
Says: each result binding comes from the seed or a pattern variable.
Does not say: all pattern variables are bound on every syntactic input. -/
theorem evalBgpFrom_dom (g : Graph) : ∀ (b : Bgp) {sigma nu : Binding},
    nu ∈ evalBgpFrom g b sigma → ∀ {v : VarName} {u : Term}, nu.lookup v = some u →
      (sigma.lookup v).isSome ∨ v ∈ bgpVars b
  | [], sigma, nu, h, v, u, hv => by
    simp only [evalBgpFrom, List.mem_singleton] at h
    subst h; simp [hv]
  | tp :: rest, sigma, nu, h, v, u, hv => by
    simp only [evalBgpFrom, List.mem_flatMap] at h
    obtain ⟨mu1, hmu1, hrest⟩ := h
    simp only [evalTP, List.mem_filterMap] at hmu1
    obtain ⟨t, _, hm⟩ := hmu1
    rcases evalBgpFrom_dom g rest hrest hv with h1 | h1
    · obtain ⟨u1, hu1⟩ := Option.isSome_iff_exists.mp h1
      rcases tpMatch_dom hm hu1 with h2 | h2
      · exact Or.inl h2
      · right; simp [bgpVars, List.flatMap_cons, h2]
    · right
      simp only [bgpVars, List.flatMap_cons, List.mem_append] at h1 ⊢
      exact Or.inr h1

#print axioms tryBindSubject_dom
#print axioms tryBindTerm_dom
#print axioms tpMatch_dom
#print axioms evalBgpFrom_dom
end L4Factoidal.SPARQL.BgpDomain

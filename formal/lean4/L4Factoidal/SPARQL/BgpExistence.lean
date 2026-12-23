/-
SPARQL 1.1 Query Language §18.3.1, Recommendation 21 March 2013.
https://www.w3.org/TR/2013/REC-sparql11-query-20130321/#BGPsparql

For finite pattern sets and finite scoping graphs the multiset of
solutions exists. Upper bounds may contain duplicates or irrelevant
members. Only distinct witnesses to the pattern contribute to a sum.
-/
import L4Factoidal.SPARQL.BgpSemantics
import L4Factoidal.SPARQL.BgpRange
import L4Factoidal.SPARQL.JoinExistence

namespace L4Factoidal.SPARQL.BgpSpec.Semantics
open L4Factoidal.RDF BagSpec

/-- There are only finitely many partial functions with given finite
bounds on their domain and range. -/
private theorem finite_functions (names : List String) (terms : List Term) :
    ∃ ms : List Mapping, ∀ f : String → Option Term,
      (∀ v t, f v = some t → v ∈ names ∧ t ∈ terms) → ∃ m ∈ ms, m.value = f := by
  induction names with
  | nil =>
    let empty : Mapping := ⟨fun _ => none,[],by simp⟩
    refine ⟨[empty],fun f bound => ⟨empty,List.mem_singleton_self _,?_⟩⟩
    funext v
    cases h : f v with
    | none => rfl
    | some t => exact (List.not_mem_nil (bound v t h).1).elim
  | cons x xs ih =>
    obtain ⟨ms,all⟩ := ih
    let extend (a : Option Term) (m : Mapping) : Mapping :=
      { value := fun v => if v = x then a else m.value v
        finite := by
          obtain ⟨vs,h⟩ := m.finite
          refine ⟨x :: vs,fun v hv => ?_⟩
          by_cases eq : v = x
          · exact List.mem_cons.mpr (.inl eq)
          · rw [if_neg eq] at hv
            exact List.mem_cons.mpr (.inr (h v hv)) }
    let options := none :: terms.map some
    refine ⟨options.flatMap (fun a => ms.map (extend a)),fun f bound => ?_⟩
    let rest := fun v => if v = x then none else f v
    have small (v t) (h : rest v = some t) : v ∈ xs ∧ t ∈ terms := by
      by_cases eq : v = x
      · simp [rest,eq] at h
      · obtain ⟨mem,ht⟩ := bound v t (by simpa [rest,eq] using h)
        exact ⟨(List.mem_cons.mp mem).resolve_left eq,ht⟩
    obtain ⟨m,hm,eq⟩ := all rest small
    have opt : f x ∈ options := by
      cases h : f x with
      | none => exact List.mem_cons_self
      | some t => exact List.mem_cons.mpr (.inr (List.mem_map_of_mem (bound x t h).2))
    refine ⟨extend (f x) m, List.mem_flatMap.mpr ⟨f x,opt,List.mem_map_of_mem hm⟩,?_⟩
    funext v
    by_cases e : v = x <;> simp [extend,eq,rest,e]

/-- The same bound may be used independently on the two sets of
names. Variables and blank nodes with equal spellings still receive
independent assignments. -/
private def names (p : Pattern) : List String :=
  let slot : Slot → List String
    | .var v | .blank v => [v]
    | _ => []
  slot p.s ++ (match p.p with | .inl _ => [] | .inr v => [v]) ++ slot p.o

private theorem names_var {p : Pattern} {v : String} (h : p.usesVar v) : v ∈ names p := by
  rcases h with h|h|h <;> simp [names,h]

private theorem names_blank {p : Pattern} {v : BNodeId} (h : p.usesBlank v) : v ∈ names p := by
  rcases h with h|h <;> simp [names,h]

/-- A finite pattern and finite scoping graph suffice for existence.
The bounds need not be exact. Neither bound affects the multiplicity
of any solution, by `Answers.unique`. -/
theorem Answers.exists_result {ps : PatternSet} {g : GraphDen}
    (hp : ∃ xs : List Pattern, ∀ p ∈ ps, p ∈ xs)
    (hg : ∃ ys : List Triple, ∀ t ∈ g, t ∈ ys) :
    ∃ a, Answers ps g a := by
  obtain ⟨xs,psub⟩ := hp
  obtain ⟨ys,gsub⟩ := hg
  let terms := ys.flatMap (fun q => [q.s.toTerm,Term.iri q.p,q.o])
  have term_bound {t : Term}
      (ht : ∃ q ∈ g, t = q.s.toTerm ∨ t = .iri q.p ∨ t = q.o) : t ∈ terms := by
    obtain ⟨q,hq,atPos⟩ := ht
    exact List.mem_flatMap.mpr ⟨q,gsub q hq,by simpa using atPos⟩
  obtain ⟨ms,all⟩ := finite_functions (xs.flatMap names) terms
  have sums (μ : Mapping) : ∃ n, SumOver (Witness ps g μ) (fun _ => 1) n := by
    refine SumOver.exists_sum _ ⟨ms.map Mapping.value,fun σ h => ?_⟩
    apply List.mem_map.mpr
    apply all σ
    intro b t eq
    obtain ⟨p,hp,used⟩ := (h.2.1 b).mp (by simp [eq])
    exact ⟨List.mem_flatMap.mpr ⟨p,psub p hp,names_blank used⟩,term_bound (h.blank_occurs eq)⟩
  obtain ⟨card,spec⟩ := Classical.axiomOfChoice sums
  refine ⟨⟨card,ms,?_⟩,spec⟩
  intro μ pos
  obtain ⟨σ,h⟩ := ((spec μ).pos_iff fun _ _ => Nat.zero_lt_one).mp pos
  have bound (v t) (eq : μ.value v = some t) : v ∈ xs.flatMap names ∧ t ∈ terms := by
    obtain ⟨p,hp,used⟩ := (h.1 v).mp (by simp [eq])
    exact ⟨List.mem_flatMap.mpr ⟨p,psub p hp,names_var used⟩,term_bound (h.var_occurs eq)⟩
  obtain ⟨m,hm,eq⟩ := all μ.value bound
  exact (Mapping.ext (x := m) (y := μ) (congrFun eq)) ▸ hm

#print axioms Answers.exists_result
end L4Factoidal.SPARQL.BgpSpec.Semantics

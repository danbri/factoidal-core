/-
SPARQL 1.1 Query §§18.1.6, 18.3.1. Two distinct instance mappings
can give the same visible solution, even if the variable and the blank
label have identical spellings. Repeating a triple or a triple pattern
does not contribute a further witness.
https://www.w3.org/TR/2013/REC-sparql11-query-20130321/#BGPsparql
-/
import L4Factoidal.SPARQL.BgpExistence
import L4Factoidal.SPARQL.BgpProjection

namespace L4Factoidal.SPARQL.BgpSpec.MultiplicityTests
open L4Factoidal.RDF BagSpec Semantics

private def a : WfIri := ⟨"urn:a",rfl⟩
private def b : WfIri := ⟨"urn:b",rfl⟩
private def rel : WfIri := ⟨"urn:p",rfl⟩
private def obj : WfIri := ⟨"urn:o",rfl⟩
private def edge (s : WfIri) : Triple := ⟨.iri s,rel,.iri obj⟩
private def graph : GraphDen := .ofList [edge a,edge b]
private def hidden : Pattern := ⟨.blank "x",.inl rel,.var "x"⟩
private def visible : Pattern := ⟨.var "s",.inl rel,.var "x"⟩

private def one (s : WfIri) : Assignment :=
  fun n => if n = "x" then some (.iri s) else none

private def row : Mapping := ⟨one obj,["x"],by
  intro v bound
  by_cases eq : v = "x"
  · simp [eq]
  · simp [one,eq] at bound⟩

private theorem witness_iff (σ : Assignment) :
    Witness (.ofList [hidden]) graph row σ ↔ σ = one a ∨ σ = one b := by
  constructor
  · intro h
    have single (i : WfIri) (here : σ "x" = some (.iri i)) : σ = one i := by
      funext v
      by_cases same : v = "x"
      · simp [one,same,here]
      · have absent := h.2.1 v
        simp [hidden,Pattern.usesBlank,Ne.symm same] at absent
        simp [absent,one,same]
    obtain ⟨q,hq,hs,_⟩ := h.2.2 hidden (by simp)
    simp [graph] at hq
    rcases hq with rfl | rfl
    · exact .inl (single a hs)
    · exact .inr (single b hs)
  · rintro (rfl | rfl) <;>
      simp [Witness,Pattern.usesVar,Pattern.usesBlank,hidden,graph,row,
        one,Instance,denote,edge,Subject.toTerm] <;> exact fun _ => eq_comm

private theorem distinct (h : one a = one b) : False := by
  have eq : (some (Term.iri a)) = some (.iri b) := congrFun h "x"
  exact (show a ≠ b by decide +kernel) (Term.iri.inj (Option.some.inj eq))

theorem two (r : Bag) (h : Answers (.ofList [hidden]) graph r) :
    r.card row = 2 := by
  apply (h row).unique
  exact ⟨[one a,one b],by simp [show one a ≠ one b from distinct],
    fun σ => by simp [witness_iff], rfl⟩

theorem duplicated :
    ∃ r, Answers (.ofList [hidden,hidden])
      (.ofList [edge a,edge a,edge b]) r ∧ r.card row = 2 := by
  rw [PatternSet.ofList_duplicate,GraphDen.ofList_duplicate]
  obtain ⟨r,h⟩ := Answers.exists_result (ps := .ofList [hidden]) (g := graph)
    ⟨[hidden],fun _ mem => mem⟩ ⟨[edge a,edge b],fun _ mem => mem⟩
  exact ⟨r,h,two r h⟩

private def both (s : WfIri) : Mapping where
  value v := if v = "s" then some (.iri s) else one obj v
  finite := by
    refine ⟨["s","x"],fun v h => ?_⟩
    by_cases eq : v = "s"
    · simp [eq]
    · simp [one,eq] at h
      simp [h]

private theorem once {r : Bag} (h : Answers (.ofList [visible]) graph r)
    (s : WfIri) (mem : edge s ∈ graph) : r.card (both s) = 1 := by
  apply (h (both s)).unique
  refine ⟨[fun _ => none],by simp,fun σ => ?_,rfl⟩
  rw [List.mem_singleton]
  constructor
  · rintro rfl
    refine ⟨?_,?_,?_⟩
    · intro v
      by_cases eq : v = "s"
      · simp [eq,both,visible,Pattern.usesVar]
      · simp [both,eq,Ne.symm eq,one,visible,Pattern.usesVar]
        exact eq_comm
    · simp [visible,Pattern.usesBlank]
    · intro p hp
      obtain rfl : p = visible := by simpa using hp
      exact ⟨edge s,mem,rfl,rfl,rfl⟩
  · intro w
    funext n
    have absent := w.2.1 n
    simpa [visible,Pattern.usesBlank] using absent

/-- Replacing the blank label by a fresh variable gives two distinct
visible mappings. Each has just the empty RDF instance mapping. -/
theorem separate (r : Bag) (h : Answers (.ofList [visible]) graph r) :
    both a ≠ both b ∧ r.card (both a) = 1 ∧ r.card (both b) = 1 := by
  refine ⟨?_,once h a (by simp [graph]),once h b (by simp [graph])⟩
  intro eq
  have bad : some (Term.iri a) = some (.iri b) := congrArg (fun m => Mapping.value m "s") eq
  exact (show a ≠ b by decide +kernel) (Term.iri.inj (Option.some.inj bad))

/-- With the fresh variables still visible, each row has multiplicity
one. Hiding those variables gives two copies of the original row. -/
theorem projected :
    ∃ f r, Answers (Replacement.translate f (.ofList [hidden])) graph r ∧
      (∀ m, 0 < r.card m → r.card m = 1) ∧
      SumOver (fun m => 0 < r.card m ∧ Replacement.Projects f m row) r.card 2 := by
  obtain ⟨f,_,_,all⟩ := Replacement.exists_fresh (fun v => v = "x")
    ⟨["x"],fun v h => List.mem_singleton.mpr h⟩
  let ps := PatternSet.ofList [hidden]
  have fresh : Replacement.Fresh f ps := by
    apply all
    simp [ps,hidden,Pattern.usesVar,eq_comm]
  have hp : ∃ xs : List Pattern, ∀ p ∈ ps, p ∈ xs := ⟨[hidden],fun _ h => h⟩
  have hg : ∃ ys : List Triple, ∀ t ∈ graph, t ∈ ys := ⟨[edge a,edge b],fun _ h => h⟩
  obtain ⟨v,old⟩ := Answers.exists_result hp hg
  obtain ⟨r,draft⟩ := Answers.exists_result (Replacement.finite f hp) hg
  refine ⟨f,r,draft,?_,?_⟩
  · intro m pos
    rcases draft.blank_free (Replacement.blank_free f ps) m with h | h
    · exact h.2
    · exact (Nat.ne_of_gt pos h.2).elim
  · rw [← two v old]
    exact Replacement.projection fresh hp old draft row

#print axioms projected
#print axioms separate
#print axioms two
#print axioms duplicated
end L4Factoidal.SPARQL.BgpSpec.MultiplicityTests

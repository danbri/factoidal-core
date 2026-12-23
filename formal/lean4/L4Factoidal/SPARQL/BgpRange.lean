/-
SPARQL 1.1 Query Language §§18.3.1–18.3.2, 21 March 2013.
https://www.w3.org/TR/2013/REC-sparql11-query-20130321/#BGPsparql

Range of the solution mapping and RDF instance mapping for a basic
graph pattern. Only membership in the scoping graph is needed.
-/
import L4Factoidal.SPARQL.BgpSemantics
import L4Factoidal.SPARQL.JoinExistence

namespace L4Factoidal.SPARQL.BgpSpec.Semantics
open L4Factoidal.RDF BagSpec

variable {ps : PatternSet} {g : GraphDen} {μ : Mapping} {σ : Assignment}

/-- Each bound variable occurs at a position of some pattern, and its
value is the term at that position in a matching graph triple. -/
theorem Witness.var_occurs (h : Witness ps g μ σ) {v : String} {t : Term}
    (eq : μ.value v = some t) :
    ∃ q ∈ g, t = q.s.toTerm ∨ t = .iri q.p ∨ t = q.o := by
  obtain ⟨p,hp,used⟩ := (h.1 v).mp (by simp [eq])
  obtain ⟨q,hq,hs,hr,ho⟩ := h.2.2 p hp
  refine ⟨q,hq,?_⟩
  rcases used with s | r | o
  · rw [s] at hs
    exact .inl (Option.some.inj (eq.symm.trans hs))
  · rw [r] at hr
    exact .inr (.inl (Option.some.inj (eq.symm.trans hr)))
  · rw [o] at ho
    exact .inr (.inr (Option.some.inj (eq.symm.trans ho)))

/-- Pattern blank nodes can occur only in subject or object position. -/
theorem Witness.blank_occurs (h : Witness ps g μ σ) {v : BNodeId} {t : Term}
    (eq : σ v = some t) :
    ∃ q ∈ g, t = q.s.toTerm ∨ t = .iri q.p ∨ t = q.o := by
  obtain ⟨p,hp,used⟩ := (h.2.1 v).mp (by simp [eq])
  obtain ⟨q,hq,hs,_,ho⟩ := h.2.2 p hp
  refine ⟨q,hq,?_⟩
  rcases used with s | o
  · rw [s] at hs
    exact .inl (Option.some.inj (eq.symm.trans hs))
  · rw [o] at ho
    exact .inr (.inr (Option.some.inj (eq.symm.trans ho)))

/-- A visible mapping occurs exactly when some assignment witnesses it. -/
theorem Answers.card_pos_iff {a : Bag} (h : Answers ps g a) (m : Mapping) :
    0 < a.card m ↔ ∃ σ, Witness ps g m σ :=
  (h m).pos_iff fun _ _ => Nat.zero_lt_one

/-- SPARQL 1.2 §18.4.1 (22 December 2026 draft). After replacing
the query blank nodes, the only possible RDF instance assignment is
empty. Every extended solution occurs exactly once. -/
theorem Answers.blank_free {a : Bag} (h : Answers ps g a)
    (free : ∀ b, ¬ ∃ p ∈ ps, p.usesBlank b) (m : Mapping) :
    (Witness ps g m (fun _ => none) ∧ a.card m = 1) ∨
    (¬ Witness ps g m (fun _ => none) ∧ a.card m = 0) := by
  have empty {s : Assignment} (w : Witness ps g m s) : s = fun _ => none := by
    funext b
    cases e : s b with
    | none => rfl
    | some _ => exact (free b ((w.2.1 b).mp (by simp [e]))).elim
  by_cases yes : Witness ps g m (fun _ => none)
  · left
    refine ⟨yes,(h m).unique ⟨[fun _ => none],by simp,?_,rfl⟩⟩
    intro s
    rw [List.mem_singleton]
    exact ⟨fun eq => eq.symm ▸ yes,fun w => empty w⟩
  · right
    refine ⟨yes,Nat.eq_zero_of_not_pos fun pos => ?_⟩
    obtain ⟨s,w⟩ := (h.card_pos_iff m).mp pos
    exact yes (empty w ▸ w)

#print axioms Answers.blank_free
#print axioms Witness.var_occurs
#print axioms Witness.blank_occurs
#print axioms Answers.card_pos_iff
end L4Factoidal.SPARQL.BgpSpec.Semantics

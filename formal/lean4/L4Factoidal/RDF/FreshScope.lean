/-
RDF Concepts §3.4 and SPARQL 1.1 Query §18.3.2. A finite set of
reserved blank nodes leaves room for a disjoint copy of any scope.
https://www.w3.org/TR/2014/REC-rdf11-concepts-20140225/#section-blank-nodes
https://www.w3.org/TR/2013/REC-sparql11-query-20130321/#BGPsparqlBNodes
-/
import L4Factoidal.RDF.AssignmentAgreement

namespace L4Factoidal.RDF

/-- A finite graph has only finitely many blank nodes, including
those inside nested triple terms. Repetitions in the bound are harmless. -/
theorem GraphDen.mentions_finite {g : GraphDen}
    (bound : ∃ ts : List Triple, ∀ t ∈ g, t ∈ ts) :
    ∃ xs : List BNodeId, ∀ b, g.Mentions b → b ∈ xs := by
  obtain ⟨ts,contains⟩ := bound
  refine ⟨ts.flatMap tripleBnodes,?_⟩
  rintro b ⟨t,ht,hb⟩
  exact List.mem_flatMap.mpr ⟨t,contains t ht,hb⟩

private theorem longer (xs : List BNodeId) :
    ∃ s : String, ∀ t ∈ xs, t.length < s.length := by
  induction xs with
  | nil => exact ⟨"",by simp⟩
  | cons x xs ih =>
    obtain ⟨s,hs⟩ := ih
    refine ⟨(x ++ s).push 'z',?_⟩
    intro t ht
    rw [String.length_push,String.length_append]
    rcases List.mem_cons.mp ht with rfl | h
    · omega
    · have := hs t h
      omega

/-- An injective renaming can avoid every reserved node. No specific
spelling of a fresh identifier is observable in the conclusion. -/
theorem exists_fresh_bnodes (reserved : BNodeId → Prop)
    (bound : ∃ xs : List BNodeId, ∀ b, reserved b → b ∈ xs) :
    ∃ f : BNodeId → BNodeId, (∀ x y, f x = f y → x = y) ∧ ∀ x, ¬ reserved (f x) := by
  obtain ⟨xs,contains⟩ := bound
  obtain ⟨s,hs⟩ := longer xs
  refine ⟨fun x => s ++ x,fun _ _ => (String.append_right_inj s).mp,?_⟩
  intro x hx
  have short := hs (s ++ x) (contains _ hx)
  rw [String.length_append] at short
  omega

#print axioms GraphDen.mentions_finite
#print axioms exists_fresh_bnodes
end L4Factoidal.RDF

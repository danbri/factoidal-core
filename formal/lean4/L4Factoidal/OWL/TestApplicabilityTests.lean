import L4Factoidal.OWL.TestApplicabilityCheck

namespace L4Factoidal.OWL.Conformance.TestMetadata.Tests

private def orphan : Records Nat :=
  ⟨[0], [], [(0,.direct), (0,.rdfBased)], [], []⟩

/-- A missing named alternative refutes the editorial condition. An
interpretation can still supply one witness for both existential clauses. -/
theorem orphan_example :
    ¬ orphan.assertions.ProvidesAlternatives ∧
    ∃ m, orphan.assertions.Realises (fun x => (x,false)) m ∧
      ∃ y, y ≠ (0,false) ∧ m.applies y .direct ∧ m.applies y .rdfBased := by
  obtain ⟨m,h⟩ := orphan.extension_iff.mp (by decide)
  have t : orphan.assertions.test 0 := by simp [orphan,Records.assertions]
  have n : ∀ s, orphan.assertions.negative 0 s := by
    intro s
    cases s <;> simp [orphan,Records.assertions]
  obtain ⟨y,_,ne,d,r⟩ := h.laws.same_partner (h.test t) (h.no (n .direct)) (h.no (n .rdfBased))
  exact ⟨fun provided => Bool.false_ne_true (orphan.provided_iff.mpr provided),m,h,y,ne,d,r⟩

private def pair : Records Nat :=
  ⟨[0,1], [(0,.direct),(1,.rdfBased)], [(1,.direct),(0,.rdfBased)],
    [(0,1)], [(0,.approved),(1,.proposed)]⟩

#guard pair.compatible && pair.provided
#guard pair.marked && orphan.marked
#guard !({pair with yes := []} : Records Nat).marked
#guard !({pair with no := (0,.direct) :: pair.no} : Records Nat).marked
#guard pair.supplied 1 .direct
#guard !pair.supplied 1 .rdfBased
#guard ({pair with links := [(1,0),(0,1),(0,1)]} : Records Nat).compatible
#guard ({pair with links := [(1,0),(0,1),(0,1)]} : Records Nat).provided
#guard ({pair with statuses := [(0,.approved),(0,.approved)]} : Records Nat).compatible
#guard !({pair with statuses := [(0,.approved),(0,.extracredit)]} : Records Nat).compatible
#guard !({pair with links := [(0,1),(2,0)]} : Records Nat).compatible
#guard !({pair with links := [(0,0)]} : Records Nat).compatible
#guard !({pair with yes := [(0,.rdfBased)]} : Records Nat).compatible
#guard !({pair with yes := [], no := [(0,.direct),(1,.direct)]} : Records Nat).compatible
#guard !({pair with yes := []} : Records Nat).provided
#guard ({pair with yes := []} : Records Nat).compatible
#guard !({pair with tests := [0]} : Records Nat).provided

example : Status.extracredit.wgApproved ∧ Status.extracredit ≠ .approved :=
  ⟨Or.inr rfl, by decide⟩

#print axioms orphan_example
end L4Factoidal.OWL.Conformance.TestMetadata.Tests

/-
Local consequences of OWL 2 RDF-Based cardinalities, Tables 5.6,
5.8 and 5.12. The bound on the common superproperty must hold
at the source. Each edge also needs its own activation condition.
-/
import L4Factoidal.OWL.RdfBased.LimitIndex
import L4Factoidal.OWL.RdfBased.CardinalityConflict
import L4Factoidal.OWL.RdfBased.EdgeClauses

namespace L4Factoidal.OWL.RdfBased.LimitEdges
open L4Factoidal.RDF RL RestrictionIndex ClauseCheck EdgeClauses LimitIndex

private def guarded (w : Path) (k : Limit) (cs : Clauses) : Clauses :=
  cs.map fun c => ((w,k.node,true),!k.positive) :: c

/-- At a common source both selected steps must reach the same
resource. Propagate the second step's filler and all consequences
of its edge to the first step's target. -/
private def siblings (xs : List Triple) (w : Path) (r : Step) (k : Limit) : Clauses :=
  (steps xs).flatMap fun s =>
    if s ≠ r ∧ sub xs s.role k.role = true then
      whenActive w s (target xs w (r::w) s)
    else []

/-- An inverse of the incoming edge already provides a successor
under the limited property. Identify the new target with the parent. -/
private def parent (xs : List Triple) (r : Step) (k : Limit) : Path → Clauses
  | [] => []
  | s::tail =>
    if s ∈ steps xs ∧ inverse xs s.role k.role = true then
      whenActive tail s (target xs (s::tail) tail r)
    else []

def branchWith (xs : List Triple) (ks : List Limit) (w : Path) (r : Step) : Clauses :=
  branch xs w r ++ ks.flatMap fun k =>
    if sub xs r.role k.role then
      whenActive w r (guarded w k (siblings xs w r k ++ parent xs r k w))
    else []

variable {xs : List Triple} {i : RDF.Interp} {p : Parameters i}
    {a : BnodeAssignment i.idom} {x : i.idom} {w : Path} {r : Step} {k : Limit}
    (h : SemanticTables i p) (holds : GraphDen.HoldsAll i a (.ofList xs))

private theorem guarded_sound {cs : Clauses} (ok : Sound i a k)
    (sat : (¬ Direct.AtLeast 2 (i.iext (denotTerm i a k.role) (atPath i a x w))) →
      ∀ c ∈ cs, TrueAt (valuation i a x) c) :
    ∀ c ∈ guarded w k cs, TrueAt (valuation i a x) c := by
  intro c hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  rw [ClauseMap.true_cons]
  by_cases hit : icext i (atPath i a x w) (denotTerm i a k.node) ↔ k.positive = true
  · exact .inr (sat (ok _ hit) d hd)
  left
  change icext i (atPath i a x w) (denotTerm i a k.node) ↔ (!k.positive) = true
  cases e : k.positive <;> simp [e] at hit ⊢ <;> exact hit

include h holds

private theorem parent_sound (mem : r ∈ steps xs) (act : Active i a x w r)
    (inc : sub xs r.role k.role = true)
    (small : ¬ Direct.AtLeast 2 (i.iext (denotTerm i a k.role) (atPath i a x w))) :
    ∀ c ∈ parent xs r k w, TrueAt (valuation i a x) c := by
  cases w with
  | nil => simp [parent]
  | cons s tail =>
    rw [parent]
    split
    · rename_i prior
      apply whenActive_sound
      intro active
      have back := inverse_sound h holds prior.2 (witness h holds prior.1 active).1
      exact target_sound h holds mem act (CardinalityConflict.common_target h
        (sub_sound holds inc) (.inl rfl) small (witness h holds mem act).1 back)
    · simp

theorem branchWith_sound {ks : List Limit} (good : ∀ l ∈ ks, Sound i a l)
    (mem : r ∈ steps xs) :
    ∀ c ∈ branchWith xs ks w r, TrueAt (valuation i a x) c := by
  intro c hc
  rcases List.mem_append.mp hc with base | extra
  · exact branch_sound h holds mem c base
  obtain ⟨l,hl,hit⟩ := List.mem_flatMap.mp extra
  split at hit
  · rename_i inc
    refine whenActive_sound (fun active => guarded_sound (good l hl) ?_) c hit
    intro small d hd
    rcases List.mem_append.mp hd with sib | prev
    · obtain ⟨s,hs,part⟩ := List.mem_flatMap.mp sib
      split at part
      · rename_i cond
        refine whenActive_sound (fun other => target_sound h holds hs other ?_) d part
        exact CardinalityConflict.common_target h (sub_sound holds cond.2)
          (sub_sound holds inc) small (witness h holds hs other).1 (witness h holds mem active).1
      contradiction
    · exact parent_sound h holds mem active inc small d prev
  contradiction

#print axioms guarded_sound
#print axioms branchWith_sound
end L4Factoidal.OWL.RdfBased.LimitEdges

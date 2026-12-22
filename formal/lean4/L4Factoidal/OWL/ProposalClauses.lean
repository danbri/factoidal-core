/-
Bounded search for an assignment to propositional clauses. An internal
utility for proposing OWL interpretations. No answer from this search
is evidence of inconsistency or entailment.
-/
import Std.Data.HashMap.Basic

namespace L4Factoidal.OWL.Finite.Proposal

/-- Signed literals. Variable 1 is pinned to true in the initial clauses. -/
abbrev Lit := Int
abbrev Clauses := List (List Lit)
abbrev Assignment := Array (Option Bool)

private def assign (a : Assignment) (l : Lit) : Assignment :=
  a.setIfInBounds l.natAbs (some (l > 0))

private def reduceClause (a : Assignment) (ls : List Lit) : Option (List Lit) := do
  let mut openLits := []
  for l in ls do
    match a[l.natAbs]?.join with
    | none => openLits := l :: openLits
    | some b => if b == (l > 0) then return ← none
  return openLits.reverse

/-- Discard satisfied clauses and propagate any unit found. A subsequent
pass may need to revisit clauses earlier in the list. -/
private def propagate (cs : Clauses) (a : Assignment) :
    Option (Clauses × Assignment × Bool) := do
  let mut a := a
  let mut pending := []
  let mut changed := false
  for clause in cs do
    match reduceClause a clause with
    | none => continue
    | some [] => failure
    | some [l] =>
      a := assign a l
      changed := true
    | some ls => pending := ls :: pending
  return (pending.reverse, a, changed)

private def branch (ls : List Lit) (cs : Clauses) : Lit :=
  let shortest := cs.foldl (fun best c => if c.length < best.length then c else best) ls
  shortest.headD 1

/-- A single budget covers propagation passes and both sides of each
split. Dropping unfinished branches can only lose a proposal. -/
def findAssignment (steps vars : Nat) (cs : Clauses) : Option Assignment := Id.run do
  let mut stack := [(cs, Array.replicate vars (none : Option Bool))]
  for _ in [:steps] do
    let (clauses,a) :: rest := stack | return none
    stack := rest
    match propagate clauses a with
    | none => continue
    | some ([],a,_) => return some a
    | some (ls :: tail,a,changed) =>
      let pending := ls :: tail
      if changed then stack := (pending,a) :: rest
      else
        let l := branch ls tail
        stack := (pending,assign a l) :: (pending,assign a (-l)) :: rest
  return none

end L4Factoidal.OWL.Finite.Proposal

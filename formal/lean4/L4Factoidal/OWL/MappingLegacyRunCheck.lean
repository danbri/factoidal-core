/-
OWL 2 Mapping to RDF Graphs, second edition, §3.2.5, Table 18.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

Select and consume compatibility axioms on the residual graph.
The caller separately establishes exhaustion of Tables 16 and 17.
-/
import L4Factoidal.OWL.MappingAxioms
import L4Factoidal.OWL.MappingCompoundCheck
import L4Factoidal.OWL.MappingConsume

namespace L4Factoidal.OWL.Mapping.Match
open L4Factoidal.RDF Struct Struct.Structural

theorem images_nil : images axiomId [] = fun _ => False := by
  funext y
  simp [images, image, members]

theorem images_cons (b : Axiom) (bs : List Axiom) :
    images axiomId (b :: bs) = Axioms.insertId (axiomId b) (images axiomId bs) := by
  funext y
  simp [images, image, members, Axioms.insertId, or_and_right, exists_or, eq_comm]

private structure LegacyStep (a : Assignments) (xs : List Triple) where
  main : Triple
  body : Axiom
  side : List Triple
  rule : Axioms.Legacy a ⟨main, body⟩ (.ofList side)
  consumed : Remainder xs (.ofList (main :: side))

private def legacyAt (a : Assignments) (xs : List Triple) (t : Triple) :
    Option (LegacyStep a xs) := do
  let ⟨body, side⟩ ← legacy a xs t
  let consumed ← take xs (t :: side.val)
  return ⟨t, body, side.val, side.property, consumed⟩

private theorem LegacyStep.prepend {a xs} (s : LegacyStep a xs) {bs : List Axiom}
    (tail : Axioms.LegacyRun a (.ofList s.consumed.rest) (images axiomId bs)) :
    Axioms.LegacyRun a (.ofList xs) (images axiomId (s.body :: bs)) := by
  rw [images_cons]
  refine .step s.rule ?_ ?_
  · rw [← ofList_cons]
    exact s.consumed.present
  · rw [← ofList_cons, s.consumed.residual]
    exact tail

-- A successful step removes at least its main triple and all copies
-- of each side triple. The initial length suffices even with duplicates.
private def loop (a : Assignments) : (fuel : Nat) → (xs : List Triple) → xs.length ≤ fuel →
    Option {bs : List Axiom // Axioms.LegacyRun a (.ofList xs) (images axiomId bs)}
  | _, [], _ => some ⟨[], by
      have empty : GraphDen.ofList [] = ∅ := GraphDen.ext fun _ => by simp
      rw [empty, images_nil]
      exact .done⟩
  | 0, _ :: _, bound => nomatch bound
  | fuel + 1, t :: ts, bound => do
    let s ← (t :: ts).findSome? (legacyAt a (t :: ts))
    let bs ← loop a fuel s.consumed.rest
      (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le s.consumed.smaller bound))
    return ⟨s.body :: bs.val, s.prepend bs.property⟩

/-- Select the first available match at each step. Success certifies
a complete Table 18 run. Failure of this choice does not prove that
the graph admits no run. -/
def runLegacy (a : Assignments) (xs : List Triple) :
    Option {bs : List Axiom // Axioms.LegacyRun a (.ofList xs) (images axiomId bs)} :=
  loop a xs.length xs (Nat.le_refl _)

#print axioms images_nil
#print axioms images_cons
#print axioms runLegacy

end L4Factoidal.OWL.Mapping.Match

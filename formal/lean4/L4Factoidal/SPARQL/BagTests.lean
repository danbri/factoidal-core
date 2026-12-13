/-
SPARQL 1.1 Query §18.5 Join. Test cardinalities for conflicting variables,
different binding layouts, partial domains, and several decompositions of
a single result. A separate counterexample checks the representation premise.
-/
import L4Factoidal.SPARQL.BagComposition

namespace L4Factoidal.SPARQL.BagRefinement.Tests

open BagSpec
open AlgebraSpec (mult)
open L4Factoidal.RDF

private def x : Binding := [("x", .bnode "a")]
private def y : Binding := [("y", .bnode "b")]
private def xy : Binding := x ++ y
private def yx : Binding := y ++ x
private def conflict : Binding := [("x", .bnode "c")]

private def left : SolutionSeq := [x, x, []]
private def right : SolutionSeq := [xy, yx, xy, y, conflict]

private theorem left_ok : RowsOK left := by
  intro m h
  simp only [left, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> rfl

/-- The three distinct pairs contributing to xy are (x, xy), (x, y)
and (empty, xy). The two layouts xy and yx name the same mapping. -/
theorem eleven (result : Bag) (h : Join (bag left) (bag right) result) :
    result.card (mapping xy) = 2 * 3 + 2 * 1 + 1 * 3 := by
  rw [h.unique (join_spec left_ok right), card_mapping]
  decide

/-- A support-only implementation could return these three distinct
solutions and still give the wrong answer. -/
theorem rejects_lost_multiplicity :
    ¬ Join (bag left) (bag right) (bag [xy, y, conflict]) := by
  intro h
  have bad := eleven _ h
  rw [card_mapping] at bad
  exact absurd bad (by decide)

#guard mult xy (join left right) == 11
#guard mult yx (hashJoin left right) == 11
#guard mult conflict (hashJoin left right) == 1
#guard mult y (join left right) == 1
#guard mult [] (join left right) == 0
-- Non-empty hash key, with a conflicting group excluded.
#guard joinKeyVars [x, x] [xy, yx, xy, conflict] == ["x"]
#guard mult xy (hashJoin [x, x] [xy, yx, xy, conflict]) == 6
#guard mult [] (join [[], []] [[], [], []]) == 6

/-- The engine checks every key-value pair on the left. A second value
hidden by lookup can make the raw implementation reject a required pair.
Legal solution mappings assign one value per variable. -/
theorem repeated_key_counterexample :
    ¬ Join (bag [x ++ conflict]) (bag [x]) (bag (join [x ++ conflict] [x])) := by
  intro h
  have eq : mapping (x ++ conflict) = mapping x := by
    apply mapping_eq.mpr
    intro v
    simp [AlgebraSpec.sval, x, conflict, List.lookup]
    split <;> simp_all
  have same : bag [x ++ conflict] = bag [x] := by
    apply Bag.ext
    intro μ
    simp only [bag, List.map_cons, eq]
  rw [same] at h
  have ok : RowsOK [x] := by
    intro m hm
    rw [List.mem_singleton.mp hm]
    rfl
  have bad := bag_eq_iff.mp (h.unique (join_spec ok [x])) x
  exact absurd bad (by decide)

#print axioms eleven
#print axioms rejects_lost_multiplicity
#print axioms repeated_key_counterexample

end L4Factoidal.SPARQL.BagRefinement.Tests

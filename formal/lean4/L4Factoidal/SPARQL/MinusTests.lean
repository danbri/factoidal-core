/-
SPARQL 1.1 Query §18.5. A compatible mapping on the right removes a
left solution only when their domains overlap. All copies of any other
solution survive, including copies written in a different binding order.
-/
import L4Factoidal.SPARQL.MinusRefinement

namespace L4Factoidal.SPARQL.BagRefinement.MinusTests
open L4Factoidal.RDF BagSpec
open AlgebraSpec (mult)

private def x : Binding := [("x", .bnode "a")]
private def y : Binding := [("y", .bnode "b")]
private def z : Binding := [("z", .bnode "a")]
private def xy := x ++ y
private def yx := y ++ x
private def conflict : Binding := [("x", .bnode "a"), ("y", .bnode "c")]
private def left : SolutionSeq := [x,xy,yx,xy,y,[],[]]
private def right : SolutionSeq := [conflict,z,[],conflict]

private theorem ok : RowsOK left := by
  intro m h
  simp only [left, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem retained (r : Bag) (h : Minus (bag left) (bag right) r) :
    r.card (mapping x) = 0 ∧ r.card (mapping xy) = 3 ∧
    r.card (mapping y) = 1 ∧ r.card (mapping []) = 2 := by
  rw [h.unique (minus_spec ok right)]
  simp only [card_mapping]
  decide

theorem rejects_lost_copies : ¬ Minus (bag left) (bag right) (bag [xy,y,[]]) := by
  intro h
  have three := (retained _ h).2.1
  rw [card_mapping] at three
  exact absurd three (by decide)

-- A shared value on unrelated variables is insufficient. On the
-- other hand a subset of a mapping may exclude that whole mapping.
#guard minus [x,x] [z] == [x,x]
#guard minus [xy,yx] [y] == []
#guard hashMinus [xy,yx] [y] == []
#guard minus [x] [[("x",.literal (Literal.string "a"))]] == [x]
#guard minus left [[]] == left
#guard hashMinus left [] == left
#guard minus left left == [[],[]]
#guard hashMinus left left == [[],[]]
#guard minus left right == [xy,yx,xy,y,[],[]]
#guard mult xy (hashMinus left right) == 3
#guard mult yx (minus left right.reverse) == 3
#guard hashMinus left [conflict,z] == minus left right

-- Exercise the keyed path. The common x value does not override
-- a different y value where both sides bind y.
#guard joinKeyVars [x,xy,yx] [conflict,conflict] == ["x"]
#guard hashMinus [x,xy,yx] [conflict,conflict] == [xy,yx]
#guard hashMinus [x,xy,yx] [conflict,x] == []

/-- Why the left row condition matters. Lookup hides a second,
conflicting binding that the raw compatibility loop still visits. -/
theorem repeated_key :
    ¬ Minus (bag [x ++ [("x",.bnode "c")]]) (bag [x])
      (bag (minus [x ++ [("x",.bnode "c")]] [x])) := by
  intro h
  have eq : mapping (x ++ [("x",.bnode "c")]) = mapping x := by
    apply mapping_eq.mpr
    intro v
    simp [AlgebraSpec.sval, x, List.lookup]
    split <;> simp_all
  have same : bag [x ++ [("x",.bnode "c")]] = bag [x] := by
    apply Bag.ext
    intro μ
    simp only [bag, List.map_cons, eq]
  rw [same] at h
  have valid : RowsOK [x] := by
    intro m hm
    rw [List.mem_singleton.mp hm]
    rfl
  have bad := bag_eq_iff.mp (h.unique (minus_spec valid [x])) x
  exact absurd bad (by decide)

#print axioms retained
#print axioms rejects_lost_copies
#print axioms repeated_key
end L4Factoidal.SPARQL.BagRefinement.MinusTests

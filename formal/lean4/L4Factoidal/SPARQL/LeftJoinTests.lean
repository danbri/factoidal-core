/-
SPARQL 1.1 §18.5 and the 22 December 2026 SPARQL 1.2 draft.
Distinguish expression error, false, and lack of a compatible mapping.
The tests count mappings, including duplicates and different layouts.
-/
import L4Factoidal.SPARQL.LeftJoinRefinement
import L4Factoidal.SPARQL.Expr

namespace L4Factoidal.SPARQL.BagRefinement.LeftJoinTests
open BagSpec
open AlgebraSpec (mult)

private def x : Binding := [("x",.bnode "a")]
private def y : Binding := [("y",.bnode "b")]
private def z : Binding := [("y",.bnode "c")]
private def bad : Binding := [("x",.bnode "other")]
private def left : SolutionSeq := [x,x]
private def errors : Condition := fun _ => none

private theorem left_ok : RowsOK left := by
  intro m h
  simp only [left,List.mem_cons,List.not_mem_nil,or_false,or_self] at h
  subst m
  rfl

/-- Here the error can arise from an unbound variable in a comparison.
Choosing an EBV version alone cannot preserve this distinction across
the Boolean interface to OPTIONAL. -/
theorem missing_gt_zero (env : EvalEnv) (mu : Binding) (v : String)
    (absent : mu.lookup v = none) :
    ebvFor env.ebvVersion (Expr.evalIn env mu (.compare .gt (.var v) (.numericLit 0))) = none ∧
    ebvOrFalse (Expr.evalIn env mu (.compare .gt (.var v) (.numericLit 0))) = false := by
  simp only [Expr.evalIn,absent]
  cases env.ebvVersion <;> exact ⟨rfl,rfl⟩

/-- The 2013 Diff clause retains neither occurrence. The draft
retains both. Incompatible pairs alone would retain both in each. -/
theorem error_rows :
    LeftJoin .rec11 errors (bag left) (bag [y]) (bag []) ∧
    LeftJoin .wd12 errors (bag left) (bag [y]) (bag left) := by
  have first := leftJoinRec11_spec (f := errors) (test := fun _ => none)
    left_ok [y] (fun _ _ => rfl)
  have second := leftJoin_spec (f := errors) (cond := fun _ => false)
    left_ok [y] (fun _ => by simp [errors])
  exact ⟨first,second⟩

theorem hash_fails_rec11 :
    ¬ LeftJoin .rec11 errors (bag left) (bag [y])
      (bag (hashLeftJoin left [y] (fun _ => false))) := by
  rw [hashLeftJoin_eq_leftJoin]
  intro h
  have same := congrArg (fun r : Bag => r.card (mapping x)) (h.unique error_rows.1)
  simp only [card_mapping] at same
  exact absurd same (by decide +kernel)

private def acceptB (row : Binding) : Bool := List.lookup "y" row == some (.bnode "b")
private def withError (row : Binding) : Option Bool :=
  if acceptB row then some true else none

-- Two equivalent row layouts contribute three successful extensions
-- per occurrence of x. False or error elsewhere cannot add a fallback.
private def right : SolutionSeq := [x ++ y, y ++ x, x ++ y, x ++ z, bad]

#guard joinKeyVars left right == ["x"]
#guard mult (y ++ x) (hashLeftJoin left right acceptB) == 6
#guard mult x (hashLeftJoin left right acceptB) == 0
#guard mult (x ++ y) (leftJoinRec11 left right withError) == 6
#guard mult x (leftJoinRec11 left right withError) == 0
#guard leftJoinRec11 left [y,y] (fun _ => some false) == left
#guard leftJoinRec11 left [bad] (fun _ => none) == left
#guard leftJoinRec11 left [] (fun _ => none) == left
#guard leftJoinRec11 left [y,z] (fun row => if acceptB row then none else some false) == []
#guard hashLeftJoin left [y,z] (fun _ => false) == left
#guard hashLeftJoin left [y] (fun _ => false) == left
#guard leftJoinRec11 [[],[]] [[],[],[]] (fun _ => some true) == [[],[],[],[],[],[]]

/-- A true result for the same left mapping masks errors, so both
editions agree even though the outcome function is partial. -/
theorem mixed :
    LeftJoin .rec11 (fun m => if m.value "y" = some (.bnode "b") then some true else none)
      (bag left) (bag right) (bag (hashLeftJoin left right acceptB)) := by
  let f : Condition := fun m => if m.value "y" = some (.bnode "b") then some true else none
  have agree (t : Binding) : withError t = f (mapping t) := by
    simp [f,withError,acceptB,mapping,AlgebraSpec.sval]
  have recResult := leftJoinRec11_spec (f := f) (test := withError)
    left_ok right (fun t _ => agree t)
  rw [hashLeftJoin_eq_leftJoin]
  have eq : leftJoin left right acceptB = leftJoinRec11 left right withError := by
    decide +kernel
  rw [eq]
  exact recResult

#print axioms missing_gt_zero
#print axioms error_rows
#print axioms hash_fails_rec11
#print axioms mixed
end L4Factoidal.SPARQL.BagRefinement.LeftJoinTests

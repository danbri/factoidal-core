/-
SPARQL 1.1 Query Language, §§18.3 and 18.5, Minus (21 March 2013).
https://www.w3.org/TR/2013/REC-sparql11-query-20130321/#defn_algMinus

The reference and hash implementations preserve each surviving
mapping's full multiplicity, including copies written in different
binding orders. Right-hand solutions matter only through their support.
-/
import L4Factoidal.SPARQL.MinusSpec
import L4Factoidal.SPARQL.BagRefinement

namespace L4Factoidal.SPARQL.BagRefinement
open BagSpec AlgebraRefinement
open scoped Classical

private theorem bound_iff (x : Binding) (v : String) :
    (mapping x).value v ≠ none ↔ v ∈ AlgebraSpec.sdom x := by
  simp only [mapping, AlgebraSpec.sval, Option.ne_none_iff_isSome, List.lookup_isSome_iff,
    beq_iff_eq, AlgebraSpec.sdom, List.mem_map, eq_comm (a := v)]

private theorem disjoint_iff (x y : Binding) :
    domainsDisjoint x y = true ↔ ∀ v ∈ AlgebraSpec.sdom x, (mapping y).value v = none := by
  induction x with
  | nil => simp [domainsDisjoint, AlgebraSpec.sdom]
  | cons e xs ih =>
    obtain ⟨v,t⟩ := e
    simp only [domainsDisjoint, Bool.and_eq_true, Option.isNone_iff_eq_none,
      binding_lookup_eq_sval, ih, mapping, AlgebraSpec.sdom, List.map_cons,
      List.forall_mem_cons]

/-- Sharing even one variable witnesses domain overlap. In particular
two empty mappings are disjoint despite being compatible. -/
theorem overlap_iff (x y : Binding) :
    (!domainsDisjoint x y) = true ↔ Overlap (mapping x) (mapping y) := by
  rw [Bool.not_eq_true', ← Bool.not_eq_true, disjoint_iff, Classical.not_forall]
  simp only [Classical.not_imp, Overlap, bound_iff x]

/-- Multiplicity on the right enters the exclusion test only via
positivity. Right-hand lookup already uses the denoted partial function. -/
theorem excluded_iff {x : Binding} (hx : AlgebraSpec.smapWf x = true) (ys : SolutionSeq) :
    ys.any (fun y => x.compatible y && !domainsDisjoint x y) = true ↔
      Excluded (bag ys) (mapping x) := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨y, hy, hit⟩
    obtain ⟨ok, ov⟩ := Bool.and_eq_true_iff.mp hit
    exact ⟨mapping y, List.count_pos_iff.mpr (List.mem_map_of_mem hy),
      (compatible_iff_Compatible hx).mp ok, (overlap_iff x y).mp ov⟩
  · rintro ⟨μ, pos, ok, ov⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.count_pos_iff.mp pos)
    exact ⟨y, hy, Bool.and_eq_true_iff.mpr
      ⟨(compatible_iff_Compatible hx).mpr ok, (overlap_iff x y).mpr ov⟩⟩

/-- Filtering rows and then interpreting each row gives exactly the
sequence obtained by filtering the interpreted left occurrences. -/
private theorem minus_filter {xs : SolutionSeq} (hx : RowsOK xs) (ys : SolutionSeq) :
    (minus xs ys).map mapping =
      (xs.map mapping).filter (fun μ => decide (¬ Excluded (bag ys) μ)) := by
  rw [List.filter_map]
  apply congrArg (List.map mapping)
  apply List.filter_congr
  intro x mem
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply, decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true,
    excluded_iff (hx x mem)]

/-- Only left rows require unique keys because compatibility inspects
each left binding. There is no restriction on duplicate occurrences. -/
theorem minus_spec {xs : SolutionSeq} (hx : RowsOK xs) (ys : SolutionSeq) :
    Minus (bag xs) (bag ys) (bag (minus xs ys)) := by
  intro μ
  simp only [bag, minus_filter hx ys]
  constructor
  · intro excluded
    apply List.count_eq_zero.mpr
    simp [excluded]
  · intro keep
    exact List.count_filter (decide_eq_true keep)

/-- Includes the fallback when no suitable hash key exists. -/
theorem hashMinus_spec {xs : SolutionSeq} (hx : RowsOK xs) (ys : SolutionSeq) :
    Minus (bag xs) (bag ys) (bag (hashMinus xs ys)) := by
  rw [hashMinus_eq_minus]
  exact minus_spec hx ys

/-- A different presentation on the left or any change preserving the
right support leaves all result multiplicities unchanged. -/
theorem minus_congr {xs xs' ys ys' : SolutionSeq} (hx : RowsOK xs) (hx' : RowsOK xs')
    (left : bag xs = bag xs') (right : ∀ μ, 0 < (bag ys).card μ ↔ 0 < (bag ys').card μ) :
    bag (minus xs ys) = bag (minus xs' ys') := by
  have h := (minus_spec hx ys).right_support right
  rw [left] at h
  exact h.unique (minus_spec hx' ys')

theorem minus_rowsOK {xs : SolutionSeq} (hx : RowsOK xs) (ys : SolutionSeq) :
    RowsOK (minus xs ys) := fun x h => hx x (List.mem_filter.mp h).1

theorem minus_right_union {xs : SolutionSeq} (hx : RowsOK xs) (ys zs : SolutionSeq) :
    bag (minus xs (union ys zs)) = bag (minus (minus xs ys) zs) :=
  (minus_spec hx _).unique (Minus.right_union (union_spec ys zs)
    (minus_spec hx ys) (minus_spec (minus_rowsOK hx ys) zs))

#print axioms overlap_iff
#print axioms excluded_iff
#print axioms minus_spec
#print axioms hashMinus_spec
#print axioms minus_congr
#print axioms minus_right_union

end L4Factoidal.SPARQL.BagRefinement

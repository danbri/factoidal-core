/-
SPARQL Query §18.5, Filter, Diff and LeftJoin.
https://www.w3.org/TR/2013/REC-sparql11-query-20130321/#defn_algLeftJoin
https://www.w3.org/TR/2026/WD-sparql12-query-20261222/#defn_algLeftJoin

The reference loop and the hash implementation take a Boolean test.
They preserve each unextended occurrence if no compatible extension
passes. This implements the draft Diff clause even when EBV is undefined.
-/
import L4Factoidal.SPARQL.BagRefinement
import L4Factoidal.SPARQL.LeftJoinLaws

namespace L4Factoidal.SPARQL.BagRefinement
open BagSpec AlgebraRefinement
open scoped Classical

variable {cond : Binding → Bool} {f : Condition}

/-- Filtering preserves the full multiplicity of a selected partial
function. Agreement with the expression is required only on input rows. -/
theorem filter_spec {xs : SolutionSeq}
    (ok : ∀ x ∈ xs, cond x = true ↔ f (mapping x) = some true) :
    Filter f (bag xs) (bag (xs.filter cond)) := by
  intro μ
  have mapped : (xs.filter cond).map mapping =
      (xs.map mapping).filter (fun ν => decide (f ν = some true)) := by
    rw [List.filter_map]
    apply congrArg (List.map mapping)
    refine List.filter_congr fun x hx => Bool.eq_iff_iff.mpr ?_
    simp only [Function.comp_apply, decide_eq_true_eq, ok x hx]
  simp only [bag, mapped]
  split
  · rename_i h
    exact List.count_filter (decide_eq_true h)
  · rename_i h
    apply List.count_eq_zero.mpr
    simp [h]

private def retain (ys : SolutionSeq) (cond : Binding → Bool) (x : Binding) : Bool :=
  ((join [x] ys).filter cond).isEmpty

private theorem split_card (xs ys : SolutionSeq) (cond : Binding → Bool) :
    Union (bag ((join xs ys).filter cond)) (bag (xs.filter (retain ys cond)))
      (bag (leftJoin xs ys cond)) := by
  intro μ
  induction xs with
  | nil => simp [bag, leftJoin, join]
  | cons x xs ih =>
    let ext := (join [x] ys).filter cond
    have cons : leftJoin (x :: xs) ys cond =
        (if ext.isEmpty then [x] else ext) ++ leftJoin xs ys cond := by
      have row : ext = ys.filterMap (fun y => if x.compatible y then
          if cond (x.merge y) then some (x.merge y) else none else none) := by
        simp only [ext, join, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.filter_filterMap]
        apply congrArg (fun fn => ys.filterMap fn)
        funext y
        cases x.compatible y <;> simp [Option.filter]
      rw [row]
      rfl
    have withHead : (join (x :: xs) ys).filter cond = ext ++ (join xs ys).filter cond := by
      simp only [ext, join, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
    rw [cons, withHead, List.filter_cons]
    change (bag _).card μ = _ + (bag (if ext.isEmpty then _ else _)).card μ
    by_cases h : ext.isEmpty = true
    · simp only [List.isEmpty_iff.mp h, List.isEmpty_nil, if_true, List.nil_append,
        List.singleton_append, bag, List.map_cons, List.count_cons] at ih ⊢
      omega
    · simp only [if_neg h, bag, List.map_append, List.count_append] at ih ⊢
      omega

private theorem retain_iff {ed : DiffText} {xs ys : SolutionSeq} (hx : RowsOK xs)
    (ok : ∀ t ∈ join xs ys, cond t ≠ true ↔ ed.rejects (f (mapping t)))
    (x : Binding) (mem : x ∈ xs) :
    retain ys cond x = true ↔ Retained ed f (bag ys) (mapping x) := by
  rw [retain, List.isEmpty_iff, List.filter_eq_nil_iff]
  have compat (y : Binding) : x.compatible y = true ↔ Compatible (mapping x) (mapping y) :=
    compatible_iff_Compatible (hx x mem)
  constructor
  · intro no y hy z hz
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.count_pos_iff.mp hy)
    have c := (compat v).mpr hz.compatible
    rw [← (merge hz.compatible).unique hz]
    exact (ok _ (join_mem_of mem hv c)).mp
      (no _ (join_mem_of (List.mem_singleton_self x) hv c))
  · intro no z hz
    obtain ⟨u, hu, v, hv, c, rfl⟩ := mem_join hz
    obtain rfl := List.mem_singleton.mp hu
    have pos : 0 < (bag ys).card (mapping v) :=
      List.count_pos_iff.mpr (List.mem_map_of_mem hv)
    exact (ok _ (join_mem_of mem hv c)).mpr (no _ pos _ (merge ((compat v).mp c)))

private theorem diff_by {ed : DiffText} {xs ys : SolutionSeq} (hx : RowsOK xs)
    (ok : ∀ t ∈ join xs ys, cond t ≠ true ↔ ed.rejects (f (mapping t))) :
    Diff ed f (bag xs) (bag ys) (bag (xs.filter (retain ys cond))) := by
  have mapped : (xs.filter (retain ys cond)).map mapping =
      (xs.map mapping).filter (fun μ => decide (Retained ed f (bag ys) μ)) := by
    rw [List.filter_map]
    apply congrArg (List.map mapping)
    refine List.filter_congr fun x mem => Bool.eq_iff_iff.mpr ?_
    simp only [Function.comp_apply, decide_eq_true_eq, retain_iff hx ok x mem]
  intro μ
  simp only [bag, mapped]
  constructor
  · exact fun kept => List.count_filter (decide_eq_true kept)
  · intro drop
    apply List.count_eq_zero.mpr
    simp [drop]

/-- Draft Diff permits the original row when no compatible extension
has a true effective Boolean value. -/
theorem diff_spec {xs ys : SolutionSeq} (hx : RowsOK xs)
    (ok : ∀ t ∈ join xs ys, cond t = true ↔ f (mapping t) = some true) :
    Diff .wd12 f (bag xs) (bag ys) (bag (xs.filter (retain ys cond))) :=
  diff_by hx (fun t ht => not_congr (ok t ht))

/-- A separate reference operation for the 2013 formula. The first
component selects successful merges. The second admits a left row
only if every compatible extension has defined EBV false. The result
order has no significance in the bag semantics. -/
def leftJoinRec11 (xs ys : SolutionSeq) (test : Binding → Option Bool) : SolutionSeq :=
  union ((join xs ys).filter fun t => test t == some true)
    (xs.filter (retain ys (fun t => test t != some false)))

theorem leftJoinRec11_spec {xs : SolutionSeq} (hx : RowsOK xs) (ys : SolutionSeq)
    {test : Binding → Option Bool}
    (ok : ∀ t ∈ join xs ys, test t = f (mapping t)) :
    LeftJoin .rec11 f (bag xs) (bag ys) (bag (leftJoinRec11 xs ys test)) := by
  unfold leftJoinRec11
  refine ⟨_,_,_,join_spec hx ys,?_,?_,union_spec _ _⟩
  · apply filter_spec
    intro t ht
    simp [ok t ht]
  · apply diff_by hx
    intro t ht
    simp [ok t ht,DiffText.rejects]

#print axioms leftJoinRec11_spec

/-- The Boolean test only needs to agree with EBV true on actual
compatible merges. Only the left input needs unique keys in each row.
The number of occurrences of each mapping is unrestricted. -/
theorem leftJoin_spec_on_join {xs : SolutionSeq} (hx : RowsOK xs) (ys : SolutionSeq)
    (ok : ∀ t ∈ join xs ys, cond t = true ↔ f (mapping t) = some true) :
    LeftJoin .wd12 f (bag xs) (bag ys) (bag (leftJoin xs ys cond)) :=
  ⟨_, _, _, join_spec hx ys, filter_spec ok, diff_spec hx ok, split_card xs ys cond⟩

theorem leftJoin_spec {xs : SolutionSeq} (hx : RowsOK xs) (ys : SolutionSeq)
    (ok : ∀ t, cond t = true ↔ f (mapping t) = some true) :
    LeftJoin .wd12 f (bag xs) (bag ys) (bag (leftJoin xs ys cond)) :=
  leftJoin_spec_on_join hx ys (fun t _ => ok t)

theorem hashLeftJoin_spec {xs : SolutionSeq} (hx : RowsOK xs) (ys : SolutionSeq)
    (ok : ∀ t, cond t = true ↔ f (mapping t) = some true) :
    LeftJoin .wd12 f (bag xs) (bag ys) (bag (hashLeftJoin xs ys cond)) := by
  rw [hashLeftJoin_eq_leftJoin]
  exact leftJoin_spec hx ys ok

/-- For the same supplied outcomes, this is exactly when the existing
hash implementation satisfies the Recommendation's Diff formula. -/
theorem hashLeftJoin_rec11_iff {xs : SolutionSeq} (hx : RowsOK xs) (ys : SolutionSeq)
    (ok : ∀ x ∈ join xs ys, cond x = true ↔ f (mapping x) = some true) :
    LeftJoin .rec11 f (bag xs) (bag ys) (bag (hashLeftJoin xs ys cond)) ↔
      ∀ m, 0 < (bag xs).card m → ¬ ErrorWithoutMatch f (bag ys) m := by
  rw [hashLeftJoin_eq_leftJoin]
  exact (leftJoin_spec_on_join hx ys ok).rec11_iff

#print axioms hashLeftJoin_rec11_iff
#print axioms filter_spec
#print axioms diff_spec
#print axioms leftJoin_spec_on_join
#print axioms leftJoin_spec
#print axioms hashLeftJoin_spec

end L4Factoidal.SPARQL.BagRefinement

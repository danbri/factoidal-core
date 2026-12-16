/-
An explicit pending-range traversal for the pinned core quicksort. Partitioning
and left-before-right order are retained exactly, including equal keys and
comparators which do not describe an order.
-/
module

import all Init.Data.Array.QSort.Basic
public import Init

public section

namespace L4Factoidal.Util.ArrayQSort

private structure Range (n : Nat) where
  lo : Nat
  hi : Nat
  ordered : lo ≤ hi
  upper : hi < n

private noncomputable def weight {n : Nat} : List (Range n) → Nat
  | [] => 0
  | r :: rest => 2 * (r.hi - r.lo) + 1 + weight rest

/-- Kind: Invariant.
Says: removing one pending nonempty inclusive range decreases the measure.
Does not say: that partitioning has constant time or constant heap usage. -/
private theorem weight_drop {n : Nat} (r : Range n) (rest : List (Range n)) :
    weight rest < weight (r :: rest) := by
  simp only [weight]
  omega

/-- Kind: Invariant.
Says: the exact two subranges used by core quicksort decrease the pending measure.
Does not say: that the pivot balances the ranges or gives logarithmic depth. -/
private theorem weight_split {n : Nat} (r : Range n) (rest : List (Range n))
    (mid : Nat) (hmid : r.lo ≤ mid ∧ mid ≤ r.hi) (h : ¬mid ≥ r.hi) :
    weight
      ({lo := r.lo, hi := mid, ordered := hmid.1, upper := by have := r.upper; omega} ::
        {lo := mid + 1, hi := r.hi, ordered := by omega, upper := r.upper} :: rest) <
      weight (r :: rest) := by
  simp only [weight]
  have := r.ordered
  omega

@[specialize] private def work {α : Type u} (lt : α → α → Bool) {n : Nat}
    (as : Vector α n) (todo : List (Range n)) : Vector α n :=
  match todo with
  | [] => as
  | r :: rest =>
      if h₁ : r.lo < r.hi then
        let ⟨⟨mid, hmid⟩, next⟩ :=
          Array.qpartition as lt r.lo r.hi r.ordered
            (by have := r.ordered; have := r.upper; omega) r.upper
        if h₂ : mid ≥ r.hi then
          work lt next rest
        else
          work lt next
            ({lo := r.lo, hi := mid, ordered := hmid.1,
                upper := by have := r.upper; omega} ::
              {lo := mid + 1, hi := r.hi, ordered := by omega, upper := r.upper} :: rest)
      else
        work lt as rest
termination_by weight todo
decreasing_by
  · exact weight_drop _ _
  · exact weight_split r rest mid hmid h₂
  · exact weight_drop _ _

private noncomputable def resume {α : Type u} (lt : α → α → Bool) {n : Nat} :
    List (Range n) → Vector α n → Vector α n
  | [], as => as
  | r :: rest, as =>
      resume lt rest (Array.qsort.sort lt as r.lo r.hi r.ordered
        (by have := r.ordered; have := r.upper; omega) r.upper)

/-- Kind: Refinement.
Says: processing every pending range gives exactly the original quicksort calls,
in their original left-before-right order, for every comparator.
Does not say: that equal keys are stable or that the comparator is an order. -/
private theorem work_eq_resume {α : Type u} (lt : α → α → Bool) {n : Nat}
    (as : Vector α n) (todo : List (Range n)) :
    work lt as todo = resume lt todo as := by
  induction as, todo using (work.induct lt) with
  | case1 as => simp only [work, resume]
  | case2 as r rest h₁ mid hmid next hp h₂ ih =>
      rw [work]
      simp only [h₁, hp, h₂, dite_true]
      rw [resume, Array.qsort.sort]
      simp only [h₁, hp, h₂, dite_true]
      exact ih
  | case3 as r rest h₁ mid hmid next hp h₂ ih =>
      rw [work]
      simp only [h₁, hp, h₂, dite_true, dite_false]
      rw [resume, Array.qsort.sort]
      simp only [h₁, hp, h₂, dite_true, dite_false]
      simpa only [resume] using ih
  | case4 as r rest h₁ ih =>
      rw [work]
      simp only [h₁, dite_false]
      rw [resume, Array.qsort.sort]
      simpa only [h₁, dite_false] using ih

/-- The core quicksort specification, with the same clamping of range bounds. -/
@[expose] def qsort {α : Type u} (as : Array α)
    (lt : α → α → Bool := by exact (· < ·))
    (lo := 0) (hi := as.size - 1) : Array α :=
  Array.qsort as lt lo hi

/-- Kind: Refinement.
Says: this wrapper is the built-in quicksort for every array, comparator and
pair of bounds, including duplicate keys and non-order comparators.
Does not say: that quicksort is stable or that its worst-case time is linear. -/
theorem qsort_eq_builtin {α : Type u} (as : Array α) (lt : α → α → Bool)
    (lo hi : Nat) : qsort as lt lo hi = Array.qsort as lt lo hi := rfl

/-- Execute the exact quicksort partitions using a heap list of pending ranges. -/
@[inline] def qsortWorklist {α : Type u} (as : Array α)
    (lt : α → α → Bool := by exact (· < ·))
    (lo := 0) (hi := as.size - 1) : Array α :=
  if h : as.size = 0 then
    as
  else
    let lo := min lo (as.size - 1)
    let hi := max lo (min hi (as.size - 1))
    (work lt as.toVector [{lo, hi, ordered := by omega, upper := by omega}]).toArray

/-- Kind: Refinement.
Says: the compiled entry point returns exactly core quicksort's result for all
inputs, comparators and bounds, with the same partition and tie behavior.
Does not say: that the pending list has bounded size or that sorting is stable. -/
@[csimp] theorem qsort_eq_worklist : @qsort = @qsortWorklist := by
  funext α as lt lo hi
  unfold qsort qsortWorklist Array.qsort
  split
  · rfl
  · dsimp only
    rw [work_eq_resume]
    rfl

#print axioms weight_drop
#print axioms weight_split
#print axioms work_eq_resume
#print axioms qsort_eq_builtin
#print axioms qsort_eq_worklist

end L4Factoidal.Util.ArrayQSort

/-
SPARQL Query §18, Diff and LeftJoin. Compare the 2013 Recommendation
and the 22 December 2026 Working Draft, with the same supplied EBVs.
https://www.w3.org/TR/2013/REC-sparql11-query-20130321/#defn_algLeftJoin
https://www.w3.org/TR/2026/WD-sparql12-query-20261222/#defn_algLeftJoin
-/
import L4Factoidal.SPARQL.JoinExistence
import L4Factoidal.SPARQL.LeftJoinSpec

namespace L4Factoidal.SPARQL.BagSpec
open scoped Classical

variable {ed : DiffText} {a b c r s : Bag} {f : Condition} {x : Mapping}

theorem Filter.unique (h : Filter f a r) (k : Filter f a s) : r = s :=
  Bag.ext fun m => (h m).trans (k m).symm

theorem Filter.exists_result (f : Condition) (a : Bag) : ∃ r, Filter f a r := by
  obtain ⟨xs,ha⟩ := a.finite
  refine ⟨⟨fun m => if f m = some true then a.card m else 0,xs,?_⟩,fun _ => rfl⟩
  intro m pos
  split at pos
  · exact ha m pos
  · contradiction

/-- The universal test over compatible mappings in Diff. Incompatible
mappings have no merge and compatible mappings have a unique merge. -/
theorem retained_iff :
    Retained ed f b x ↔ ∀ y, 0 < b.card y → ¬ Compatible x y ∨
      (Compatible x y ∧ ∃ z, Merge x y z ∧ ed.rejects (f z)) := by
  constructor
  · intro h y hy
    by_cases comp : Compatible x y
    · obtain ⟨z,hz⟩ := comp.exists_merge
      exact .inr ⟨comp,z,hz,h y hy z hz⟩
    · exact .inl comp
  · intro h y hy z hz
    rcases h y hy with bad | ⟨_,w,hw,out⟩
    · exact (bad hz.compatible).elim
    · rw [hz.unique hw]
      exact out

theorem Diff.unique (h : Diff ed f a b r) (k : Diff ed f a b s) : r = s := by
  apply Bag.ext
  intro m
  by_cases keep : Retained ed f b m
  · exact ((h m).1 keep).trans ((k m).1 keep).symm
  · exact ((h m).2 keep).trans ((k m).2 keep).symm

theorem Diff.exists_result (ed : DiffText) (f : Condition) (a b : Bag) :
    ∃ d, Diff ed f a b d := by
  obtain ⟨xs,ha⟩ := a.finite
  refine ⟨⟨fun m => if Retained ed f b m then a.card m else 0,xs,?_⟩,
    fun m => ⟨fun keep => if_pos keep,fun drop => if_neg drop⟩⟩
  intro m pos
  split at pos
  · exact ha m pos
  · contradiction

theorem Union.unique (h : Union a b r) (k : Union a b s) : r = s :=
  Bag.ext fun m => (h m).trans (k m).symm

theorem Union.exists_result (a b : Bag) : ∃ c, Union a b c := by
  obtain ⟨xs,ha⟩ := a.finite
  obtain ⟨ys,hb⟩ := b.finite
  refine ⟨⟨fun m => a.card m + b.card m,xs ++ ys,?_⟩,fun _ => rfl⟩
  intro m pos
  apply List.mem_append.mpr
  by_cases left : 0 < a.card m
  · exact .inl (ha m left)
  · exact .inr (hb m (by omega))

theorem LeftJoin.unique (h : LeftJoin ed f a b r) (k : LeftJoin ed f a b s) : r = s := by
  obtain ⟨_,_,_,j,p,d,u⟩ := h
  obtain ⟨_,_,_,j',p',d',u'⟩ := k
  cases j.unique j'
  cases p.unique p'
  cases d.unique d'
  exact u.unique u'

theorem LeftJoin.exists_result (ed : DiffText) (f : Condition) (a b : Bag) :
    ∃ r, LeftJoin ed f a b r := by
  obtain ⟨j,hj⟩ := Join.exists_result a b
  obtain ⟨k,hk⟩ := Filter.exists_result f j
  obtain ⟨d,hd⟩ := Diff.exists_result ed f a b
  obtain ⟨r,hu⟩ := Union.exists_result k d
  exact ⟨r,j,k,d,hj,hk,hd,hu⟩

/-- At least one compatible extension raises an error, while none
has EBV true. A simultaneous true result masks the error for Diff. -/
def ErrorWithoutMatch (f : Condition) (b : Bag) (x : Mapping) : Prop :=
  Retained .wd12 f b x ∧ ∃ y, 0 < b.card y ∧ ∃ z, Merge x y z ∧ f z = none

theorem Retained.draft (h : Retained .rec11 f b x) : Retained .wd12 f b x := by
  intro y hy z hz
  have out : f z = some false := h y hy z hz
  simp [DiffText.rejects,out]

theorem errorWithoutMatch_iff :
    ErrorWithoutMatch f b x ↔ Retained .wd12 f b x ∧ ¬ Retained .rec11 f b x := by
  constructor
  · rintro ⟨draft,y,hy,z,hz,e⟩
    refine ⟨draft,fun old => ?_⟩
    have out : f z = some false := old y hy z hz
    simp [e] at out
  · rintro ⟨draft,no⟩
    refine ⟨draft,Classical.byContradiction fun absent => no ?_⟩
    intro y hy z hz
    have fail : f z ≠ some true := draft y hy z hz
    have ok : f z ≠ none := fun e => absent ⟨y,hy,z,hz,e⟩
    change f z = some false
    cases e : f z with
    | none => exact (ok e).elim
    | some v => cases v with
      | false => rfl
      | true => exact (fail e).elim

/-- Compare the number of copies of *each* mapping, including a mapping
that can also be produced by successful joins of other input rows. -/
theorem LeftJoin.card_change (old : LeftJoin .rec11 f a b r)
    (draft : LeftJoin .wd12 f a b s) (m : Mapping) :
    s.card m = r.card m + if ErrorWithoutMatch f b m then a.card m else 0 := by
  obtain ⟨_,_,_,j,k,d,u⟩ := old
  obtain ⟨_,_,_,j',k',d',u'⟩ := draft
  cases j.unique j'
  cases k.unique k'
  rw [u' m,u m,errorWithoutMatch_iff]
  by_cases keep : Retained .rec11 f b m
  · simp [keep,(d m).1 keep,(d' m).1 keep.draft]
  · by_cases later : Retained .wd12 f b m
    · simp [keep,later,(d m).2 keep,(d' m).1 later]
    · simp [later,(d m).2 keep,(d' m).2 later]

/-- Exact condition for an answer under the draft text to satisfy
the 2013 formula too. Errors on mappings outside the support of the
join, and errors alongside a successful extension, do not matter. -/
theorem LeftJoin.rec11_iff (draft : LeftJoin .wd12 f a b s) :
    LeftJoin .rec11 f a b s ↔ ∀ m, 0 < a.card m → ¬ ErrorWithoutMatch f b m := by
  constructor
  · intro old m pos problem
    have eq := old.card_change draft m
    rw [if_pos problem] at eq
    omega
  · intro safe
    obtain ⟨r,old⟩ := LeftJoin.exists_result .rec11 f a b
    have same : s = r := by
      apply Bag.ext
      intro m
      rw [old.card_change draft]
      by_cases pos : 0 < a.card m
      · simp [safe m pos]
      · simp [Nat.eq_zero_of_not_pos pos]
    exact same.symm ▸ old

#print axioms Filter.exists_result
#print axioms retained_iff
#print axioms Diff.exists_result
#print axioms Union.exists_result
#print axioms LeftJoin.exists_result
#print axioms LeftJoin.unique
#print axioms errorWithoutMatch_iff
#print axioms LeftJoin.card_change
#print axioms LeftJoin.rec11_iff
end L4Factoidal.SPARQL.BagSpec

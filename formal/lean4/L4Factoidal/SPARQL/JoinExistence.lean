/-
SPARQL 1.1 Query Language §§18.3 and 18.5, Recommendation 21 March 2013.
https://www.w3.org/TR/2013/REC-sparql11-query-20130321/#defn_algJoin

Existence of a finite join bag from the two finite support hypotheses.
No representation of a binding or a multiset is fixed by this result.
-/
import L4Factoidal.SPARQL.BagSpec

namespace L4Factoidal.SPARQL.BagSpec

/-- Two partial functions with a common extension agree wherever
both are defined. -/
theorem Merge.compatible {x y z : Mapping} (h : Merge x y z) : Compatible x y := by
  intro v a b ha hb
  exact Option.some.inj (((h v a).mpr (.inl ha)).symm.trans ((h v b).mpr (.inr hb)))

/-- A finite bound on possible outputs only needs to contain the
merges of compatible pairs. No claim is made on other pairs. -/
private def candidate (x y : Mapping) : Mapping where
  value v := (x.value v).or (y.value v)
  finite := by
    obtain ⟨xs,hx⟩ := x.finite
    obtain ⟨ys,hy⟩ := y.finite
    refine ⟨xs ++ ys, fun v hv => List.mem_append.mpr ?_⟩
    cases h : x.value v with
    | none => exact .inr (hy v (by simpa [h,Option.or] using hv))
    | some t => exact .inl (hx v (by simp [h]))

private theorem candidate_merge {x y : Mapping} (h : Compatible x y) :
    Merge x y (candidate x y) := by
  intro v t
  cases hx : x.value v with
  | none => simp [candidate,hx,Option.or]
  | some u =>
    change (x.value v).or (y.value v) = some t ↔ _
    rw [hx]
    exact ⟨Or.inl,fun k => k.elim id (fun hy => congrArg some (h v u t hx hy))⟩

theorem Compatible.exists_merge {x y : Mapping} (h : Compatible x y) : ∃ z, Merge x y z :=
  ⟨_,candidate_merge h⟩

/-- Every subset of a finite bound can be enumerated exactly once. -/
private theorem enumerate_subset {α : Type} (index : α → Prop) (xs : List α) :
    ∃ ys : List α, ys.Nodup ∧ ∀ x, x ∈ ys ↔ x ∈ xs ∧ index x := by
  induction xs with
  | nil => exact ⟨[],.nil,fun _ => by simp⟩
  | cons x xs ih =>
    obtain ⟨ys,nd,mem⟩ := ih
    by_cases add : x ∉ ys ∧ index x
    · refine ⟨x :: ys,List.nodup_cons.mpr ⟨add.1,nd⟩,fun y => ?_⟩
      rw [List.mem_cons,List.mem_cons,mem]
      constructor
      · rintro (rfl | ⟨k,p⟩)
        · exact ⟨.inl rfl,add.2⟩
        · exact ⟨.inr k,p⟩
      · rintro ⟨e | k,p⟩
        · exact .inl e
        · exact .inr ⟨k,p⟩
    · refine ⟨ys,nd,fun y => ?_⟩
      rw [List.mem_cons]
      constructor
      · intro hy
        exact ⟨.inr ((mem y).mp hy).1,((mem y).mp hy).2⟩
      · rintro ⟨rfl | k,p⟩
        · exact Classical.byContradiction fun no => add ⟨no,p⟩
        · exact (mem y).mpr ⟨k,p⟩

theorem SumOver.exists_sum {α : Type} {index : α → Prop} (weight : α → Nat)
    (finite : ∃ xs : List α, ∀ x, index x → x ∈ xs) :
    ∃ n, SumOver index weight n := by
  obtain ⟨xs,bound⟩ := finite
  obtain ⟨ys,nd,mem⟩ := enumerate_subset index xs
  refine ⟨_,ys,nd,fun y => ?_,rfl⟩
  rw [mem]
  exact ⟨And.right,fun h => ⟨bound y h,h⟩⟩

theorem SumOver.pos_iff {α : Type} {index : α → Prop} {weight : α → Nat} {n : Nat}
    (h : SumOver index weight n) (positive : ∀ x, index x → 0 < weight x) :
    0 < n ↔ ∃ x, index x := by
  obtain ⟨xs,_,mem,rfl⟩ := h
  cases xs with
  | nil => simp [← mem]
  | cons x xs =>
    have p := (mem x).mp List.mem_cons_self
    exact ⟨fun _ => ⟨x,p⟩,fun _ => by
      rw [List.map_cons,List.sum_cons]
      exact Nat.add_pos_left (positive x p) _⟩

/-- The support of Join consists precisely of the merges of
compatible pairs in the two supports. Every such pair contributes a
positive product, even if another pair contributes to the same output. -/
theorem Join.card_pos_iff {a b c : Bag} (h : Join a b c) (μ : Mapping) :
    0 < c.card μ ↔ ∃ x y, 0 < a.card x ∧ 0 < b.card y ∧ Compatible x y ∧ Merge x y μ := by
  rw [(h μ).pos_iff (fun _ p => Nat.mul_pos p.1 p.2.1)]
  exact ⟨fun ⟨⟨x,y⟩,p⟩ => ⟨x,y,p⟩,fun ⟨x,y,p⟩ => ⟨(x,y),p⟩⟩

/-- Each sum is finite because its indices lie in the product of
the two supports. The resulting cardinality function itself has finite
support, bounded by the image of that product. -/
theorem Join.exists_result (a b : Bag) : ∃ c, Join a b c := by
  obtain ⟨xs,ha⟩ := a.finite
  obtain ⟨ys,hb⟩ := b.finite
  let pairs := xs.flatMap fun x => ys.map (fun y => (x,y))
  have bound (x y : Mapping) (hx : 0 < a.card x) (hy : 0 < b.card y) : (x,y) ∈ pairs :=
    List.mem_flatMap.mpr ⟨x,ha x hx,List.mem_map.mpr ⟨y,hb y hy,rfl⟩⟩
  let index (μ : Mapping) (p : Mapping × Mapping) :=
    0 < a.card p.1 ∧ 0 < b.card p.2 ∧ Compatible p.1 p.2 ∧ Merge p.1 p.2 μ
  have sums (μ : Mapping) :
      ∃ n, SumOver (index μ) (fun p => a.card p.1 * b.card p.2) n :=
    SumOver.exists_sum _ ⟨pairs,fun p h => bound p.1 p.2 h.1 h.2.1⟩
  obtain ⟨card,spec⟩ := Classical.axiomOfChoice sums
  refine ⟨⟨card,pairs.map (fun p => candidate p.1 p.2),?_⟩,spec⟩
  intro μ pos
  obtain ⟨⟨x,y⟩,hx,hy,hc,hm⟩ :=
    ((spec μ).pos_iff (fun _ p => Nat.mul_pos p.1 p.2.1)).mp pos
  exact List.mem_map.mpr ⟨(x,y),bound x y hx hy,(candidate_merge hc).unique hm⟩

#print axioms Merge.compatible
#print axioms Compatible.exists_merge
#print axioms SumOver.exists_sum
#print axioms SumOver.pos_iff
#print axioms Join.card_pos_iff
#print axioms Join.exists_result
end L4Factoidal.SPARQL.BagSpec

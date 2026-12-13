/-
The cardinality clause of SPARQL 1.1 Query §18.5 Join.
https://www.w3.org/TR/2013/REC-sparql11-query-20130321/#defn_algJoin

Relate the reference nested loop and the equivalent hash join to BagSpec.
A proof about support alone cannot distinguish 2 × 3 occurrences from one.
Here the intermediate list of pairs retains every occurrence until counting.
-/
import L4Factoidal.SPARQL.BagSpec
import L4Factoidal.SPARQL.JoinRefinement
import L4Factoidal.SPARQL.IndexedEvalRefinement

namespace L4Factoidal.SPARQL.BagRefinement

open BagSpec
open AlgebraRefinement
open scoped Classical

/-- Representation condition on individual rows. Repeated rows in a
solution sequence are unrestricted. -/
def RowsOK (xs : SolutionSeq) : Prop := ∀ x ∈ xs, AlgebraSpec.smapWf x = true

/-- A row denotes a partial function by lookup. -/
def mapping (x : Binding) : Mapping where
  value v := AlgebraSpec.sval v x
  finite := ⟨AlgebraSpec.sdom x, fun v h => Classical.byContradiction fun hv =>
    h (AlgebraSpec.sval_none_outside_dom v x hv)⟩

theorem mapping_eq {x y : Binding} :
    mapping x = mapping y ↔ AlgebraSpec.SMapEq x y :=
  ⟨fun h v => congrArg (fun m => m.value v) h, fun h => Mapping.ext h⟩

/-- Count equal functions, including occurrences presented with different
variable orders. Equality of arbitrary functions is used only in proofs. -/
noncomputable def bag (xs : SolutionSeq) : Bag where
  card μ := (xs.map mapping).count μ
  finite := ⟨xs.map mapping, fun _ => List.count_pos_iff.mp⟩

theorem card_mapping (xs : SolutionSeq) (x : Binding) :
    (bag xs).card (mapping x) = AlgebraSpec.mult x xs := by
  rw [AlgebraSpec.mult, ← List.countP_eq_length_filter]
  change (xs.map mapping).count _ = _
  rw [List.count_eq_countP, List.countP_map]
  apply List.countP_congr
  intro y _
  simp only [Function.comp_apply, beq_iff_eq, eq_comm (a := mapping y), mapping_eq]
  exact ⟨AlgebraSpec.smapEqb_complete, AlgebraSpec.smapEqb_sound⟩

theorem union_spec (xs ys : SolutionSeq) : Union (bag xs) (bag ys) (bag (union xs ys)) := by
  intro μ
  simp only [union, bag, List.map_append, List.count_append]

private theorem merge {x y : Binding} (h : Compatible (mapping x) (mapping y)) :
    Merge (mapping x) (mapping y) (mapping (x.merge y)) := by
  have merged := merge_isMerge y x
  intro v t
  constructor
  · intro ht
    change AlgebraSpec.sval v (x.merge y) = some t at ht
    rw [merged v] at ht
    unfold AlgebraSpec.mergeAt at ht
    cases hx : AlgebraSpec.sval v x with
    | none => exact .inr (by rw [hx] at ht; exact ht)
    | some u => exact .inl (by rw [hx] at ht; exact hx.trans ht)
  · exact Or.rec (AlgebraSpec.merge_extends_left merged)
      (AlgebraSpec.merge_extends_right merged h)

/- Section 18.5 sums over *distinct* pairs. The next lemmas group the
occurrences in a finite presentation without assuming a canonical order. -/

private theorem support {α : Type} (xs : List α) :
    ∃ ss : List α, ss.Nodup ∧ ∀ x, x ∈ ss ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨[], .nil, fun _ => Iff.rfl⟩
  | cons x xs ih =>
    obtain ⟨ss, nd, mem⟩ := ih
    by_cases hx : x ∈ ss
    · refine ⟨ss, nd, fun y => ?_⟩
      rw [List.mem_cons, ← mem]
      exact ⟨Or.inr, fun h => h.elim (fun he => he.symm ▸ hx) id⟩
    · refine ⟨x :: ss, List.nodup_cons.mpr ⟨hx, nd⟩, fun y => ?_⟩
      rw [List.mem_cons, List.mem_cons, mem]

private theorem sum_insert {α : Type} [BEq α] [LawfulBEq α] (x : α) (xs ss : List α)
    (nd : ss.Nodup) :
    (ss.map (fun p => (x :: xs).count p)).sum =
      (ss.map (fun p => xs.count p)).sum + if x ∈ ss then 1 else 0 := by
  induction ss with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨hy, nd⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.count_cons, ih nd]
    by_cases h : x = y
    · subst x
      simp [hy, Nat.add_right_comm]
    · simp [h, Nat.add_assoc]

private theorem sum_counts {α : Type} [BEq α] [LawfulBEq α] (xs ss : List α)
    (nd : ss.Nodup) (cover : ∀ x ∈ xs, x ∈ ss) :
    (ss.map (fun p => xs.count p)).sum = xs.length := by
  induction xs with
  | nil =>
    clear nd cover
    induction ss <;> simp_all
  | cons x xs ih =>
    rw [sum_insert x xs ss nd, ih (fun y hy => cover y (List.mem_cons_of_mem _ hy)),
      if_pos (cover x List.mem_cons_self), List.length_cons]

private def pairs (xs ys : List Mapping) : List (Mapping × Mapping) :=
  xs.flatMap fun x => ys.map (fun y => (x, y))

private theorem mem_pairs {xs ys : List Mapping} {p : Mapping × Mapping} :
    p ∈ pairs xs ys ↔ p.1 ∈ xs ∧ p.2 ∈ ys := by
  cases p
  simp [pairs]

private theorem count_pairs (xs ys : List Mapping) (p : Mapping × Mapping) :
    (pairs xs ys).count p = xs.count p.1 * ys.count p.2 := by
  obtain ⟨u, v⟩ := p
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    change ((ys.map fun y => (x, y)) ++ pairs xs ys).count (u, v) =
      (x :: xs).count u * ys.count v
    rw [List.count_append, ih, List.count_cons, Nat.add_mul, Nat.add_comm]
    congr 1
    by_cases h : x = u
    · subst x
      simp only [beq_self_eq_true, if_true, Nat.one_mul, List.count_eq_countP, List.countP_map]
      apply List.countP_congr
      intro y _
      simp
    · simp [h, List.count_eq_zero, List.mem_map]

private noncomputable def contributesTo (μ : Mapping) (p : Mapping × Mapping) : Bool :=
  decide (Compatible p.1 p.2 ∧ Merge p.1 p.2 μ)

/-- A single input pair contributes one occurrence precisely for its
compatible merge. -/
private theorem contributes (μ : Mapping) (x y : Binding) (hx : AlgebraSpec.smapWf x = true) :
    (Option.map (fun row => mapping row == μ)
      (if x.compatible y then some (x.merge y) else none)).getD false = true ↔
    contributesTo μ (mapping x, mapping y) = true := by
  have hc : x.compatible y = true ↔ Compatible (mapping x) (mapping y) :=
    compatible_iff_Compatible hx
  simp only [contributesTo, decide_eq_true_eq]
  by_cases h : x.compatible y = true
  · have m := merge (hc.mp h)
    rw [if_pos h]
    simp only [Option.map_some, Option.getD_some, beq_iff_eq]
    exact ⟨fun eq => ⟨hc.mp h, eq ▸ m⟩, fun ok => m.unique ok.2⟩
  · rw [if_neg h]
    exact ⟨fun bad => by contradiction, fun ok => (h (hc.mpr ok.1)).elim⟩

private theorem count_matches {xs : SolutionSeq} (hx : RowsOK xs) (ys : SolutionSeq)
    (μ : Mapping) :
    (bag (join xs ys)).card μ =
      ((pairs (xs.map mapping) (ys.map mapping)).filter (contributesTo μ)).length := by
  change ((join xs ys).map mapping).count μ = _
  rw [List.count_eq_countP, List.countP_map, ← List.countP_eq_length_filter]
  unfold join pairs
  rw [List.countP_flatMap, List.countP_flatMap, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x mem
  simp only [Function.comp_apply, List.countP_filterMap, List.countP_map]
  apply List.countP_congr
  intro y _
  exact contributes μ x y (hx x mem)

/-- SPARQL 1.1 §18.5 Join on every mapping, including the empty mapping
and mappings absent from the result. The left input rows must present
functions without repeated keys because the engine checks every left pair.
No condition on how often each input mapping occurs. -/
theorem join_spec {xs : SolutionSeq} (hx : RowsOK xs) (ys : SolutionSeq) :
    Join (bag xs) (bag ys) (bag (join xs ys)) := by
  intro μ
  let rows := (pairs (xs.map mapping) (ys.map mapping)).filter (contributesTo μ)
  obtain ⟨ss, nd, mem⟩ := support rows
  refine ⟨ss, nd, ?_, ?_⟩
  · intro p
    rw [mem]
    simp only [rows, List.mem_filter, mem_pairs, contributesTo, decide_eq_true_eq, bag,
      List.count_pos_iff, and_assoc]
  · rw [count_matches hx ys, ← sum_counts rows ss nd (fun p => (mem p).mpr)]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    have ok := (List.mem_filter.mp ((mem p).mp hp)).2
    exact (List.count_filter ok).trans (count_pairs _ _ p)

/-- The same multiset clause for the engine's hash join, also when no
key is available and it falls back to nested loops. -/
theorem hashJoin_spec {xs : SolutionSeq} (hx : RowsOK xs) (ys : SolutionSeq) :
    Join (bag xs) (bag ys) (bag (hashJoin xs ys)) := by
  rw [hashJoin_eq_join]
  exact join_spec hx ys

/-- Commutativity up to entire bags, including repeated solutions. -/
theorem join_comm {xs ys : SolutionSeq} (hx : RowsOK xs) (hy : RowsOK ys) :
    bag (join xs ys) = bag (join ys xs) :=
  (join_spec hx ys).comm.unique (join_spec hy xs)

/-- A layout change that preserves both input bags preserves every
output multiplicity. There is no sequence-order conclusion. -/
theorem join_congr {xs xs' ys ys' : SolutionSeq} (hx : RowsOK xs) (hx' : RowsOK xs')
    (left : bag xs = bag xs') (right : bag ys = bag ys') :
    bag (join xs ys) = bag (join xs' ys') := by
  have h := join_spec hx ys
  rw [left, right] at h
  exact h.unique (join_spec hx' ys')

/- Every finite mathematical input has a valid presentation. This also
lets us compare bags by the executable multiplicity test on all rows. -/

theorem smapWf_iff (x : Binding) : AlgebraSpec.smapWf x = true ↔ (x.map Prod.fst).Nodup := by
  induction x with
  | nil => simp [AlgebraSpec.smapWf, AlgebraSpec.sdom, AlgebraSpec.noRepeats]
  | cons e xs ih =>
    unfold AlgebraSpec.smapWf AlgebraSpec.sdom at *
    simp [AlgebraSpec.noRepeats, ih]

private theorem present_vars (μ : Mapping) (vs : List String) (nd : vs.Nodup) :
    ∃ x : Binding, (x.map Prod.fst).Sublist vs ∧
      ∀ w, AlgebraSpec.sval w x = if w ∈ vs then μ.value w else none := by
  induction vs with
  | nil => exact ⟨[], .slnil, fun w => by simp [AlgebraSpec.sval]⟩
  | cons v vs ih =>
    obtain ⟨_, nd⟩ := List.nodup_cons.mp nd
    obtain ⟨x, sub, lookup⟩ := ih nd
    cases h : μ.value v with
    | none =>
      refine ⟨x, sub.cons v, fun w => ?_⟩
      by_cases eq : w = v
      · subst w; simp [lookup, h]
      · simp [lookup, eq]
    | some t =>
      refine ⟨(v,t) :: x, sub.cons_cons v, fun w => ?_⟩
      unfold AlgebraSpec.sval at *
      by_cases eq : w = v
      · subst w; simp [List.lookup, h]
      · simp [List.lookup, beq_eq_false_iff_ne.mpr eq, lookup, eq]

theorem present_mapping (μ : Mapping) : ∃ x, AlgebraSpec.smapWf x = true ∧ mapping x = μ := by
  obtain ⟨vs, cover⟩ := μ.finite
  obtain ⟨ss, nd, mem⟩ := support vs
  obtain ⟨x, sub, lookup⟩ := present_vars μ ss nd
  refine ⟨x, (smapWf_iff x).mpr (sub.nodup nd), Mapping.ext fun v => ?_⟩
  change AlgebraSpec.sval v x = _
  rw [lookup]
  split
  · rfl
  · rename_i h
    exact (Classical.byContradiction fun ne => h ((mem v).mpr (cover v ne))).symm

theorem bag_eq_iff {xs ys : SolutionSeq} :
    bag xs = bag ys ↔ ∀ m, AlgebraSpec.mult m xs = AlgebraSpec.mult m ys := by
  constructor
  · intro h m
    rw [← card_mapping, ← card_mapping, h]
  · intro h
    apply Bag.ext
    intro μ
    obtain ⟨m, _, rfl⟩ := present_mapping μ
    rw [card_mapping, card_mapping, h m]

private theorem present_support (a : Bag) (ms : List Mapping) (nd : ms.Nodup) :
    ∃ xs, RowsOK xs ∧ ∀ μ, (bag xs).card μ = if μ ∈ ms then a.card μ else 0 := by
  induction ms with
  | nil => exact ⟨[], fun _ h => (nomatch h), fun _ => by simp [bag]⟩
  | cons μ ms ih =>
    obtain ⟨hm, ndTail⟩ := List.nodup_cons.mp nd
    obtain ⟨x, wf, rfl⟩ := present_mapping μ
    obtain ⟨xs, ok, cards⟩ := ih ndTail
    refine ⟨List.replicate (a.card (mapping x)) x ++ xs, ?_, ?_⟩
    · intro y hy
      rcases List.mem_append.mp hy with h | h
      · exact (List.mem_replicate.mp h).2.symm ▸ wf
      · exact ok y h
    · intro ν
      rw [show (bag (_ ++ xs)).card ν = _ + _ from union_spec _ xs ν, cards]
      by_cases h : ν = mapping x
      · subst ν; simp [bag, List.count_replicate, hm]
      · simp [bag, List.count_replicate, h, Ne.symm h]

theorem present_bag (a : Bag) : ∃ xs, RowsOK xs ∧ bag xs = a := by
  obtain ⟨ms, cover⟩ := a.finite
  obtain ⟨ss, nd, mem⟩ := support ms
  obtain ⟨xs, ok, cards⟩ := present_support a ss nd
  refine ⟨xs, ok, Bag.ext fun μ => ?_⟩
  rw [cards]
  split
  · rfl
  · rename_i h
    exact (Nat.eq_zero_of_not_pos fun pos => h ((mem μ).mpr (cover μ pos))).symm

/-- The cardinality clause determines exactly one finite bag for every
pair of input bags. Existence follows from the executable refinement. -/
theorem join_total (a b : Bag) : ∃ c, Join a b c ∧ ∀ d, Join a b d → c = d := by
  obtain ⟨xs, hx, rfl⟩ := present_bag a
  obtain ⟨ys, _, rfl⟩ := present_bag b
  exact ⟨_, join_spec hx ys, fun _ => (join_spec hx ys).unique⟩

#print axioms mapping_eq
#print axioms card_mapping
#print axioms union_spec
#print axioms join_spec
#print axioms hashJoin_spec
#print axioms join_comm
#print axioms join_congr
#print axioms bag_eq_iff
#print axioms join_total

end L4Factoidal.SPARQL.BagRefinement

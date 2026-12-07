/-
L4Factoidal.Unicode.BidiTheorems — properties of the UAX #9 (revision 52,
Unicode 18.0.0) implementation in `L4Factoidal.Unicode.Bidi`
(https://github.com/danbri/factoidal/issues/1167, milestone 4).

`revRange` is the reversal step of rule L2 (UAX #9 §3.4). It keeps the size of
the array, and its result is a permutation of its input, so each L2 step
neither loses nor duplicates a character position. `reorderByLevels_even`: a
line with no odd level keeps its order, so text with no right-to-left content
is laid out as before bidi (https://github.com/danbri/factoidal/issues/1275).
`reorderByLevels_perm`, `visualOrder_perm`, `visualOrder_nodup`: the whole of rule L2,
and the visual order of a line, are permutations of the positions that X9 keeps
(https://github.com/danbri/factoidal-core/issues/1481).
-/
import L4Factoidal.Unicode.Bidi

namespace L4Factoidal.Unicode

theorem revRange_go_size {α : Type} (a : Array α) (i j f : Nat) :
    (revRange.go a i j f).size = a.size := by
  induction f generalizing a i j with
  | zero => rfl
  | succ f ih =>
    unfold revRange.go
    split
    · rw [ih]; simp
    · rfl

theorem revRange_size {α : Type} (a : Array α) (i j : Nat) :
    (revRange a i j).size = a.size :=
  revRange_go_size a i j (j - i)

theorem revRange_go_perm {α : Type} (a : Array α) (i j f : Nat) :
    (revRange.go a i j f).Perm a := by
  induction f generalizing a i j with
  | zero => exact Array.Perm.refl a
  | succ f ih =>
    unfold revRange.go
    split
    · exact (ih _ _ _).trans (Array.swap_perm _ _)
    · exact Array.Perm.refl a

/-- The L2 reversal step permutes its input. -/
theorem revRange_perm {α : Type} (a : Array α) (i j : Nat) :
    (revRange a i j).Perm a :=
  revRange_go_perm a i j (j - i)

theorem lowestOdd_list_even (l : List Nat) (h : ∀ x ∈ l, x % 2 = 0) (a : Nat) :
    l.foldl (fun acc l => if l % 2 == 1 then min acc l else acc) a = a := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih =>
    have hx : x % 2 = 0 := h x (by simp)
    simp only [List.foldl, hx]
    exact ih (fun y hy => h y (by simp [hy])) a

/-- With no odd level, `lowestOdd` finds none. -/
theorem lowestOdd_even (ls : Array Nat) (h : ∀ x ∈ ls.toList, x % 2 = 0) (a : Nat) :
    lowestOdd ls a = a := by
  unfold lowestOdd
  rw [← Array.foldl_toList]
  exact lowestOdd_list_even ls.toList h a

/-- L2 keeps the order of a line whose levels are all even: left-to-right text,
and left-to-right text with left-to-right embeddings, is drawn in logical order. -/
theorem reorderByLevels_even (ord ls : Array Nat) (h : ∀ x ∈ ls.toList, x % 2 = 0) :
    reorderByLevels ord ls = ord := by
  unfold reorderByLevels
  simp only [lowestOdd_even ls h]
  exact if_pos (Nat.lt_add_one _)

/-- A line all at level 0 (left to right, no right-to-left character) keeps its order. -/
theorem reorderByLevels_ltr (n : Nat) :
    reorderByLevels (Array.range n) (Array.replicate n 0) = Array.range n :=
  reorderByLevels_even _ _ (by simp)


/-- The state that one step of a `for` loop passes on, whether it stops or goes on. -/
def stepState {σ : Type} : ForInStep σ → σ
  | .yield t => t
  | .done t => t

/-- An invariant of a `for` loop over a list in `Id`: true of the start state and kept by
each step, it is true of the end state. -/
theorem forIn_id_inv {α σ : Type} (P : σ → Prop) (l : List α) (f : α → σ → Id (ForInStep σ)) (init : σ)
    (h0 : P init) (hf : ∀ a s, P s → P (stepState (f a s).run)) :
    P (forIn l init f).run := by
  induction l generalizing init with
  | nil => simpa using h0
  | cons x xs ih =>
    have h := hf x init h0
    simp only [List.forIn_cons]
    cases hx : (f x init).run with
    | yield t => simp only [Id.run] at hx; rw [hx] at h ⊢; exact ih t h
    | done t => simp only [Id.run] at hx; rw [hx] at h ⊢; exact h

/-- `forIn_id_inv` for a loop over `[:n]`. -/
theorem forIn_range_inv {σ : Type} (P : σ → Prop) (n : Nat) (f : Nat → σ → Id (ForInStep σ)) (init : σ)
    (h0 : P init) (hf : ∀ a s, P s → P (stepState (f a s).run)) :
    P (forIn [:n] init f).run := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact forIn_id_inv P _ f init h0 hf

/-- Kind: permutation. Says: rule L2 as `reorderByLevels` implements it gives back the
positions it was given, each once, in some order: no character of a line is lost or shown
twice, whatever the levels. Does not say: that the order is the one UAX #9 requires (the
conformance files `BidiTest.txt` and `BidiCharacterTest.txt` measure that,
`tests/unicode/run.sh`), nor anything of the levels. Issue
https://github.com/danbri/factoidal-core/issues/1481. -/
theorem reorderByLevels_perm (ord ls : Array Nat) : (reorderByLevels ord ls).Perm ord := by
  unfold reorderByLevels
  simp only []
  split
  · exact Array.Perm.refl ord
  · simp only [Id.run_bind]
    refine forIn_range_inv (fun s : Array Nat × Array Nat => s.1.Perm ord) _ _ _ (Array.Perm.refl ord) ?_
    intro a s hs
    refine forIn_range_inv (fun s : Array Nat × Array Nat × Nat × Bool => s.1.Perm ord) _ _ _ hs ?_
    intro k t ht
    try simp only []
    split
    · split
      · split
        · exact (revRange_perm _ _ _).trans ht
        · exact ht
      · split
        · exact (revRange_perm _ _ _).trans ht
        · exact ht
    · exact ht

/-- The positions of `lv` that have a level (those that X9 keeps), in logical order. -/
def keptPositions (lv : Array (Option Nat)) : Array Nat :=
  ((List.range lv.size).filter fun i => (lv[i]!).isSome).toArray

/-- The first loop of `visualOrder` collects the positions that have a level, in order. -/
theorem visualOrder_collect (lv : Array (Option Nat)) (l : List Nat) (o ls : Array Nat) :
    (forIn (m := Id) l (o, ls) (fun i (s : Array Nat × Array Nat) =>
        match lv[i]! with
        | some lev => pure (ForInStep.yield (s.1.push i, s.2.push lev))
        | none => pure (ForInStep.yield (s.1, s.2)))).run.1 =
      o ++ (l.filter fun i => (lv[i]!).isSome).toArray := by
  induction l generalizing o ls with
  | nil => simp
  | cons x xs ih =>
    simp only [List.forIn_cons, List.filter_cons]
    cases h : lv[x]! with
    | some v => simp only [Option.isSome_some, if_true]; erw [ih]; simp
    | none => simp only [Option.isSome_none]; erw [ih]; simp

/-- Kind: permutation. Says: the visual order of a line (`visualOrder`) holds each position
that has a level (each character that rule X9 keeps) exactly once, and no other position. Does
not say: where each character goes (the Unicode conformance files measure that), nor anything
of `visualOrderLines` (a paragraph broken into lines). Issue
https://github.com/danbri/factoidal-core/issues/1481. -/
theorem visualOrder_perm (lv : Array (Option Nat)) : (visualOrder lv).Perm (keptPositions lv) := by
  unfold visualOrder keptPositions
  simp only [Id.run_bind]
  refine (reorderByLevels_perm _ _).trans ?_
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have := visualOrder_collect lv (List.range' 0 (Std.Legacy.Range.size [:lv.size]) 1) #[] #[]
  have hs : Std.Legacy.Range.size [:lv.size] = lv.size := by simp [Std.Legacy.Range.size]
  rw [hs, ← List.range_eq_range'] at this
  rw [hs, ← List.range_eq_range']
  erw [this]
  simp
/-- Kind: no duplicates. Says: no position appears twice in the visual order of a line.
Does not say: anything of the order itself. -/
theorem visualOrder_nodup (lv : Array (Option Nat)) : (visualOrder lv).toList.Nodup := by
  have h := (visualOrder_perm lv).toList
  refine h.nodup_iff.mpr ?_
  unfold keptPositions
  exact (List.nodup_range).filter _

/-- Kind: equivalence with the specification text. Says: `valueIsRtl` is true exactly when
the value has a character of bidi class R or AL with no character of class L anywhere before
it (HTML, "the directionality", auto-directionality form-associated elements with
`dir=auto`). Does not say: which elements are auto-directionality form-associated elements,
nor that every caller passes the element's current value (the DOM path passes the value
attribute or the text content). Issue https://github.com/danbri/factoidal-core/issues/1481. -/
theorem valueIsRtl_iff (cs : List Char) :
    valueIsRtl cs = true ↔
      ∃ (i : Nat) (c : Char), cs[i]? = some c ∧ (bidiClassOf c = .R ∨ bidiClassOf c = .AL) ∧
        ∀ (j : Nat) (d : Char), j < i → cs[j]? = some d → bidiClassOf d ≠ .L := by
  induction cs with
  | nil => simp [valueIsRtl]
  | cons c cs ih =>
    simp only [valueIsRtl]
    constructor
    · intro h
      split at h
      · exact absurd h (by simp)
      · rename_i hc; exact ⟨0, c, rfl, Or.inl hc, fun j _ hj => absurd hj (Nat.not_lt_zero j)⟩
      · rename_i hc; exact ⟨0, c, rfl, Or.inr hc, fun j _ hj => absurd hj (Nat.not_lt_zero j)⟩
      · rename_i hL hR hAL
        obtain ⟨i, d, hd, hcls, hb⟩ := ih.mp h
        refine ⟨i + 1, d, by simpa using hd, hcls, ?_⟩
        intro j e hj he
        cases j with
        | zero => simp at he; subst he; exact hL
        | succ j => exact hb j e (by omega) (by simpa using he)
    · rintro ⟨i, d, hd, hcls, hb⟩
      split
      · rename_i hc
        cases i with
        | zero => simp at hd; subst hd; rw [hc] at hcls; simp at hcls
        | succ i => exact absurd hc (hb 0 c (by omega) rfl)
      · rfl
      · rfl
      · rename_i hL hR hAL
        cases i with
        | zero => simp at hd; subst hd; rcases hcls with h | h <;> simp_all
        | succ i =>
          exact ih.mpr ⟨i, d, by simpa using hd, hcls, fun j e hj he => hb (j + 1) e (by omega) (by simpa using he)⟩

end L4Factoidal.Unicode

/-!
# L4Factoidal.JS.GcModel — the collector's algorithm on a graph, with its theorems

The model of `JS/Gc.lean` (issue https://github.com/danbri/factoidal-core/issues/1599): a heap
of `n` nodes is a graph, `succ i` the nodes that node `i` names (the object ids and environment
numbers in its values). The mark is the same algorithm as `Gc.drain`: a work list, a node is
marked when it is pushed, a node popped pushes the nodes it names that are not marked; names at
or past `n` are ignored, as `Gc.St.markObj` ignores them. The loop has fuel and answers `none`
when the fuel ends with work left; the collector then does not sweep.

Theorems (all about this model):
- `mark_closed`: when the mark answers, every root is marked and a marked node names only marked
  nodes.
- `mark_complete`: every node that the roots reach is marked.
- `sweep_reach_eq`: the sweep (each node that is not marked loses its contents and names nothing)
  leaves the set of reachable nodes the same, and `sweep_agrees`: each reachable node keeps its
  contents. So any later step that reads only nodes the roots reach reads the same heap.
- `sweep_no_dangling`: after the sweep, no live node names a freed node.

Does not say: that `Gc.St.obj` lists every id an object names (that is a property of the code,
checked by the review of each constructor of `Kind`, `GFrame` and the records, and by the pattern
match of `Gc.rootsOf`, which breaks when a field is added); anything about weak collections (the
ephemeron pass marks more, never less, so completeness holds with it too, not proved here);
that the fuel of `Gc.mark` is enough (each node is pushed once, so it is; not proved).
-/
namespace L4Factoidal.JS.GcModel

/-- Reachability inside `[0, n)`: from a root, along the names of a node. -/
inductive Reach (n : Nat) (succ : Nat → List Nat) (roots : List Nat) : Nat → Prop
  | root {r : Nat} : r ∈ roots → r < n → Reach n succ roots r
  | step {i j : Nat} : Reach n succ roots i → j ∈ succ i → j < n → Reach n succ roots j

/-- The state of the mark: the marks and the work list. -/
structure S where
  marks : Nat → Bool
  stack : List Nat

/-- Mark node `j` and push it, when it is in range and not marked yet. -/
def push (n : Nat) (s : S) (j : Nat) : S :=
  if j < n ∧ s.marks j = false then ⟨fun k => if k = j then true else s.marks k, j :: s.stack⟩ else s

/-- Scan the work list (`Gc.drain`). -/
def drain (n : Nat) (succ : Nat → List Nat) : Nat → S → Option (Nat → Bool)
  | _, ⟨m, []⟩ => some m
  | 0, ⟨_, _ :: _⟩ => none
  | f + 1, ⟨m, i :: st⟩ => drain n succ f ((succ i).foldl (push n) ⟨m, st⟩)

/-- The mark from the roots. -/
def mark (n : Nat) (succ : Nat → List Nat) (roots : List Nat) (fuel : Nat) : Option (Nat → Bool) :=
  drain n succ fuel (roots.foldl (push n) ⟨fun _ => false, []⟩)

/-- The invariant of the loop: a marked node is in range, and is on the work list or names only
marked nodes; every node on the work list is marked. -/
def Inv (n : Nat) (succ : Nat → List Nat) (s : S) : Prop :=
  (∀ i, s.marks i = true → i < n ∧ (i ∈ s.stack ∨ ∀ j ∈ succ i, j < n → s.marks j = true)) ∧
  (∀ i ∈ s.stack, s.marks i = true)

theorem push_marks_mono (n : Nat) (s : S) (j k : Nat) (h : s.marks k = true) :
    (push n s j).marks k = true := by
  unfold push; split
  · simp only; split <;> simp_all
  · exact h

theorem push_marks_self (n : Nat) (s : S) (j : Nat) (hj : j < n) : (push n s j).marks j = true := by
  unfold push; split
  · simp
  · rename_i h
    have : s.marks j = true := by
      cases hm : s.marks j
      · exact absurd ⟨hj, hm⟩ h
      · rfl
    exact this

theorem push_pos (n : Nat) (s : S) (j : Nat) (hc : j < n ∧ s.marks j = false) :
    push n s j = ⟨fun k => if k = j then true else s.marks k, j :: s.stack⟩ := by
  unfold push; rw [if_pos hc]

theorem push_neg (n : Nat) (s : S) (j : Nat) (hc : ¬(j < n ∧ s.marks j = false)) : push n s j = s := by
  unfold push; rw [if_neg hc]

/-- A node marked after a push was marked before, or is the pushed node, now on the list. -/
theorem push_marks_cases (n : Nat) (s : S) (j k : Nat) (h : (push n s j).marks k = true) :
    s.marks k = true ∨ (k = j ∧ j < n ∧ k ∈ (push n s j).stack) := by
  by_cases hc : j < n ∧ s.marks j = false
  · rw [push_pos n s j hc] at h ⊢
    by_cases hk : k = j
    · right; subst hk; exact ⟨rfl, hc.1, List.mem_cons_self⟩
    · left; simpa [hk] using h
  · rw [push_neg n s j hc] at h; left; exact h

/-- Every node on the list after a push is marked, when every node on it before was. -/
theorem push_stack_marked (n : Nat) (s : S) (j : Nat) (b : ∀ k ∈ s.stack, s.marks k = true) :
    ∀ k ∈ (push n s j).stack, (push n s j).marks k = true := by
  by_cases hc : j < n ∧ s.marks j = false
  · rw [push_pos n s j hc]
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · simp
    · have := b k hk; simp [this]
  · rw [push_neg n s j hc]; exact b

theorem push_stack (n : Nat) (s : S) (j : Nat) :
    (push n s j).stack = s.stack ∨ (push n s j).stack = j :: s.stack := by
  unfold push; split
  · right; rfl
  · left; rfl

theorem foldl_marks_mono (n : Nat) (l : List Nat) (s : S) (k : Nat) (h : s.marks k = true) :
    (l.foldl (push n) s).marks k = true := by
  induction l generalizing s with
  | nil => exact h
  | cons j l ih => exact ih _ (push_marks_mono n s j k h)

theorem foldl_marks_all (n : Nat) (l : List Nat) (s : S) :
    ∀ j ∈ l, j < n → (l.foldl (push n) s).marks j = true := by
  induction l generalizing s with
  | nil => intro j hj; cases hj
  | cons x l ih =>
    intro j hj hjn
    rcases List.mem_cons.mp hj with rfl | hj
    · exact foldl_marks_mono n l _ _ (push_marks_self n s _ hjn)
    · exact ih _ j hj hjn

/-- The stack after pushes is the old stack with new nodes in front. -/
theorem foldl_stack_suffix (n : Nat) (l : List Nat) (s : S) :
    ∀ i ∈ s.stack, i ∈ (l.foldl (push n) s).stack := by
  induction l generalizing s with
  | nil => intro i hi; exact hi
  | cons x l ih =>
    intro i hi
    apply ih
    rcases push_stack n s x with h | h <;> rw [h]
    · exact hi
    · exact List.mem_cons_of_mem _ hi

/-- Pushes keep the invariant. -/
theorem foldl_inv (n : Nat) (succ : Nat → List Nat) (l : List Nat) (s : S) (hs : Inv n succ s) :
    Inv n succ (l.foldl (push n) s) := by
  induction l generalizing s with
  | nil => exact hs
  | cons j l ih =>
    apply ih
    obtain ⟨h1, h2⟩ := hs
    constructor
    · intro i hi
      rcases push_marks_cases n s j i hi with hold | ⟨rfl, hjn, hst⟩
      · obtain ⟨hin, hor⟩ := h1 i hold
        refine ⟨hin, ?_⟩
        rcases hor with hst | hcl
        · left
          rcases push_stack n s j with h | h <;> rw [h]
          · exact hst
          · exact List.mem_cons_of_mem _ hst
        · right; intro k hk hkn; exact push_marks_mono n s j k (hcl k hk hkn)
      · exact ⟨hjn, Or.inl hst⟩
    · exact push_stack_marked n s j h2

/-- One step of the loop keeps the invariant: the popped node names only marked nodes after
its names are pushed. -/
theorem step_inv (n : Nat) (succ : Nat → List Nat) (m : Nat → Bool) (i : Nat) (st : List Nat)
    (hs : Inv n succ ⟨m, i :: st⟩) : Inv n succ ((succ i).foldl (push n) ⟨m, st⟩) := by
  obtain ⟨h1, h2⟩ := hs
  -- the invariant of ⟨m, st⟩ holds except at `i`, which the pushes close
  let s' := (succ i).foldl (push n) ⟨m, st⟩
  have hall : ∀ j ∈ succ i, j < n → s'.marks j = true := foldl_marks_all n (succ i) ⟨m, st⟩
  -- a weaker invariant that ignores `i`
  have key : ∀ (l : List Nat) (s : S),
      (∀ k, s.marks k = true → k < n ∧ (k = i ∨ k ∈ s.stack ∨ ∀ j ∈ succ k, j < n → s.marks j = true)) →
      (∀ k ∈ s.stack, s.marks k = true) →
      (∀ k, (l.foldl (push n) s).marks k = true → k < n ∧
        (k = i ∨ k ∈ (l.foldl (push n) s).stack ∨ ∀ j ∈ succ k, j < n → (l.foldl (push n) s).marks j = true)) ∧
      (∀ k ∈ (l.foldl (push n) s).stack, (l.foldl (push n) s).marks k = true) := by
    intro l
    induction l with
    | nil => intro s a b; exact ⟨a, b⟩
    | cons j l ih =>
      intro s a b
      apply ih
      · intro k hk
        rcases push_marks_cases n s j k hk with hold | ⟨rfl, hjn, hst⟩
        · obtain ⟨hkn, hor⟩ := a k hold
          refine ⟨hkn, ?_⟩
          rcases hor with h | h | h
          · exact Or.inl h
          · right; left
            rcases push_stack n s j with e | e <;> rw [e]
            · exact h
            · exact List.mem_cons_of_mem _ h
          · right; right; intro q hq hqn; exact push_marks_mono n s j q (h q hq hqn)
        · exact ⟨hjn, Or.inr (Or.inl hst)⟩
      · exact push_stack_marked n s j b
  have hk := key (succ i) ⟨m, st⟩
    (by
      intro k hk
      obtain ⟨hkn, hor⟩ := h1 k hk
      refine ⟨hkn, ?_⟩
      rcases hor with h | h
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h))
    (fun k hk => h2 k (List.mem_cons_of_mem _ hk))
  obtain ⟨k1, k2⟩ := hk
  refine ⟨?_, k2⟩
  intro k hkm
  obtain ⟨hkn, hor⟩ := k1 k hkm
  refine ⟨hkn, ?_⟩
  rcases hor with rfl | h | h
  · right; exact hall
  · left; exact h
  · right; exact h

/-- When the loop answers, the invariant with an empty work list holds of its marks. -/
theorem drain_closed (n : Nat) (succ : Nat → List Nat) :
    ∀ (fuel : Nat) (s : S) (m : Nat → Bool), Inv n succ s → drain n succ fuel s = some m →
      (∀ i, s.marks i = true → m i = true) ∧ ∀ i, m i = true → i < n ∧ ∀ j ∈ succ i, j < n → m j = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro s m hs hd
    match s, hd with
    | ⟨m', []⟩, hd =>
      simp only [drain, Option.some.injEq] at hd; subst hd
      refine ⟨fun _ h => h, ?_⟩
      intro i hi
      obtain ⟨hin, hor⟩ := hs.1 i hi
      refine ⟨hin, ?_⟩
      rcases hor with h | h
      · cases h
      · exact h
  | succ f ih =>
    intro s m hs hd
    match s, hd with
    | ⟨m', []⟩, hd =>
      simp only [drain, Option.some.injEq] at hd; subst hd
      refine ⟨fun _ h => h, ?_⟩
      intro i hi
      obtain ⟨hin, hor⟩ := hs.1 i hi
      refine ⟨hin, ?_⟩
      rcases hor with h | h
      · cases h
      · exact h
    | ⟨m', i :: st⟩, hd =>
      simp only [drain] at hd
      obtain ⟨hmono, hcl⟩ := ih _ m (step_inv n succ m' i st hs) hd
      refine ⟨?_, hcl⟩
      intro k hk
      exact hmono k (foldl_marks_mono n (succ i) ⟨m', st⟩ k hk)

/-- **Kind: correctness of the model.** Says: when the mark answers, every root in range is
marked, and a marked node names only marked nodes (in range). Does not say: that the fuel is
enough. -/
theorem mark_closed (n : Nat) (succ : Nat → List Nat) (roots : List Nat) (fuel : Nat) (m : Nat → Bool)
    (h : mark n succ roots fuel = some m) :
    (∀ r ∈ roots, r < n → m r = true) ∧ ∀ i, m i = true → i < n ∧ ∀ j ∈ succ i, j < n → m j = true := by
  have hinv : Inv n succ (roots.foldl (push n) ⟨fun _ => false, []⟩) :=
    foldl_inv n succ roots _ ⟨fun i hi => by simp at hi, fun i hi => by cases hi⟩
  obtain ⟨hmono, hcl⟩ := drain_closed n succ fuel _ m hinv h
  exact ⟨fun r hr hrn => hmono r (foldl_marks_all n roots _ r hr hrn), hcl⟩

/-- **Kind: correctness of the model.** Says: every node that the roots reach is marked. -/
theorem mark_complete (n : Nat) (succ : Nat → List Nat) (roots : List Nat) (fuel : Nat) (m : Nat → Bool)
    (h : mark n succ roots fuel = some m) (i : Nat) (hr : Reach n succ roots i) : m i = true := by
  obtain ⟨hroots, hcl⟩ := mark_closed n succ roots fuel m h
  induction hr with
  | root hr hrn => exact hroots _ hr hrn
  | step _ hj hjn ih => exact (hcl _ ih).2 _ hj hjn

/-- The sweep: a node that is not marked loses its contents (`dflt`) and names nothing. -/
def sweep {α : Type} (m : Nat → Bool) (dflt : α) (objs : Nat → α) : Nat → α :=
  fun i => if m i then objs i else dflt

def sweepSucc (m : Nat → Bool) (succ : Nat → List Nat) : Nat → List Nat :=
  fun i => if m i then succ i else []

/-- **Kind: preservation.** Says: each node the roots reach keeps its contents after the sweep. -/
theorem sweep_agrees {α : Type} (n : Nat) (succ : Nat → List Nat) (roots : List Nat) (fuel : Nat)
    (m : Nat → Bool) (h : mark n succ roots fuel = some m) (dflt : α) (objs : Nat → α) (i : Nat)
    (hr : Reach n succ roots i) : sweep m dflt objs i = objs i := by
  simp [sweep, mark_complete n succ roots fuel m h i hr]

/-- **Kind: preservation.** Says: the heap after the sweep has the same reachable nodes as the
heap before it. With `sweep_agrees`: a later step that reads only reachable nodes reads the same
contents, so the collection is not observable by it. -/
theorem sweep_reach_eq (n : Nat) (succ : Nat → List Nat) (roots : List Nat) (fuel : Nat)
    (m : Nat → Bool) (h : mark n succ roots fuel = some m) (i : Nat) :
    Reach n (sweepSucc m succ) roots i ↔ Reach n succ roots i := by
  constructor
  · intro hr
    induction hr with
    | root hr hrn => exact .root hr hrn
    | @step a b _ hj hjn ih =>
      unfold sweepSucc at hj; split at hj
      · exact .step ih hj hjn
      · cases hj
  · intro hr
    induction hr with
    | root hr hrn => exact .root hr hrn
    | @step a b ha hj hjn ih =>
      have hm := mark_complete n succ roots fuel m h a ha
      exact .step ih (by simp [sweepSucc, hm]; exact hj) hjn

/-- **Kind: safety.** Says: after the sweep, a live node names only live nodes: no reference
into a freed node is left. -/
theorem sweep_no_dangling (n : Nat) (succ : Nat → List Nat) (roots : List Nat) (fuel : Nat)
    (m : Nat → Bool) (h : mark n succ roots fuel = some m) (i j : Nat) (hi : m i = true)
    (hj : j ∈ sweepSucc m succ i) (hjn : j < n) : m j = true := by
  simp [sweepSucc, hi] at hj
  exact ((mark_closed n succ roots fuel m h).2 i hi).2 j hj hjn

end L4Factoidal.JS.GcModel

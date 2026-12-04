import L4Factoidal.WebAudio.Api

/-!
# Theorems of `Context.BufferTable` (issue 1387)

The table of buffer contents that a page sends once (op 197) and that each
`AudioBufferSourceNode` acquires by id (op 184 mode "3"):
https://github.com/danbri/factoidal-core/issues/1387.

- `BufferTable.trim_keeps`: `trim` does not change the entry of an id that is the last of the
  order and is in the order one time.
- `BufferTable.get?_put`: after `put` of an id and a version, `get?` of that id and version gives
  that buffer, when the id is not in the order of the table after `erase` of the id.
- `BufferTable.Wf`, `BufferTable.wf_empty`, `BufferTable.wf_put`: every id in the order has an
  entry; the empty table has this property and `put` keeps it. So in a table made by `put` from
  the empty table, `get?` after `put` always gives the buffer just put
  (`BufferTable.get?_put_of_wf`).

The theorem that acquiring by id gives the same context as acquiring with samples is
`Api.acquireById_eq_withSamples` (in `Api.lean`, beside the two functions). Below,
`Api.acquireById_eq_acquire` and `Api.withSamples_eq_acquire` state it over the one function that
both paths call, `Context.OfflineContext.acquireBuffer`.
-/

namespace L4Factoidal.WebAudio.Context

namespace BufferTable

/-- Id `i` is the last of the order of `t`, and is not in the order before it. -/
def LastOnly (t : BufferTable) (i : Nat) : Prop :=
  ∃ pre : List Nat, t.order.toList = pre ++ [i] ∧ i ∉ pre

/-- `erase` of an id `j` other than `i` keeps `LastOnly` of `i` and does not change the entry of
`i`. -/
theorem erase_lastOnly (t : BufferTable) (i j : Nat) (h : LastOnly t i) (hj : j ≠ i) :
    LastOnly (t.erase j) i ∧ (t.erase j).entries[i]? = t.entries[i]? := by
  obtain ⟨pre, hpre, hi⟩ := h
  unfold erase
  split
  · refine ⟨⟨pre.filter (· != j), ?_, ?_⟩, ?_⟩
    · simp [hpre, List.filter_append, Ne.symm hj]
    · intro hm
      exact hi (List.mem_filter.mp hm).1
    · simp [Std.HashMap.getElem?_erase, hj]
  · exact ⟨⟨pre, hpre, hi⟩, rfl⟩

/-- The first element of an order whose last element is `i`, with `i` there one time and more
than one element, is not `i`. -/
theorem first_ne_of_lastOnly (t : BufferTable) (i : Nat) (h : LastOnly t i)
    (hs : t.order.size > 1) : t.order.getD 0 0 ≠ i := by
  obtain ⟨pre, hpre, hi⟩ := h
  have hsz : t.order.toList.length = pre.length + 1 := by simp [hpre]
  have hpos : 0 < pre.length := by
    have : t.order.toList.length = t.order.size := Array.length_toList
    omega
  intro he
  apply hi
  have h0 : 0 < t.order.size := by omega
  have hget : t.order.getD 0 0 = t.order[0] := by
    simp [Array.getD, h0]
  have hl : t.order[0] = t.order.toList[0]'(by simp; omega) := by simp
  have hp : t.order.toList[0]'(by simp; omega) = pre[0]'hpos := by
    simp only [hpre]
    exact List.getElem_append_left hpos
  rw [← he, hget, hl, hp]
  exact List.getElem_mem hpos

/-- Says: `trim` does not change the entry of id `i` (so it never removes it) when `i` is the last
of the order and is in the order one time. This is the state that `put` of `i` makes (the last put
buffer), see `get?_put`. Does not say: anything about the entries of other ids, nor that the table
is within its bounds after `trim` (it can stay over the sample bound with one buffer). -/
theorem trim_keeps (t : BufferTable) (i : Nat) (h : LastOnly t i) :
    (BufferTable.trim t).entries[i]? = t.entries[i]? := by
  unfold trim
  generalize t.order.size = n
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [trim.go]
    split
    · rename_i hc
      have hs : t.order.size > 1 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact hc.2
      have hne := first_ne_of_lastOnly t i h hs
      obtain ⟨h1, h2⟩ := erase_lastOnly t i _ h hne
      rw [ih _ h1, h2]
    · rfl

/-- Says: after `put t i v b`, `get? i v` gives `b`, when `i` is not in the order of `t.erase i`.
`trim` keeps the buffer just put (`trim_keeps`), whatever the bounds. Does not say: that a buffer
put before stays (a later `put` of another id can remove it, oldest first; the page then sends it
again after op 184 mode "3" answers -29). The hypothesis holds for every table that `put` makes
from the empty table (`get?_put_of_wf`). -/
theorem get?_put (t : BufferTable) (i v : Nat) (b : Buffer.AudioBuffer)
    (h : i ∉ (t.erase i).order) : (t.put i v b).get? i v = some b := by
  unfold put get?
  have hl : LastOnly { entries := (t.erase i).entries.insert i (v, b),
                       order := (t.erase i).order.push i,
                       samples := (t.erase i).samples + bufferSamples b } i :=
    ⟨(t.erase i).order.toList, by simp, by simpa using h⟩
  rw [trim_keeps _ i hl]
  simp

/-- Every id in the order of the table has an entry. -/
def Wf (t : BufferTable) : Prop := ∀ j ∈ t.order, t.entries.contains j = true

theorem wf_empty : Wf ({} : BufferTable) := by
  intro j hj
  simp at hj

theorem wf_erase (t : BufferTable) (i : Nat) (h : Wf t) : Wf (t.erase i) := by
  unfold erase
  split
  · intro j hj
    simp only [Array.mem_filter, bne_iff_ne, ne_eq] at hj
    rw [Std.HashMap.contains_erase]
    simp [h j hj.1, Ne.symm hj.2]
  · exact h

theorem wf_trim (t : BufferTable) (h : Wf t) : Wf (BufferTable.trim t) := by
  unfold trim
  generalize t.order.size = n
  induction n generalizing t with
  | zero => exact h
  | succ n ih =>
    simp only [trim.go]
    split
    · exact ih _ (wf_erase _ _ h)
    · exact h

/-- In a table with `Wf`, id `i` is not in the order after `erase` of `i`. -/
theorem not_mem_erase_of_wf (t : BufferTable) (i : Nat) (h : Wf t) : i ∉ (t.erase i).order := by
  unfold erase
  split
  · simp
  · rename_i heq
    intro hm
    have := h i hm
    rw [Std.HashMap.contains_eq_isSome_getElem?, heq] at this
    simp at this

/-- Says: `put` keeps `Wf`. Does not say: anything about the bounds. -/
theorem wf_put (t : BufferTable) (i v : Nat) (b : Buffer.AudioBuffer) (h : Wf t) :
    Wf (t.put i v b) := by
  unfold put
  apply wf_trim
  intro j hj
  simp only [Array.mem_push] at hj
  rw [Std.HashMap.contains_insert]
  rcases hj with hj | rfl
  · simp [wf_erase t i h j hj]
  · simp

/-- Says: in a table with `Wf` (every table that `put` makes from the empty table: `wf_empty`,
`wf_put`), `get?` after `put t i v b` of the same id and version gives `b`: `trim` never removes the
last put buffer. Does not say: anything about other ids or versions. -/
theorem get?_put_of_wf (t : BufferTable) (i v : Nat) (b : Buffer.AudioBuffer) (h : Wf t) :
    (t.put i v b).get? i v = some b :=
  get?_put t i v b (not_mem_erase_of_wf t i h)

end BufferTable

end L4Factoidal.WebAudio.Context

namespace L4Factoidal.WebAudio.Api

/-- Says: op 184 mode "3" (`acquireById`) on a node that is not a `ConvolverNode`, naming a buffer
id and version that the context's table holds as `b`, is `acquireBuffer` of `b` on that node (the
function that the samples path calls too, `withSamples_eq_acquire`). Does not say: that the table
holds the version (`Context.BufferTable.get?_put_of_wf` says when it does after a `put`). -/
theorem acquireById_eq_acquire (c : Context.OfflineContext) (fs : Array ByteArray)
    (id bid ver : Nat) (b : Buffer.AudioBuffer)
    (h3 : natArg fs 3 = .ok bid) (h4 : natArg fs 4 = .ok ver) (hb : c.buffers.get? bid ver = some b)
    (hk : nodeKind? c id ≠ some .convolver) :
    acquireById c fs id = lift (c.acquireBuffer id b) := by
  unfold acquireById
  -- `simp` closes the `match` on the node kind with `hk`
  simp only [h3, h4, hb, bind, Except.bind]

/-- Says: op 184 mode "1" with samples that decode (`bufferArgs`) to `b`, on a node that is not a
`ConvolverNode`, is `acquireBuffer` of `b` on that node. With `acquireById_eq_acquire`: the two
paths give the same context, so the same render. Does not say: anything about modes "", "2" or a
`ConvolverNode`. -/
theorem withSamples_eq_acquire (c : Context.OfflineContext) (fs : Array ByteArray) (id : Nat)
    (b : Buffer.AudioBuffer) (hm : strArg fs 2 = "1") (hs : bufferArgs fs 3 false = .ok (some b))
    (hk : nodeKind? c id ≠ some .convolver) :
    withSamples c fs id = lift (c.acquireBuffer id b) := by
  unfold withSamples
  simp only [hm, bind, Except.bind]
  have h12 : ("1" == "2") = false := by decide
  rw [h12]
  -- `simp` closes the `match` on the node kind, the mode and the buffer with `hk`
  simp only [Bool.false_eq_true, if_false, hs, pure, Except.pure]

#print axioms acquireById_eq_acquire
#print axioms withSamples_eq_acquire
#print axioms Context.BufferTable.trim_keeps
#print axioms Context.BufferTable.get?_put
#print axioms Context.BufferTable.get?_put_of_wf
#print axioms Context.BufferTable.wf_put

end L4Factoidal.WebAudio.Api

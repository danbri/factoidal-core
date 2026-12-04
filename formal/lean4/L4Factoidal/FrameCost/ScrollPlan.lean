import L4Factoidal.FrameCost.Band

/-! # Which page bands a host holds, shows, asks for and releases while it scrolls

Issue https://github.com/danbri/factoidal-core/issues/1393 (iOS host: no scroll path). Record:
section 12 of `docs/designissues/2026-12-03-gpu-compositor-layers.md`.

A layers answer (`WebDocument.layersJSON`) gives one page band (`FrameCost.Band`): the page rows
`top .. top+height`, drawn once. A host that holds bands shows a scroll inside a band with no
engine call: the scroll offset is the op translation of the band (`composite_eq_frame`). This
module decides, for each frame, what the host does with the bands it holds:

* `display`: which held band shows the frame and at which row offset; or `wait` (the scroll has
  gone past every held band: show the nearest band at its edge, `behind` rows short of the
  scroll, never a blank region); or `render` (no held band is near: the host must make a frame).
* `hold`: the held bands to keep; the host releases the others.
* `ask`: the scroll to make the next band at (the engine's band is a function of the scroll,
  `band scroll view`), at low priority, or `urgent` when the frame waits for it.
* `velocity`: the new estimate of the scroll speed, in rows for each frame, signed.

The host (UIKit, the desktop host, the replay host) gives the inputs and does what the plan says.
It does not decide. The rules port `labs/demos/foafnaut/scroll_prefetch.ts` (desktop host, issue
1268) from milliseconds to frames. Only Lean core. -/
namespace L4Factoidal.FrameCost.ScrollPlan
open L4Factoidal.FrameCost

/-- Ask for the next band when the scroll is this many rows or fewer from the edge of the keep
range (`PREFETCH_MARGIN_ROWS` of `scroll_prefetch.ts`). Chosen, not fitted on a page. -/
def askMarginRows : Nat := 256

/-- What the host can hold. -/
structure Limits where
  /-- The largest texture side the host can make, in rows (WebGPU default 8,192; iPhone Metal
  16,384). A band taller than this is never shown or held. -/
  maxRows : Nat
  /-- Bytes of one band row: width × 4. -/
  rowBytes : Nat
  /-- Bytes the host may hold in bands, a band asked for included. -/
  budgetBytes : Nat
  deriving Repr, DecidableEq

/-- The inputs of one frame. -/
structure Input where
  /-- The scroll of this frame (page rows, after the engine's clamp). -/
  scroll : Nat
  /-- This frame's scroll less the last frame's. -/
  delta : Int
  /-- The last plan's `velocity` (0 at the first frame). -/
  velocity : Int
  /-- Page rows of the view (`view` of the layers answer). -/
  view : Nat
  /-- The largest scroll (`scrollLimit` of the layers answer). -/
  limit : Nat
  /-- The bands the host holds, in its order (`bandTop`, `bandHeight` of their answers). -/
  held : List Band
  /-- The scroll of a band asked for and not given yet. -/
  pending : Option Nat
  /-- Frames that a band takes to come, as the host measures it (at least 1). -/
  bandFrames : Nat
  limits : Limits
  /-- True when the held bands still show the page as it is: the last answer had `animating` and
  `animations` false, and no script, timer or input turn changed the page after the bands were made.
  False: every held band is old (a band of a page that changes would freeze its motion). -/
  current : Bool
  deriving Repr

/-- What the frame shows. -/
inductive Display where
  /-- Held band `index`; band row `offset` at the top of the view. -/
  | band (index offset : Nat)
  /-- Held band `index` at its edge nearest the scroll, band row `offset`; the picture is
  `behind` rows short of the scroll until the band asked for comes. -/
  | wait (index offset behind : Nat)
  /-- No held band is near the scroll: the host makes a frame (a render at the scroll). -/
  | render
  deriving Repr, DecidableEq

structure Ask where
  scroll : Nat
  /-- True when the frame waits for this band (`wait` or `render`). -/
  urgent : Bool
  deriving Repr, DecidableEq

structure Plan where
  display : Display
  /-- Indices into `held` of the bands to keep, ascending. -/
  hold : List Nat
  ask : Option Ask
  velocity : Int
  deriving Repr, DecidableEq

/-- The speed estimate: half the last estimate and half this frame's motion in the same
direction; a turn takes this frame's motion; a frame with no motion halves it. -/
def track (old delta : Int) : Int :=
  let half := fun (sign : Int) (m : Nat) => if sign < 0 then -((m / 2 : Nat) : Int) else ((m / 2 : Nat) : Int)
  if delta = 0 then half old old.natAbs
  else if (old > 0 && delta > 0) || (old < 0 && delta < 0) then half delta (old.natAbs + delta.natAbs)
  else delta

/-- The scrolls a band can show: `top .. top+height-view`. Rows from `scroll` to that range. -/
def distance (b : Band) (view scroll : Nat) : Nat :=
  if scroll < b.top then b.top - scroll else scroll - min scroll (b.top + b.height - view)

/-- The scroll in that range nearest `scroll`. -/
def nearest (b : Band) (view scroll : Nat) : Nat :=
  if scroll < b.top then b.top else min scroll (b.top + b.height - view)

/-- Held bands with their indices. `List.zipIdx` and `List.map` run as loops: one stack frame for
any number of bands. -/
def indexed (held : List Band) : List (Nat × Band) := held.zipIdx.map fun p => (p.2, p.1)

theorem mem_indexed (k : Nat) (b : Band) (held : List Band) (h : (k, b) ∈ indexed held) :
    held[k]? = some b := by
  simp only [indexed, List.mem_map, Prod.mk.injEq] at h
  obtain ⟨p, mem, rfl, rfl⟩ := h
  exact List.mem_zipIdx_iff_getElem?.mp mem

def usable (i : Input) (b : Band) : Bool := view_le b i.view && b.height ≤ i.limits.maxRows
where view_le (b : Band) (view : Nat) : Bool := view ≤ b.height

/-- The first of `xs` with the least `key`. A left fold: one stack frame for any length. A later
item replaces the best one only when its key is less, so the first of equal keys stays. -/
def least {α : Type} (key : α → Nat) (xs : List α) : Option α :=
  xs.foldl (fun best x => match best with
    | none => some x
    | some y => if key x < key y then some x else some y) none

#guard least (fun (p : Nat × Nat) => p.2) ([] : List (Nat × Nat)) == none
#guard least (fun (p : Nat × Nat) => p.2) [(0, 5), (1, 3), (2, 3), (3, 7)] == some (1, 3)
#guard least (fun (p : Nat × Nat) => p.2) [(0, 3), (1, 3)] == some (0, 3)
#guard least (fun (p : Nat × Nat) => p.2) [(0, 4), (1, 3), (2, 4), (3, 3), (4, 2), (5, 2)] == some (4, 2)

/-- True when band `b` shows scrolls on the side that the motion `v` comes from: the picture of a
`wait` then lags the scroll, it does not go ahead of it. -/
def trailing (i : Input) (v : Int) (b : Band) : Bool :=
  if v ≥ 0 then nearest b i.view i.scroll ≤ i.scroll else i.scroll ≤ nearest b i.view i.scroll

/-- Which held band shows the frame: one that keeps the scroll, else one that fits it, else (`wait`)
the nearest one at most one view away, a band behind the motion `v` first; else none (`render`). -/
def choose (i : Input) (v : Int) : Display :=
  let ok := (indexed i.held).filter fun p => usable i p.2
  match ok.find? (fun p => p.2.keeps i.view i.scroll) with
  | some p => .band p.1 (i.scroll - p.2.top)
  | none => match ok.find? (fun p => p.2.fits i.view i.scroll) with
    | some p => .band p.1 (i.scroll - p.2.top)
    | none =>
      let near := ok.filter fun p => distance p.2 i.view i.scroll ≤ i.view
      let behind := near.filter fun p => trailing i v p.2
      let key := fun (p : Nat × Band) => distance p.2 i.view i.scroll
      match (least key behind).orElse (fun _ => least key near) with
      | some p => .wait p.1 (nearest p.2 i.view i.scroll - p.2.top) (distance p.2 i.view i.scroll)
      | none => .render

/-- The scroll to make the next band at, while band `b` shows the frame (`prefetchTarget` of
`scroll_prefetch.ts`, in frames). With no motion, or a band that reaches the page edge in the
direction of motion, none. Otherwise, when the edge of the keep range is `askMarginRows` or
fewer away, or the motion reaches it within `bandFrames + 2` frames: the band whose keep range
starts at that edge, or the band at the scroll that the motion reaches when the band comes
(`bandFrames` frames) when that is further. -/
def nextTarget (i : Input) (b : Band) (v : Int) : Option Nat :=
  let speed := v.natAbs
  let reach := FrameCost.reach i.view
  if v = 0 || reach = 0 then none
  else if v > 0 then
    if i.limit ≤ b.keepTo i.view then none else
    let gap := b.keepTo i.view - i.scroll
    if askMarginRows < gap && speed * (i.bandFrames + 2) < gap then none
    else some (min i.limit (max (b.keepTo i.view + reach) (i.scroll + speed * i.bandFrames)))
  else
    if b.keepFrom = 0 then none else
    let gap := i.scroll - b.keepFrom
    if askMarginRows < gap && speed * (i.bandFrames + 2) < gap then none
    else some (min (b.keepFrom - reach) (i.scroll - min i.scroll (speed * i.bandFrames)))

/-- The scroll to make a band at for a frame that waits: ahead of the scroll by the motion of
`bandFrames` frames, at most the keep reach (so the band still holds the scroll when it comes). -/
def leadTarget (i : Input) (v : Int) : Nat :=
  let lead := min (v.natAbs * i.bandFrames) (FrameCost.reach i.view)
  if v ≥ 0 then min i.limit (i.scroll + lead) else i.scroll - min i.scroll lead

/-- Per mille of the speed that a fling keeps from one frame to the next, at 60 frames a second:
0.998 per millisecond (UIKit's `UIScrollView.DecelerationRate.normal`) to the power 16.7 is
0.967. Chosen to match the platform, not fitted on a page. -/
def coastPerMille : Nat := 967

/-- The scroll motion of the next frame of a fling, after the finger leaves the screen with the
motion `v` (rows for each frame): `v` × 0.967, toward 0; 0 when it is below one row. The host
sends it as the frame's `delta` and stops when it is 0. -/
def coast (v : Int) : Int :=
  let m := v.natAbs * coastPerMille / 1000
  if v < 0 then -(m : Int) else (m : Int)

#guard coast 900 = 870 ∧ coast (-900) = -870 ∧ coast 1 = 0 ∧ coast 0 = 0

/-- A fling ends: the speed falls by at least one row a frame while it is above 0. -/
theorem coast_lt (v : Int) (h : v ≠ 0) : (coast v).natAbs < v.natAbs := by
  have hv : 0 < v.natAbs := Int.natAbs_pos.mpr h
  have : v.natAbs * coastPerMille / 1000 < v.natAbs := by
    unfold coastPerMille; omega
  unfold coast
  split <;> simp only [Int.natAbs_neg, Int.natAbs_natCast] <;> omega

def bandBytes (i : Input) (b : Band) : Nat := b.height * i.limits.rowBytes

/-- The bands to keep: the one shown, then the others in order of distance while each is at most
its own height away and the bytes stay in the budget (with room for a band asked for). -/
def keep (i : Input) (shown : Option Nat) (reserve : Nat) : List Nat :=
  let ok := (indexed i.held).filter fun (_, b) => usable i b
  let first : List (Nat × Band) := match shown with
    | some k => ok.filter (·.1 == k)
    | none => []
  let near := (ok.filter fun (k, b) => shown != some k && distance b i.view i.scroll ≤ b.height)
  let sorted := near.mergeSort fun p q => distance p.2 i.view i.scroll ≤ distance q.2 i.view i.scroll
  let step := fun (acc : List Nat × Nat) (p : Nat × Band) =>
    let bytes := acc.2 + bandBytes i p.2
    if bytes ≤ i.limits.budgetBytes then (p.1 :: acc.1, bytes) else acc
  let start := first.foldl (fun (acc : List Nat × Nat) p => (p.1 :: acc.1, acc.2 + bandBytes i p.2)) ([], reserve)
  ((sorted.foldl step start).1).mergeSort (· ≤ ·)

/-- The plan of one frame. When the page changes (`current` false) the held bands are old: render
at the scroll and release them all. -/
def plan (i : Input) : Plan :=
  let v := track i.velocity i.delta
  if !i.current then { display := .render, hold := [], ask := some ⟨i.scroll, true⟩, velocity := v } else
  let display := choose i v
  let shownBand := fun (k : Nat) => i.held[k]?
  let ask : Option Ask := match display with
    | .render => some ⟨i.scroll, true⟩
    | .wait _ _ _ => if i.pending.isSome then none else some ⟨leadTarget i v, true⟩
    | .band k _ =>
      if i.pending.isSome then none else
      match shownBand k with
      | none => none
      | some b => match nextTarget i b v with
        | none => none
        | some t =>
          -- a held band already keeps the target: nothing to ask
          if (i.held.any fun c => usable i c && c.keeps i.view t) then none else some ⟨t, false⟩
  let shown := match display with
    | .band k _ | .wait k _ _ => some k
    | .render => none
  let coming := match ask, i.pending with
    | some a, _ => some a.scroll
    | none, some p => some p
    | none, none => none
  let reserve := match coming with
    | some s => (band s i.view).height * i.limits.rowBytes
    | none => 0
  { display, hold := keep i shown reserve, ask, velocity := v }

/-! ## Cases

The numbers of `scroll_prefetch_test.ts`: a view of 1,000 rows, so the band reaches 512 rows on
each side and keeps 384 rows on each side (`reach`). Rows of 4,800 bytes (1,200 px). -/

private def lim : Limits := ⟨16384, 4800, 64000000⟩
private def at' (scroll : Nat) (delta velocity : Int) (held : List Band) (pending : Option Nat := none)
    (limit : Nat := 5000) (limits : Limits := lim) (current : Bool := true) : Input :=
  ⟨scroll, delta, velocity, 1000, limit, held, pending, 2, limits, current⟩

-- the band made at 2000: rows 1488 .. 3512, keep range 1616 .. 2384
#guard band 2000 1000 = ⟨1488, 2024⟩
#guard (band 2000 1000).keepFrom = 1616 ∧ (band 2000 1000).keepTo 1000 = 2384

-- speed: same direction averages, a turn takes the new motion, no motion halves
#guard track 0 24 = 24 ∧ track 24 24 = 24 ∧ track 24 120 = 72 ∧ track 72 (-30) = -30 ∧ track (-30) 0 = -15
#guard track 1 0 = 0

-- no motion: the band shows, nothing asked, the band is kept
#guard plan (at' 2000 0 0 [band 2000 1000]) = ⟨.band 0 512, [0], none, 0⟩
-- slow motion far from the edge (384 rows): nothing asked
#guard (plan (at' 2000 24 24 [band 2000 1000])).ask = none
-- slow motion 200 rows from the edge (inside the 256-row margin): the next band starts its keep
-- range where this one ends (2384 + 384 = 2768, keep range 2384 .. 3152)
#guard (plan (at' 2184 24 24 [band 2000 1000])).ask = some ⟨2768, false⟩
#guard (band 2768 1000).keepFrom = (band 2000 1000).keepTo 1000
-- fast motion (120 rows a frame) 300 rows from the edge: asked early (4 frames reach it)
#guard (plan (at' 2084 120 120 [band 2000 1000])).ask = some ⟨2768, false⟩
-- very fast motion (400 rows a frame): the target is where the scroll is when the band comes
#guard (plan (at' 2084 400 400 [band 2000 1000])).ask = some ⟨2884, false⟩
-- up: the keep range of the next band ends where this one starts
#guard (plan (at' 1800 (-24) (-24) [band 2000 1000])).ask = some ⟨1232, false⟩
#guard (band 1232 1000).keepTo 1000 = (band 2000 1000).keepFrom
-- a band asked for and not given: no second ask
#guard (plan (at' 2184 24 24 [band 2000 1000] (pending := some 2768))).ask = none
-- the band already reaches the page end: nothing asked
#guard (plan (at' 2184 24 24 [band 2000 1000] (limit := 2300))).ask = none
-- top of the page, going up: nothing asked
#guard (plan (at' 100 (-24) (-24) [band 0 1000])).ask = none
-- a held band keeps the target already: nothing asked; both are kept
#guard plan (at' 2184 24 24 [band 2000 1000, band 2768 1000]) = ⟨.band 0 696, [0, 1], none, 24⟩

-- past the keep range, in the band: the band still shows (no blank)
#guard (plan (at' 2450 24 24 [band 2000 1000])).display = .band 0 962
-- past the held band (2512 is the last scroll it fits): wait at its edge, 88 rows behind, and
-- ask now (urgent), 2 frames of motion ahead
#guard plan (at' 2600 120 120 [band 2000 1000]) = ⟨.wait 0 1024 88, [0], some ⟨2840, true⟩, 120⟩
-- the band asked for has come: it shows; the old one is kept (one band height away)
#guard plan (at' 2600 120 120 [band 2000 1000, band 2840 1000]) = ⟨.band 1 272, [0, 1], none, 120⟩
-- a fling past two bands: the band behind the motion is shown at its edge (the picture lags), not
-- the band ahead of the scroll (the picture would go ahead of it)
#guard (plan (at' 3400 900 900 [band 2000 1000, band 4200 1000] (pending := some 4200))).display = .wait 0 1024 888
#guard (plan (at' 3400 (-900) (-900) [band 2000 1000, band 4200 1000])).display = .wait 1 0 288
-- a jump of more than one view: render, urgent at the scroll
#guard (plan (at' 4000 2000 0 [band 2000 1000])).display = .render
#guard (plan (at' 4000 2000 0 [band 2000 1000])).ask = some ⟨4000, true⟩
-- no band held (first frame): render
#guard (plan (at' 0 0 0 [])).display = .render
-- release: a band more than its own height away is not kept
#guard (plan (at' 5000 24 24 [band 1000 1000, band 4400 1000, band 5000 1000] (limit := 9000))).hold = [1, 2]
-- budget: room for the band shown and a band asked for only (2 × 2024 rows × 4800 bytes)
#guard (plan (at' 2184 24 24 [band 2000 1000, band 1232 1000] (limits := ⟨16384, 4800, 2 * 2024 * 4800⟩))).hold = [0]
-- texture limit: a band taller than the host's texture is never shown
#guard (plan (at' 2000 0 0 [band 2000 1000] (limits := ⟨2000, 4800, 64000000⟩))).display = .render
-- the page changes (an animation runs): the held band is old; render and release it
#guard plan (at' 2000 0 0 [band 2000 1000] (current := false)) = ⟨.render, [], some ⟨2000, true⟩, 0⟩

/-- Says: when the page changes, no held band is shown or kept. Does not say: how the host knows
that the page changes (the `animating` and `animations` fields of the answer, and its own turns). -/
theorem plan_old (i : Input) (h : i.current = false) :
    (plan i).display = .render ∧ (plan i).hold = [] := by
  simp [plan, h]

/-- Says: a band shown by the plan fits the scroll, so the composite reads only band rows
(`composite_row_lt`). Does not say: that the band's picture is the page's (that is the engine's
answer for the band). -/
theorem choose_band_fits (i : Input) (v : Int) (k offset : Nat) (h : choose i v = .band k offset) :
    ∃ b, i.held[k]? = some b ∧ b.fits i.view i.scroll = true ∧ offset = i.scroll - b.top := by
  unfold choose at h
  dsimp only at h
  split at h
  · rename_i p found
    have keeps := List.find?_some found
    have mem := List.mem_of_find?_eq_some found
    simp only [List.mem_filter] at mem
    simp only [Display.band.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨p.2, mem_indexed _ _ _ mem.1, ?_, rfl⟩
    have tall : i.view ≤ p.2.height := by
      simp only [usable, usable.view_le, Bool.and_eq_true, decide_eq_true_eq] at mem
      exact mem.2.1
    simp only [Band.keeps, Bool.and_eq_true, decide_eq_true_eq] at keeps
    exact keep_fits p.2 i.view i.scroll tall keeps.1 keeps.2
  · split at h
    · rename_i p found
      have fits := List.find?_some found
      have mem := List.mem_of_find?_eq_some found
      simp only [List.mem_filter] at mem
      simp only [Display.band.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨p.2, mem_indexed _ _ _ mem.1, fits, rfl⟩
    · split at h
      · cases h
      · cases h

end L4Factoidal.FrameCost.ScrollPlan

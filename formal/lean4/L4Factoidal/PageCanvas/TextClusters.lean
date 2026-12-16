import L4Factoidal.Rendering.FontProvider
import L4Factoidal.Util.ArrayQSort

/-!
# Text clusters of measured canvas text (enhanced TextMetrics proposal)

The proposal https://github.com/fserb/canvas2D/blob/master/spec/enhanced-textmetrics.md adds
to `TextMetrics`: `getIndexFromOffset(offset)` (the string index of the caret position nearest
an x offset from the alignment point), `getSelectionRects(start, end)` (the rectangles that a
selection of the range covers, as the DOM's `Range.getClientRects()` gives them for the same
text) and `getActualBoundingBox(start, end)` (the ink box of the range). The WPT files are
`html/canvas/element/text/2d.text.measure.*.tentative.html`; tracking
https://github.com/danbri/factoidal-core/issues/1586.

A cluster is a run of glyphs with one source range (`Rendering.FontProvider.Glyph.clusterStart` to
`clusterEnd`, in code points), at its pen position. Indexes here are UTF-16 code units, the
indexes of a JavaScript string. Positions are CSS pixels from the alignment point, as
`measureText`'s `actualBoundingBoxLeft` is.
-/

namespace L4Factoidal.PageCanvas.TextClusters

/-- One cluster: its UTF-16 range, its pen extent and its ink box (`minX minY maxX maxY`,
`none` for a cluster with no ink, such as a space). -/
structure Cluster where
  start : Nat
  stop : Nat
  x0 : Float
  x1 : Float
  ink : Option (Float × Float × Float × Float) := none
  deriving Inhabited

/-- The UTF-16 offset of each code point index of `s` (one more entry than the code points:
the last is the length). -/
def utf16Offsets (s : String) : Array Nat := Id.run do
  let mut out : Array Nat := #[0]
  let mut at_ := 0
  for c in s.toList do
    at_ := at_ + (if c.val ≥ 0x10000 then 2 else 1)
    out := out.push at_
  return out

#guard utf16Offsets "ab" == #[0, 1, 2]
#guard utf16Offsets "🏁a" == #[0, 2, 3]

/-- The clusters of shaped text: glyphs in their order, those of one source range merged; the
pen starts at `origin`; `ink g` is a glyph's ink box at a pen x. -/
def ofGlyphs (glyphs : Array Rendering.FontProvider.Glyph) (scale origin : Float) (offsets : Array Nat)
    (ink : Rendering.FontProvider.Glyph → Float → Option (Float × Float × Float × Float)) : Array Cluster := Id.run do
  let mut out : Array Cluster := #[]
  let mut pen := origin
  for g in glyphs do
    let w := g.advance * scale
    let box := ink g pen
    let u0 := offsets.getD g.clusterStart (offsets.back?.getD 0)
    let u1 := offsets.getD g.clusterEnd (offsets.back?.getD 0)
    match out.back? with
    | some c =>
      if c.start == u0 && c.stop == u1 then
        let merged := match c.ink, box with
          | some (a, b, cc, d), some (e, f, gg, h) => some (min a e, min b f, max cc gg, max d h)
          | some x, none | none, some x => some x
          | none, none => none
        out := out.set! (out.size - 1) { c with x1 := pen + w, ink := merged }
      else out := out.push { start := u0, stop := u1, x0 := pen, x1 := pen + w, ink := box }
    | none => out := out.push { start := u0, stop := u1, x0 := pen, x1 := pen + w, ink := box }
    pen := pen + w
  return out

/-- `getIndexFromOffset`: before the first cluster 0, past the last the length; inside a
cluster its start up to its middle (inclusive), else its end. -/
def indexFromOffset (cs : Array Cluster) (len : Nat) (offset : Float) : Nat :=
  match cs[0]?, cs.back? with
  | some first, some last =>
    if offset < first.x0 then 0
    else if offset ≥ last.x1 then len
    else match cs.find? (fun c => c.x0 ≤ offset && offset < c.x1) with
      | some c => if offset - c.x0 ≤ (c.x1 - c.x0) / 2 then c.start else c.stop
      | none => len
  | _, _ => 0

theorem indexFromOffset_empty (len : Nat) (offset : Float) : indexFromOffset #[] len offset = 0 := rfl

/-- The x of the caret at index `i`: the start of the cluster that begins there, else the end
of the one that ends there, else 0. -/
def caretX (cs : Array Cluster) (i : Nat) : Float :=
  match cs.find? (·.start == i) with
  | some c => c.x0
  | none => match cs.find? (·.stop == i) with
    | some c => c.x1
    | none => match cs.find? (fun c => c.start < i && i < c.stop) with
      | some c => c.x0
      | none => 0

/-- `getSelectionRects`: `(x, width)` of each run of selected clusters that touch one another
(a cluster is selected when it overlaps `[start, end)`). An empty range is one rectangle of no
width at the caret of `end` (the DOM collapses a range whose end is before its start to its
end). -/
def selectionSpans (cs : Array Cluster) (start stop : Nat) : Array (Float × Float) := Id.run do
  if stop ≤ start then return #[(caretX cs stop, 0)]
  -- The wrapper has exactly Array.qsort's partition/tie behaviour, including
  -- unordered Float comparisons; its proved compiler replacement uses a worklist.
  let picked := Util.ArrayQSort.qsort (cs.filter fun c => c.start < stop && c.stop > start) (·.x0 < ·.x0)
  let mut out : Array (Float × Float) := #[]
  for c in picked do
    match out.back? with
    | some (x, w) =>
      if (c.x0 - (x + w)).abs < 0.01 then out := out.set! (out.size - 1) (x, c.x1 - x)
      else out := out.push (c.x0, c.x1 - c.x0)
    | none => out := out.push (c.x0, c.x1 - c.x0)
  return out

/-- `getActualBoundingBox`: the union of the ink boxes of the clusters that overlap
`[start, end)`, as `(minX, minY, maxX, maxY)`; all zero when none has ink. -/
def inkBox (cs : Array Cluster) (start stop : Nat) : Float × Float × Float × Float :=
  let boxes := (cs.filter fun c => c.start < stop && c.stop > start).filterMap (·.ink)
  match boxes[0]? with
  | none => (0, 0, 0, 0)
  | some b0 => boxes.foldl (fun (a, b, c, d) (e, f, g, h) => (min a e, min b f, max c g, max d h)) b0

private def abc : Array Cluster :=
  #[{ start := 0, stop := 1, x0 := 0, x1 := 10, ink := some (1, -8, 9, 0) },
    { start := 1, stop := 2, x0 := 10, x1 := 20, ink := none },
    { start := 2, stop := 3, x0 := 20, x1 := 30, ink := some (21, -9, 29, 1) }]

#guard indexFromOffset abc 3 0 == 0
#guard indexFromOffset abc 3 5 == 0
#guard indexFromOffset abc 3 6 == 1
#guard indexFromOffset abc 3 10 == 1
#guard indexFromOffset abc 3 (-4) == 0
#guard indexFromOffset abc 3 30 == 3
#guard selectionSpans abc 0 3 == #[(0, 30)]
#guard selectionSpans abc 1 2 == #[(10, 10)]
#guard selectionSpans abc 3 2 == #[(20, 0)]
#guard inkBox abc 0 3 == (1, -9, 29, 1)
#guard inkBox abc 1 2 == (0, 0, 0, 0)

end L4Factoidal.PageCanvas.TextClusters

# Native responsive image selection

Both the 0.38.1 Deno host and the BubbleWrap preview choose image sources in the
engine's nominal 1280 by 800 CSS pixel, 1× environment. W3C's homepage uses
360w, 580w, 920w and 1520w candidates and a 50vw/100vw sizes rule for three
photographic panels. At a 1280 CSS pixel viewport the 1× rule picks 920w and
a 2× viewport requires 1520w. This distinction applies to the photographic
panels. The hero, logo and several icons are SVG.

The native host supplies the initial physical window dimensions and scale.
Lean converts these into CSS pixels and passes them to the existing responsive
source selector. The resource inspection, script store warmup and page layout
read the same record, so a resize cannot leave layout requesting an image the
host never fetched. The selected source is retained until the next navigation.
Re-selecting and fetching on a resize or when moving between displays remains
open. Hosts that omit the field use the established nominal environment.

`WebRender.imageRequest_plain` proves that an image with neither a source set
nor a picture parent still uses its original source at density 1 for any
environment. A focused Lean check verifies the proof and the 1×/2× URL choices.
The regression guards in `WebDocumentTests` exercise the inspection and retained
store keys. Rust tests exercise the viewport transport through script layout and
resize. The full engine/package tests and a visual comparison remain pending.

SVG HiDPI rasterisation is a separate issue. The W3C hero names a 500 by 285
SVG; the existing inline-image redraw prepass only handles fixed CSS pixel boxes
and compares the raster against those CSS dimensions before device scaling.

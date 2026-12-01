# Native print plan

Foafnaut 0.38.0 already paginated and drew printed pages in Lean. Its
`native_print.ts` also picked raster dimensions and collected the page
buffers for AppKit. For [#1302](https://github.com/danbri/factoidal-core/issues/1302)
the native print operation retains Lean pagination and the existing AppKit
print operation. The Lean paper plan chooses the resolution, text scale
and printable area. The native-only layout request rejects a raster job
over 256 MiB before any page pixels are collected.

`rasterDimension_bounds` proves a raster side is between 1 and 4096 pixels.
`nativeRasterFits_bound` proves an admitted job's RGBA bytes fit the
budget. The isolated Lean 4.33.1 checks passed with the usual kernel
axioms. The complete renderer, print panel and multipage PDF replay
remain to be verified.

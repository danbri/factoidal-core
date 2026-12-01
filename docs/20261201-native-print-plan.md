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
budget. Both passed when checking the full `WebPrint` module with Lean
4.33.1. The raster bound uses `propext`, `Classical.choice` and
`Quot.sound`. The byte budget proof uses `propext`.

The Rust host reads the existing AppKit paper information and carries the
Lean page slices and pixels back through the system print bridge. A focused
probe against the signed Mac renderer at `0fd9e1fd8` used the existing
paper layout API and obtained two different page images through the
binary render ABI. The new paper-plan request, the complete print panel
path and a multipage PDF replay still need a matched build.

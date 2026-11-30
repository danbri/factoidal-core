# BubbleWrap scale on native windows

Foafnaut 0.38.0 sent the window's backing scale to the engine before painting
the page. BubbleWrap supplied it to the address bar only. On a 2× display
a 960 × 480 backing surface represented a 960 × 480 CSS viewport in
BubbleWrap. Page text and fixed lengths appeared at half their intended
size in the window.

BubbleWrap now reads the existing backing-scale field from the AppKit and
SDL bridges. Font planning, page rendering, script hit tests and script
layout use the engine's existing zoom fields. The window events and GPU
surfaces remain in backing pixels. The Lean theorem
`WebDocument.layoutInputs_ratio` states that integer backing scales
preserve the CSS layout inputs.

The package regression uses the same engine requests at 480 × 240 backing
pixels at 1× and 960 × 480 at 2×. A 60 × 32 CSS box covers 60 × 32 and
120 × 64 backing pixels respectively. Both hit tests resolve the same
node and the same CSS pointer coordinates. The script observes a
480 × 240 CSS viewport at 2× and a 640 × 320 CSS viewport after switching
to a 1× surface. The regression passed on an earlier Apple Silicon engine.
The same-commit package and the displayed macOS and Linux windows still
need verification.

[Native desktop host](https://github.com/danbri/factoidal-core/issues/1233)

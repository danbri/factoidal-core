# Find in the native browser

The window keeps one Find state between calls. Lean returns the edited
query, focus, zero-based match index, highlight inputs and whether the
browser should search or reveal a match. A tab switch or page commit
refreshes the whole-page count without scrolling to the first match.
The native host carries the commands and draws the resulting scene.

The Lean guarantees cover index bounds, an empty result at zero, keeping
the query when the bar closes, omitting matching when the bar is closed
and limiting reveal to the document's scroll range. The native fixture
checks the actual menu command, cross-inline and case-insensitive
matches, both directions of wrapping, a below-viewport match and Escape.
The matching engine and real keyboard replay are separate release
checks.

[0.38.1 Find sweep](https://github.com/danbri/factoidal-core/blob/bd0d78dd12ff727140262b5f88934c69d1f2d005/labs/demos/foafnaut/run_html.ts#L200)

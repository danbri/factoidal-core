# Native Demos and Stress indexes

The ordinary 0.38.0 Start and New Tab pages reached the local Demos
index. This restores that entry in the native browser. Lean reads the
existing Demos and Stress HTML and gives the two indexes native addresses
that history can replay. Start, New Tab and Settings links inside the
indexes go to the browser's built-in pages. Individual demos still
resolve against their published pages; packaging the demo assets is
separate work.

`desktopDemoIndex_only_indexes` states that a successful built-in
index response must name one of those two pages. Rust in
`native-desktop/src/main.rs` loads the HTML, URL and navigation base
from Lean. `navigation.rs` carries the two new built-in route labels.
No file-system or network request is needed to open either index.

The installed fixture checks the Start links, the route replies and
the packaged HTML and base. A visible default-launch replay should
open Demos, follow Stress and return using ordinary history.

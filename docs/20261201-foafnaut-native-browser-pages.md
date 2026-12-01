# Native new tab and browser demo pages

The behaviour baseline is [Foafnaut 0.38.0](https://github.com/danbri/factoidal-core/tree/v0.38.0).
The comparison source is `3c589d405`, which includes the offline Start and Home
restoration. Its new-tab command and toolbar button opened a blank document.
The packaged host dropped the SPARQL and WebAssembly destinations from Lean.

The browser now gives an untargeted new tab its bundled `newtab.html` and
focuses the address field. The Lean command and toolbar effect explicitly
choose the bundled page. Opening a link in a new tab and reopening a closed
tab retain their existing staging and restoration paths. The bundled page
keeps the baseline search, SPARQL and Wikipedia forms, uses the native Start
and Settings routes, and includes the existing Tone link added after 0.38.0.
The Demos, Particle Rex and Tone links use published addresses and require
connectivity.

SPARQL form and address routes use the existing Lean planner and sample graph.
Back and Reload retain the canonical local page type. The WebAssembly page
uses the existing WasmVM demo runner. Lean accepts only its two named, bundled
module assets. The host supplies the bytes of the named compile-time asset
and returns the HTML from Lean. No path from an address reaches file I/O.

`WebShell.desktopNewTab_replay` states the history classification and initial
address focus for the bundled new-tab route. `WebWasm.nativeDemoModule_known`
states the two allowed asset identifiers for any admitted argument.
The source includes both axiom reports. They need to be compiled in the
combined check. A Rust replay exercises the new-tab SPARQL form, Back and
Reload, allowed Wasm execution, and refused external and parent-directory
addresses. The selected source files passed rustfmt and `git diff --check`.
Native build, installed replay, and first-frame timings are pending. The Mac
was below the 4 GiB disk floor.

Rust changes are in `native-desktop/src/navigation.rs` for decoding the Lean
tab and route effects and applying address focus, and in
`native-desktop/src/main.rs` for opening the returned document and supplying
embedded sample bytes. The change adds no call to the ordinary document path
for tabs opened with a destination.

## Source review of assigned parity rows

| Row | Evidence in existing source or this batch | Remaining acceptance |
| --- | --- | --- |
| [2, pending address](https://github.com/danbri/factoidal-core/issues/1291) | `WebShell.PendingNavigation` and the installed pending-history probe exercise superseding and settling a load. | Visible delayed redirects, failure and Stop. |
| [3, Stop](https://github.com/danbri/factoidal-core/issues/1292) | `WebShell.navigationControl` provides the Stop action and pending state is held per tab. | Visible delayed link and address replays with Stop and tab selection. |
| [5, tabs](https://github.com/danbri/factoidal-core/issues/1294) | Tab navigation, title, selection and close are implemented. This batch restores the content of newly opened tabs. | Visible new-tab page and familiar tab shortcuts on the packaged app. |
| [6, gestures and reopen](https://github.com/danbri/factoidal-core/issues/1295) | Lean chooses link-gesture and reopen effects. Installed probes cover background opens and independent history and scroll on reopen. | Visible Mac gestures and reopened state. |
| [7, Find](https://github.com/danbri/factoidal-core/issues/1296) | The installed probe tests matching, wraparound, scroll reveal and Escape. The host currently keeps one search state for the window and resets it when leaving a tab. | Replay a switch while Find is active. |
| [8, Home and Settings](https://github.com/danbri/factoidal-core/issues/1297) | Offline Linux launch and toolbar Home passed. Installed tests cover typed Home, Settings routes and authority. | Native Mac application replay. [Offline result](https://github.com/danbri/factoidal-builds/actions/runs/46659273629) |
| [14, browser pages](https://github.com/danbri/factoidal-core/issues/1303) | About, View Source and search already work from normal built-in routes. This batch adds the SPARQL and Wasm entry paths. | Interactive FOAF graph, accessibility inspection document, and typed `:sparql-step` remain. |
| [16, history and launch](https://github.com/danbri/factoidal-core/issues/1304) | The X11 preview covered Forward, Back, Reload and address commits. Separate work owns CLI dispatch. | Focus restoration and current Mac package replay. |
| [30, trusted keys](https://github.com/danbri/factoidal-core/issues/1316) | Native bridges supply release and repeat data. The current host dispatches whole key presses only. | Port key phases, composition and release ownership, then replay real input. |
| [33, exceptions](https://github.com/danbri/factoidal-core/issues/1319) | The installed page-errors probe covers initial, timer and pointer errors and subsequent rendering. | Visible two-tab Console isolation. |
| [36, scrolling](https://github.com/danbri/factoidal-core/issues/1322) | The packaged keyboard-scroll probe uses the current Lean layout. `WebGesture` chooses the horizontal history action. | Physical trackpad drift and one action per swipe. |
| [39, zoom](https://github.com/danbri/factoidal-core/issues/1325) | Installed zoom and backing-scale probes exist, and the saved preference is wired. | Verify visible geometry, persistence and hit positions together. |
| [40, title and favicon](https://github.com/danbri/factoidal-core/issues/1326) | Installed probes cover live titles and admitted favicon ownership. | Visible icon, fallback and window title on Mac. |
| [43, context and selection](https://github.com/danbri/factoidal-core/issues/1328) | Installed probes cover Lean popup items and selection, and the host uses AppKit for the popup. | Visible Mac menu actions, copy and paste, pointer and click-after-scroll checks. |
| [44, external apps](https://github.com/danbri/factoidal-core/issues/1329) | Installed probe checks the confirmation and one-shot platform hand-off. | Visible confirmation and cancellation. |

The earlier installed and X11 results are indexed in the
[desktop migration checklist](20261130-bubblewrap-desktop-ts-checklist.md).

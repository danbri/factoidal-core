# Native Settings appearance

The Appearance section offers the Foafnaut 0.38.1 choices: Follow the
system, Light, Dark, Classic grey and Arcade night. The current choice is
marked in the Settings page. A physical click on this page or a typed
`:theme dark` applies the choice without adding a history entry. Bare
`:theme` keeps the earlier dark/light toggle.

Existing scheme parsing remains in Lean. A page's committed identity,
rather than its declared base URL, supplies the trust required by a theme
link. Lean rejects unknown choices and proves that an external page link
without a typed command cannot produce a preference effect. The effect uses
the existing JSON-LD Settings record under the profile lease; the guard
checks that the old search, zoom and script preferences survive a theme
write. BubbleWrap passes Lean's saved chrome theme back when drawing the
window and reloads it at startup. An explicitly disabled profile hides the
persistent appearance controls.

The theme applies to browser chrome. Follow the system retains the existing
Lean interpretation of the host's scheme hint and its current light
fallback. The native window bridge still has no operating-system appearance
notification. The webpage colour-scheme rules follow the existing renderer.

The complete WebState module and the Settings HTML definitions and guards
were checked under the shared Lean lock. The 22 Rust tests, warning-free
Clippy and nine 6ca980373 Apple Silicon engine compatibility tests passed.
With that engine, 50 alternating warm plain-page scene calls without the
theme field measured a 0.566 ms median and 0.579 ms p95. With the saved
default theme field, the median was 0.566 ms and the p95 was 0.581 ms. Default
scenes were byte-identical. Selecting Dark changed the scene. These samples
cover the renderer call; the profile is read once on startup and when
opening Settings. The new
`packaged_engine_persists_trusted_chrome_theme` test checks the integrated
routing, snapshot round trip, selected control and chrome scene after a
matching engine rebuild.

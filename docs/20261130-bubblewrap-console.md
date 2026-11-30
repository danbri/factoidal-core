# BubbleWrap page console

The native View menu and Option–Command–J on macOS, and Control–Alt–J on
Linux, use the existing Lean Console command. The existing “Partial page —
see console” link and the address `foafnaut:console` use Lean's built-in route.
The command toggles the Console for the displayed document. The route opens
it. Opening the Console displays an engine-rendered document inside the
selected tab. The same command returns to the selected tab's page.

Lean owns the record, open and toggle operations in `consolePage`. Rust
passes back the token Lean returned, gives the console HTML its own render
session, and keeps the page's session and history. Lean sorts entries into
the existing page and System display, escapes their text, and retains the
most recent 500 records with up to 2,048 characters per field. Page logs
and errors come from accepted script turns. The host also requests existing
Lean layout diagnostics on the first rendered frame of each document. Empty
turns skip the console call. Navigation to a new document replaces its
console; switching tabs retains each document's console. Find is suspended
while the Console is visible. Invoking Find returns to the tab's page.
Download saves and failures are System entries on the initiating document
when its navigation is still current.

Theorems cover the record bound, unchanged visibility when recording, and
two toggles restoring the state. The module guards cover the closed render
path and the escaped display of page warnings, script errors and System
diagnostics. The existing direct console render request remains available
to the older host.

On the exact 6ca980373 Apple Silicon engine, 50 alternating cold plain-page
renders per configuration measured a 9.998 ms median and 10.093 ms p95
before adding the first-frame diagnostics request, and 9.991 ms median and
10.133 ms p95 with the request. These are engine-call timings on plain HTML.
They exclude GPU presentation and compare the affected request against the
previous request using the same engine.

On the combined controls tree, 22 Cargo tests and Clippy passed. Nine
compatibility probes using the exact 6ca980373 Apple Silicon renderer passed
for transport, address controls, tabs, wheel scrolling, backing scales,
pending navigation and script exception recovery. The ignored
`packaged_engine_console_draws_diagnostics_and_restores_page` test requires
the matching rebuilt engine. It checks the menu action, visible console
scene, document isolation, and the original render, script session and
history after closing. Numbered direct console routes and the old
cross-tab chooser remain follow-up work.

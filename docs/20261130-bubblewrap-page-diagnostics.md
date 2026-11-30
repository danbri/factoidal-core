# BubbleWrap page exceptions

The Apple Silicon `6ca980373` preview exited with status 1 when a harmless
local page threw an uncaught startup exception. The same engine returned a
valid script reply with a live session, timing state and page `errors`.
The desktop now accepts that reply, keeps rendering, and emits one JSON
diagnostic record if the engine supplies errors. Headless `--check-file`
includes the engine's diagnostics with the render receipt. The retained
script reply preserves the engine's `logs` and `errors` classification.

The host checks the reply shape before using it. Engine-reported call
failures and malformed script replies still fail. Explicit script smoke
checks continue to require an error-free fixture. This is a Rust boundary
change and adds no Lean claims.

Verification used Apple Silicon and the `6ca980373` package with matching
host and engine markers and all 75 file checksums verified. With that engine,
the patched host completed the same `--check-file` input with exit status 0,
5,588 scene floats and the expected diagnostic. A native-engine fixture
also checked a throwing startup, a later timer-driven DOM mutation, a
throwing pointer-down handler and the pointer-up mutation and render.
The unit test exercised eight malformed reply fields. The 17 ordinary
Rust tests and all-target Clippy passed. This fixture used headless engine
calls, so it leaves displayed-window acceptance for the joined package.

[Desktop migration](https://github.com/danbri/factoidal-core/issues/1233)

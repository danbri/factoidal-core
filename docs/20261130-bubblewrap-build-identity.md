# BubbleWrap version and About page

The standalone launcher and the macOS app launcher accept `--version`.
They ask the loaded Lean renderer for its own release, source commit and
build time without opening a window. The package build supplies the
desktop source commit and version as host facts. Lean checks those facts
for a mismatch and writes the explanation if they differ.

Typing `about:foafnaut` opens the engine's built-in About document through
ordinary navigation. The engine reports the same build there and labels
the desktop source separately. Lean classifies the internal page when
Back, Forward or Reload encounters it.

A headless Apple Silicon test drove the address field and Return, loaded
the real About document and rendered a frame. Its release and source ID
matched the packaged renderer's `engineBuild` response. Both generated
launchers reported identical output from a path with spaces. The test
deliberately paired different host and engine commits and saw both IDs
in the Lean mismatch explanation. The focused Lean history guard,
shell syntax and Clippy passed. The matching signed package still needs
its own replay.

Twenty interleaved cold process renders of the same ordinary local
fixture used the same 6ca renderer and produced identical JSON before
and after. Times in milliseconds were p50 345.35 to 345.46, p95 347.22
to 347.71 and p99/max 353.35 to 348.82. The version and About renderer
calls are only made when requested.

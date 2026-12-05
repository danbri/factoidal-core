# Keep input geometry current when a deferred image arrives

This follows the [default-input session repair](20261205-native-default-input-session.md).
A scriptless page can now acquire its editing session before its deferred images
finish. The image loader updated the document used by rendering, while that
session retained its older layout request and image-key list. A subsequent DOM
geometry read could therefore describe the fallback image after the renderer
had already laid out the decoded image.

The repair sends the owning session its current document layout when an image
batch actually changes that document. It uses the existing Lean layout-update
contract and the normal presentation turn. It creates no resize event and adds
no request to unchanged steady frames.

## Source path and ownership

[`LateImages.advance`](../labs/demos/foafnaut/native-desktop/src/document.rs)
already checks both session identity and navigation generation before consuming
an image transfer. A successful installation updates the owning `Document` and
returns `changed=true`. Its existing byte/deadline limits and generation checks
are unchanged.

[`Tab::refresh_document_layout`](../labs/demos/foafnaut/native-desktop/src/main.rs)
is called after that change. It derives the current page viewport from the tab
and browser, assembles the current document resources with
`Viewport.apply_script_layout`, completes a presentation turn, and observes the
returned wake/presentation state, commands, title, errors and Console output.
It returns immediately if the tab has no session. The caller uses the owning
tab, including when an image finishes on a background tab.

The refresh is immediate. It does not retain a pending layout value that a
later resize could make stale. In particular, an old scale cannot be queued and
then reinstalled after a newer viewport has already reached the session.

[`WebScripts.takeLayout`](../labs/demos/foafnaut/WebScripts.lean) replaces a
changed layout request before setting the session's measurement function.
`staleReads` drops the retained geometry and increments its version, so the next
read uses current resources. Existing `takeLayout_start` and `takeLayout_absent`
theorems describe the start and absent-field cases; this Rust wiring adds no
Lean definition, theorem or proof escape hatch. Those theorems do not prove
that a host supplies the right owning document, which is why the integration
regression exercises the real image transfer and session reads.

The host supplies **zero additional elapsed milliseconds** for this resource
turn. That does not require the engine's returned clock to equal an earlier
host receipt. Due work and built-in operations may consume engine instruction
time, and the host must observe the returned clock normally.

## Regression executed against the compiled engine

[`late_image_session_tests.rs`](../labs/demos/foafnaut/native-desktop/src/document/late_image_session_tests.rs)
uses a scriptless page containing an image and a standalone input. It starts
the editing session through the production lazy starter, then obtains the
image's rectangle through the existing in-process WebDriver Find Element and
Get Element Rect commands. It does not call Execute Script or add an author
script or event handler. No WebDriver listener is opened.

The transfer uses the real `LateImages.advance` path. It preserves the external
image key obtained from engine inspection, replacing only the transport URL
with a deterministic data URL for a one-pixel PNG. It therefore opens no image
network socket. Attempts using another session or the wrong navigation
generation must leave the document unchanged.

For each sequence, the test first forces the session to retain the fallback
geometry. After image installation it requires a fresh render to have different
geometry while the session still reports the old rectangle. Only then does it
call the production refresh and require the session rectangle to equal the
fresh render. The two passing sequences produced these sizes in CSS pixels:

| Sequence | Cached fallback size | Fresh render after installation | Session after refresh |
| --- | --- | --- | --- |
| Initial 480 × 240 viewport at 1x | 120 × 38.4 | 120 × 120 | 120 × 120 |
| Resize to 640 × 360 at 2x, then image completion | 109.7142855 × 38.4 | 80 × 80 | 80 × 80 |

All rectangles were at `(0, 0)`. The second sequence also checks that the real
resize changed the initial fallback width before image completion. The final
80-pixel image width agrees with one quarter of the new 320-CSS-pixel viewport.
The original script session remains the same, and the observed engine clock
does not move backwards.

### Numerical and clock boundaries found while running the harness

The first attempt compared unrounded WebDriver numbers with the render's JSON
layout numbers and failed on `38.400000000000006` versus `38.4`. The renderer's
[`boxesJSON`](../labs/demos/foafnaut/WebRender.lean) uses `Float.toString`, which
the verified Lean 4.33.1 runtime implements using `snprintf("%f")`: six fractional
decimal digits. The harness now projects the WebDriver rectangle to device
coordinates, applies that exact six-decimal representation, parses it back and
converts it to CSS pixels. It then compares the resulting rectangles exactly.
There is no epsilon or broad relative tolerance. The stale/fresh inequality is
checked after this same projection, so rounding alone cannot satisfy it.

A second attempt incorrectly required the old host Wake clock to remain equal
after the refresh. The WebDriver getter had already moved the engine's clock
from 1 to 2 without returning a normal Wake receipt. This follows
[`LeanJS.Session.run`](../formal/lean4/L4Factoidal/WasmVM/Hosts/LeanJS.lean), which
accounts for the built-in getter's instructions through
[`ScriptClock`](../formal/lean4/L4Factoidal/WasmVM/Hosts/Page.lean). The harness now
requires a nondecreasing observed clock and unchanged session identity. It adds
no extra callback or preflight turn to force an artificial equality. Neither
harness correction changed the refresh implementation or the Lean engine.

## Recorded result and limits

The final regression passed both sequences in one test: **1 passed, 0 failed**,
0.39 seconds of test execution. The full Cargo invocation, including its
incremental test compilation, took 2.294 seconds. It used the verified engine
built from clean commit `e7f83b8b58415bdee803258e8b1551306af577b0`, SHA-256
`8c591649116033c7a87a7fab7536fcd1b95589ca926fdb52c9a8c17b0f0229a4`, with its
38 verified font assets. The Rust checkout contained the navigation extraction
and this repair; its Lean sources were unchanged from that engine checkpoint.

Run the focused check from `labs/demos/foafnaut/native-desktop`:

```sh
FOAFNAUT_TEST_ENGINE=/absolute/path/to/libweb-render.so \
  cargo test --locked --offline \
    packaged_late_images_refresh_default_input_geometry_and_current_scale \
    -- --ignored --test-threads=1 --nocapture
```

This is evidence for resource ownership, retained-session geometry, current
scale and the Rust-to-Lean update path. It does not create a native window,
exercise a GPU presentation, measure individual refresh latency, close a
browser parity acceptance row, or establish a displayed frame rate on an
iPhone, iPad or Mac.

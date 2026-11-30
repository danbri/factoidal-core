# BubbleWrap binary page and chrome scenes

The render-plan probe now makes a layered request through the existing
`web_session_call_bin` symbol and checks Lean's offscreen plans for both scenes.
Normal desktop launch and redraw still use the current single-scene path.

The packet adapter checks the little-endian lengths and four-byte alignment,
validates the relative section spans, and checks the page and chrome scene
dimensions and section references. It retains the Lean header and borrows the
four full scene sections directly from the C allocation within a callback.
The guard calls the existing `web_render_free` once on success, a malformed
packet, or a consumer error. Layout sections, patch data and kept responses are
outside this first adapter's request shape.

The synthetic tests cover packet shape, ownership and Lean errors. An
Apple Silicon test reads actual packets from the signed e63b44d44 renderer
and checks both offscreen plans. This verifies the reused binary ABI and scene
shape. The new Lean scroll receipt round-trip and retained-texture compositing
still need testing together with a matching package.

# Native link hit testing by frame token

Clicking whitespace on the W3C technical reports index caused the signed `e63b44d44` desktop build to exit. It sent the entire link-region list from the rendered frame back to Lean before the first hit test. The list exceeded the existing 1 MiB decoder limit. The same input-independent error can occur when clicking an actual link on a sufficiently large page.

The native host requests an opaque token for each frame and publishes it only after presentation succeeds. It supplies the previously presented token when requesting a new frame. For a press or release it submits the token and two coordinates to the same Lean session. The link gesture, destination and tab decision still come from Lean. The host does not parse link regions or raise the decoder limit.

Twenty-six ordinary native host checks passed. Installed-engine tests for pointer routing, scrolling, switching tabs and Console now exercise the frame tokens and require a matching renderer. The token path does not add a native ABI symbol. Other desktop paths can still use their existing interface.

The first integrated Linux build reached the full `WebDocument` module and rejected the indentation of the uncached plain-frame call. The corrected branch places both final arguments under the call. A bounded Lean check of that exact extracted branch passed. The full renderer and its installed package still need their own results.

The hosted installed tests of `fea918cce` passed 20 probes. The wheel probe confirmed the offset and link hit, then failed its old requirement for identical frames immediately after scrolling back to the top. That frame now draws the scroll indicator. The updated probe verifies that the indicator is present on the wheel frame and that a subsequent untouched frame matches the original. This is an assertion change. The running `b9952236f` renderer build can still verify the click fix, and the updated probe needs a matching installed replay.

# BubbleWrap trackpad history on Mac

The second half of migration checklist row 36 uses the AppKit scroll packets already emitted by the window bridge. BubbleWrap collects both axes in backing pixels. It sends the cumulative CSS-pixel motion and end-of-gesture flag to the existing Lean `gesture/wheel` operation. Lean supplies the transient chrome hint and decides whether the normal Back or Forward history command should run. Momentum and cancellation never issue a history command. Gesture state is cleared when a tab or document changes, or when the window moves to a display with a different backing scale. Pure vertical phases preserve batching across the queue.

The existing `WebGesture.wheel_navigates` theorem bounds commits by the horizontal threshold and dominance over the vertical axis. `wheel_vertical_never_navigates` excludes predominantly vertical motion. The Rust wire and history application are tested with an Apple Silicon fixture against the packaged 9254b5ea9 Lean renderer. It passed both directions, hints while in progress, cancellation, momentum, the system preference flag, vertical rejection, and preservation of the committed URL until the normal history effect is applied. The focused replay took 0.15 seconds. A separate batching test confirms that unfeatured vertical samples remain in one batch and the first horizontal packet is processed in order. A new packaged before/after latency measurement remains pending.

## Physical trackpad acceptance

Use the signed candidate containing this wrapper on a Mac with a trackpad. In macOS System Settings, open Trackpad and More Gestures, then choose the two-finger scroll setting for **Swipe between pages**. Use an isolated browser profile and navigate the same tab to two distinct pages from the existing local browser acceptance fixture. The test needs a history entry in each direction at the appropriate step.

1. Swipe horizontally far enough to go Back. Check the Lean-drawn hint while the gesture is active, the first URL after release, and the second URL after a Forward swipe.
2. Try a short swipe, then a mainly vertical scroll and its momentum. Check that the address and history remain on the current page and ordinary vertical scrolling still works.
3. Turn off **Swipe between pages**, repeat both directions and check that the address remains on the current page. Restore the previous system setting after the test.

No physical AppKit input or Linux touchpad mapping is covered by the synthetic transcript.

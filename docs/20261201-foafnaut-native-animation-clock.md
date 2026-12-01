# Native animation clock

[Desktop animation acceptance](https://github.com/danbri/factoidal-core/issues/1320)
uses the timed SVG scene from the 0.38.0 desktop baseline. The same
`WebPaint.state` evaluates the animation. Its single-scene reply now
includes the running flag when requested and when animations are present.
`withNativeAnimation_static` states that the receipt leaves the response
unchanged when the plan contains no animations.

In Rust, `main.rs` retains a monotonic clock for each presented animated
document and asks for another frame while the engine's receipt is active.
The clock resets on navigation and the host only schedules animation frames
for the visible foreground document. `window.rs` reads visibility from the
existing platform surface state. The host sends timestamps. Lean computes
the timing curves, animation state and pixels.

The installed fixture exercises a static page and samples a running SVG
animation at the start, midpoint and end. Compiled and visible checks are
pending. SMIL triggered by page clicks and page reduced-motion parity
remain in the acceptance issue. No full build has been launched for this
follow-up.

# Native pointer feedback

[Native context and pointer acceptance](https://github.com/danbri/factoidal-core/issues/1328).
The 0.38.0 host used `WebShell.pointer` over the visible window controls and
page links. Both current platform bridges still expose the cursor effect.
The Rust desktop host had no call to that effect.

`WebDocument.nativePointer` applies the same Lean policy to the frame token
that the window reported as presented. Hit testing uses the existing
retained link regions. The host carries the cursor code to the platform
bridge, and asks again after a new presentation when the position is known.
This keeps the arrow, hand or I-beam current as the page scrolls under a
stationary pointer.

`WebDocument.nativePointer_without_frame` states that the cursor is an arrow
without chrome or a presented token. The axiom report is in the source.
Existing packaged context and scroll replays now check the address I-beam,
link hand, whitespace arrow and the cursor transition after a scroll.
The native changes are in `main.rs` for presented frame and input delivery,
`navigation.rs` for the short cursor request, and `window.rs` for the
existing AppKit and SDL cursor call. The platform call runs only when the
code changes.

Rust formatting and diff checks passed. The Lean proof, packaged assertions,
visible cursor and before/after input timings still need checking.

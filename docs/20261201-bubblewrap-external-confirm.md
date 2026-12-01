# BubbleWrap confirmation for external programs

[Checklist item 44 and the BubbleWrap migration](https://github.com/danbri/factoidal-core/issues/1233).

The legacy Deno viewer selected an Outside page for `mailto:`, `tel:` and `sms:` and remembered
its origin in a `WeakMap`. The existing native `ng_open_url` bridge only accepts HTTP(S).
BubbleWrap can now show the same Lean-written confirmation for the three external schemes.
Ordinary HTTP(S) links and typed web addresses still load in the Foafnaut tab.

`WebRoute.nativeOutsideOpen_exact` proves that an open effect contains the exact canonical
external address from a committed confirmation. A different target, missing confirmation or
unactivated call yields no open. The browser only supplies that provenance for a document
built by `desktopOutsidePage`. Native pointer down and up must hit its button in the presented
frame, with a primary follow gesture. Scripted actions, typing and history can show the page
ahead of confirmation. They do not activate its button. The host consumes the document's
provenance before handing the URL to the OS. Another click on that same committed instance
cannot open it again. Back, Forward and Reload reconstruct the page and require a new press.

The bridge checks visible window and main-thread conditions, then gives the URL to
`NSWorkspace` or `SDL_OpenURL`. The narrow `ng_open_external` entry preserves the older
HTTP(S)-only `ng_open_url` ABI. It is looked up only when an effect is dispatched.
The window loop supplies no activation while measuring or while a replacement page is pending.

The standalone Rust test mocks the OS effect and checks exact bytes, forged provenance,
mismatched URL and replay. The packaged test exercises the presented link frame, a fresh
Lean-generated page, middle-click denial, one primary release and a replay, with a mock
handler. Run it with `FOAFNAUT_TEST_ENGINE` set to the matching patched native renderer and
`cargo test --locked packaged_engine_external_program_requires_a_committed_confirmation -- --ignored`.
Pinned Lean checked the full `WebRoute.lean` and `WebShell.lean` on the corrected
`c61bec1d3` baseline, and the exact changed document wire declarations in a focused
harness. `nativeOutsideOpen_exact` reports
`[propext, Classical.choice, Quot.sound]`. The exact proof assumes the host passes
committed page provenance and genuine pointer input. The 33 standalone Rust tests and
Clippy passed. The macOS bridge built with the native package flags and exported both
entry points. A Linux bridge probe forwarded the exact bytes to a mock SDL handler and
refused unsupported schemes, background calls and offscreen calls. The packaged Rust
test reached the new engine operation on the earlier signed `ce808489` Mac preview and
correctly failed there because that library predates the operation.

A full packaged replay and idle timings are pending. No real OS handler was invoked.

The first exact Linux packaged replay used a 480 × 240 fixture viewport.
The confirmation link began at y=311. The typed hit operation correctly
returned null at the off-screen click point. The fixture now uses a
480 × 480 viewport and verifies that its input coordinates hit the
expected link on the presented frame before testing which clicks open
the external application.

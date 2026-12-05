# BubblePopKit native core

This crate contains portable Rust host infrastructure used by the existing
Foafnaut desktop browser and UIKit host. It depends on `std`, `serde` and
`serde_json`. It contains no platform window, dynamic-loader, filesystem,
network or GPU-backend code. The same code can be compiled for Apple, Android,
Linux and other Rust targets with these dependencies.

Browser behaviour and UI remain in the shared Lean engine. This crate currently
owns the common C ABI session and reply lifetimes, the binary frame envelope,
the scene wire type and the device-limit values supplied to render planning.
It also carries the Lean first-presentation input reducer's raw events and
the presentation clock/animation receipts used by the browser frame loop.
The sibling `native-renderer` crate owns the common GPU executor. Browser
navigation and tab orchestration are still being moved behind this shared
boundary.

## Linkage and ownership

A platform constructs `SessionApi` from the matching `web_session_new`,
`web_session_free`, `web_session_call`, `web_session_call_bin` and
`web_render_free` exports. The desktop loader obtains these from its native
library. UIKit supplies statically linked symbols. `SessionApi::new` is the
unsafe trust boundary: the functions must meet the documented C allocation
contract and remain executable for the table's lifetime.

Each owned `Session` borrows the table, releases its handle once and requires an
exclusive borrow for calls. A reply owns its engine allocation independently of
the session and retains the table until it is released. JSON decoding errors,
engine refusals, binary consumer errors and callback unwinding all release the
answer. `with_frame` lends packet bytes to a callback without a complete packet
copy. The existing UIKit C query interface can explicitly transfer a text
answer to its Objective-C consumer, which calls `web_render_free` once.

`frame_packet` reads the envelope produced by `WebDocument.packAnswer` and
retains the full JSON metadata. Its section views borrow the original answer.
Lengths and padding bounds are checked before allocating the section table.
The scene conversion supplies raw words to the GPU adapter; that adapter still
validates the scene ABI and finite float values before requesting a render plan.
No layout, navigation, origin policy or animation decisions are duplicated here.

`ScriptPresentation` maps monotonic host time to the engine's clock, retains
sampled animation values across answers that omit them, and carries the
engine's next wake time. Hosts using its `compositor:true` presentation request
must send its frame fields on render requests too. Lean chooses between its
compositor snapshot and layout animation paths; the Rust type does not make
that decision. `FirstFrameInput` similarly transports the existing raw native
event ABI to the Lean admission reducer without reimplementing its policy.

## Checks

Run from this directory:

```sh
cargo fmt --check
cargo clippy --locked --all-targets -- -D warnings
cargo test --locked
```

The tests cover packet bounds, metadata preservation, binary/JSON scene
equivalence and session/reply ownership. They use a deterministic C ABI test
double. They do not establish an engine build, GPU output, a platform browser
build or device frame rates. Those checks belong to the native browser and
device acceptance runs using the same engine revision.

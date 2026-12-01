# CSS imports through BubbleWrap

The desktop supplies linked stylesheet bytes to Lean and asks Lean which
`@import` resources are missing. BubbleWrap uses the existing subresource
transport to obtain those bytes and returns them under the requested URLs.
Lean applies each sheet in cascade order and owns the conditions, media,
cycle detection and import depth. The host shares the navigation deadline
and byte budget and remembers attempted transfers for this page. A missing
import leaves the page available. The resolved stylesheet set also supplies
Lean's background-image and font requests.

The test uses the signed 0.39.0 Apple Silicon renderer and a native host built
from this source. It admits a nested CSS import, refuses a malformed inline
resource alongside it, and checks that the resulting render commands change.
All 50 Rust tests, including the installed-engine and loopback tests, passed.
Clippy passed for all targets. A page without an import issues no import
transfer. A page with a linked sheet is inspected with its contents.

The implementation uses the existing `Rendering.ImportTree` path and its
checked `sheetsOf_length`, `lackingOf_length` and `walk_no_imports` properties.
The packaged test covers the host round trip. Live redirected CSS, dynamic
imports and resource character decoding remain on the migration checklist.
[Migration checklist](https://github.com/danbri/factoidal-core/blob/63f3e6df1/docs/20261130-bubblewrap-desktop-ts-checklist.md)

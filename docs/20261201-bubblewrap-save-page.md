# BubbleWrap Save Page As

[Checklist item 13 and migration issue #1233](https://github.com/danbri/factoidal-core/issues/1233).

On macOS, the existing File menu and Command-S reach Lean's Save Page As action.
Lean suggests a safe filename from the final document URL's decoded last path segment.
It also selects which source the host will save. The native save panel grants authority
over its returned destination, including a replacement the user confirms. Cancellation
makes no file-system change. The host syncs owner-only staged bytes and atomically renames
them over the selected leaf. The rename replaces a symlink leaf without writing to its
target. A failed write or rename removes the staging file.

Like the Deno host, BubbleWrap saves the original representation for a fetched or
opened document, or the UTF-8 source for a browser-generated document. In a Save-capable
window the host compares the received bytes with the decoded text once. When they match,
it uses the existing String. A fixture tested a 1 MiB UTF-8 source and retained zero
extra heap bytes. The optional buffer occupies 24 inline bytes on Apple Silicon. Only
source changed by decoding, such as Windows-1252 or a stripped UTF-8 BOM, keeps the
original bounded vector. Load paths without browser chrome and headless loads continue
to discard the received buffer. Linux has no native save panel in either host.

`WebDocument.pageSaveName_safe` reuses `Net.Subresource.safeName_safe` and proves
that every suggestion is a nonempty leaf with no leading dot or forbidden character.
The focused exact declaration and wire check reports `[propext, Classical.choice, Quot.sound]`
and covers an encoded slash, backslash, NUL and space, a root path, and original versus
UTF-8 source effects. Rust tests use a mock panel to check cancellation, binary equality,
overwrite, permissions, sibling isolation, failed staging and symbolic link behaviour.
The packaged replay uses a local Windows-1252 source and generated UTF-8 document with a
mock panel. It runs with `FOAFNAUT_TEST_ENGINE` set to the matching renderer and
`cargo test --locked packaged_engine_preserves_original_and_generated_source -- --ignored`.
Pinned Lean checked the exact changed declaration and wire branch against the cached
filename helpers, whose declarations are identical at `c61bec1d3`. The 35 standalone
Rust tests, formatting and Clippy passed. The existing signed Apple Silicon preview
passed the command and local-file routing test. The separate packaged source test reached
`pageSavePlan` on that preview and was refused because the preview predates the operation.
The AppKit bridge built with the package flags and returned no grant without a window.

Exact patched package replay remains pending. PDF and printing are separate checklist work.

The combined preview keeps the viewport and navigation generation together
on the normal window load. Save capability travels independently, and
the source bytes remain part of the same committed document as the late
image plan. The AppKit panel uses the window's existing retained library.
The pinned kernel checked the combined document and the Save Page wire
fields, including an encoded separator and original versus UTF-8 source.

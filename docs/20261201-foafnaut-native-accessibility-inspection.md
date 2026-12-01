# Native accessibility inspection page

[Built-in page migration](https://github.com/danbri/factoidal-core/issues/1303).
Foafnaut 0.38.0 used the current document and renderer session to open
`foafnaut:accessibility`. The native browser already sent the current
accessibility tree to the OS on request. Its normal navigation route for
the inspection document had no loader.

The desktop route now asks the same engine operation for the HTML view
using the current document, effect commands, held resources and viewport.
Lean allocates a per-tab history address for each snapshot and formats the
content with `HTML.AccessibleTree.viewPage`. Native snapshots show up to
1,024 entries and are limited to 512 KiB of generated HTML. A limit outcome
has a page message. The ordinary OS tree and Hub views are unchanged.

`WebShell.desktopInspectionNext_fresh` proves that the new numeric ID is
greater than the IDs parsed from the currently held history. The published
guard checks the URL spelling and history classifier. The browser stores
the HTML bytes only while the originating tab's history contains the
snapshot address. Ordinary navigation to an inspector URL captures the
current document. History Back, Forward and Reload can recover a retained
snapshot. The host cannot use a direct URL to look up another tab's data.

`WebShell.desktopInspectionPage_bounded` proves the size bound on the
returned HTML, including the refusal page. The tree walk uses the
existing renderer constraints. This does not bound the time for a real
inspection, which still needs a visible measurement.

The Rust changes are in `native-desktop/src/main.rs` for asking the
current session and loading the returned browser document, and in
`native-desktop/src/navigation.rs` for retaining immutable snapshot bytes
against the engine's committed history. The packaged regression test uses
a live script to change an accessible name, then checks that the local
inspection shows the changed, escaped name and that a different tab or
direct route cannot retrieve the frozen snapshot.

The focused checks compiled the changed `WebRoute` and `WebShell` modules
against the warm imports. Both new theorems reported `propext`,
`Classical.choice` and `Quot.sound`. macOS `cargo check --tests --locked
--offline`, Rust formatting and Git whitespace checks passed. The full
renderer and visible desktop replay remain in the combined check.

# Bundled native start page

[Acceptance items 8 and 41](20261201-foafnaut-parity-acceptance.md) start
from `v0.38.0`. The Deno launcher used `pages/start.html` for a normal launch
without a URL. Both 0.39.0 and 0.40.0 native launchers opened `about:blank`.
The existing start page is byte-identical to the file at `v0.38.0`.

`WebShell.desktopStartSource` reads that same bundled file. Lean routes
Settings to the native Settings page and gives Demos and Stress tests their
published URLs. The offline test page appears without a transport request.
The two indexes and their demos still need offline packaging and replay.

Lean classifies `foafnaut:start` as a built-in page. The theorems
`WebShell.desktopHomeRoute_start` and `WebShell.desktopStart_history`
cover Home and classification for history replay. The installed-renderer
probe checks source, a rendered scene, Reload and typed Home. The visible
launch, toolbar Home, test-link and reduced-motion replays remain due.

Rust changes are in `native-desktop/src/main.rs`, which requests and carries
the URL and document bytes from Lean to the existing window and page loader,
and `native-desktop/src/navigation.rs`, which admits the `start` page
discriminator on the existing native effect interface. The host uses the
same loader for startup and Reload. The start address, HTML, link targets,
Home and history classification come from Lean. Protocol code is untouched.

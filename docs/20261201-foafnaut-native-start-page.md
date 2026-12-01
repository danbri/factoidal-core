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

## Installed offline replay and launch presentation

The Linux archive for `0fd9e1fd8` launched without arguments in an
isolated network namespace with only a down loopback device. Screenshots
show the bundled page after launch and after clicking Home, with local
Settings opened by typing between those actions. The first successful
cold software-GPU frame took 9.6 seconds from frame preparation. An
earlier run timed out before recording a first frame. [Offline replay and premerge](https://github.com/danbri/factoidal-builds/actions/runs/46659273629) ·
[First attempt](https://github.com/danbri/factoidal-builds/actions/runs/46658712842)

The launch presentation patch reuses `WebShell.splashNodes`; the native
frame reports whether those nodes are present. `startupSplash_finished`
states that Lean contributes no splash nodes once the selected duration
has elapsed. Rust queries AppKit's reduced-motion preference in
`window.rs`. In `main.rs` it sends the preference and elapsed time to Lean
and schedules new presentations while Lean reports splash nodes. The timer
starts with the first presentation. Headless checks skip the splash, and
the frame protocol stops asking about it after the final tick. Compiled
renderer checks and visible macOS verification remain due for this patch.

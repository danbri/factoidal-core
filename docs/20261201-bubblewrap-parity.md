# BubbleWrap parity preview, 1 December

The first integrated preview `0eb20528f4f6` restores page Fetch and XHR,
nested CSS imports and resource encoding, native keyboard scroll and text
zoom, AppKit history swipes and cancellation of scripted primary link clicks.
It also carries the per-tab history and scroll regression. All 30 ordinary
Rust tests and Clippy passed. The unchanged paint-count check passed against
the signed renderer at 14,693 items and 411,148 floats for the current status
note, and 703 items and 19,668 floats for the default page.
[Apple Silicon package](https://github.com/danbri/factoidal-builds/actions/runs/46548012938)
· [Linux preview](https://github.com/danbri/factoidal-builds/actions/runs/46548082664)

The next preview adds form POST, live-DOM link activation and modifiers,
classic dedicated worker entry loads, approved worker redirects and Mac
Open File from an explicit chooser grant. Its combined Rust host passed
Clippy, 30 ordinary tests and 23 applicable headless tests against the
signed 0.39.0 renderer. These include streaming form redirects,
selected-file history, tab open, switch and close, and distinct tab scroll
and history state. New engine interfaces require the source-matched
renderer and their own packaged tests.

The first Linux preview passed 30 additional probes against its exact
packaged renderer and both paint budgets. The visible replay stopped before
browser launch because the guest could not import a Python test fixture.
The fixture permission repair reuses the exact package.
[Visible Linux replay](https://github.com/danbri/factoidal-builds/actions/runs/46553313316)

The expanded source adds local address-bar search, native text selection,
and the classic worker import and sandbox checks. Lean builds the Settings
search section, authorises provider changes from Settings or a typed
command, and constructs search routes. The existing private profile
preserves the provider between launches. A new profile keeps typed queries
local. Searching the profile reuses its current snapshot without a write.
With browser state disabled, a choice lasts for the window and lives only
in memory. Settings and typed navigation use the same current choice.
The installed probe checks persistence, local results, an explicit choice,
and refusal of the same choice presented by a remote document.

The child preview source also restores the Mac context popup and View Source.
The popup displays only Lean-provided actions, and source previews stay in
their own tab’s memory. The same candidate retains native Open File, local
search, text selection, trackpad history and settings. Scoped Lean checks,
Rust and Clippy checks, and the AppKit bridge build passed. Replays against
the earlier signed renderer checked passive source text, page selection,
Open File and trackpad history. The matching renderer and installed popup
and source-tab fixtures still need the exact preview build.

Frame activation, module graphs, Linux file choosing, relative local
subresources and physical hardware replay remain open. This checkpoint
continues the full recorded migration queue.
[Migration checklist](https://github.com/danbri/factoidal-core/blob/63f3e6df1/docs/20261130-bubblewrap-desktop-ts-checklist.md)

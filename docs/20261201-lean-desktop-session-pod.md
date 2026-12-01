# Desktop session and pod actions in Lean

The 0.38.0 desktop took a snapshot of the tabs' URLs, titles and scroll
positions, plus the active index. It scheduled the latest snapshot after
one second. With the explicit `--restore-session` launch option it reopened
the saved URLs in order. The old launcher did not apply the saved title,
scroll or active index when reopening.

The native profile transaction now uses the existing `stateSession` writer
and exposes that same ordered, opt-in restore list. Without a restore
request the Lean transaction returns before decoding the snapshot and the
Guest adapter skips storage reads. With a restore request Guest reads
only `session.jsonld`. The native event and launch hooks still need to
supply save and restore requests. Their scheduling and window behaviour
need an installed macOS replay.

The old typed `:pod URL` command maps to the existing profile effect and
its `stateSettings` writer. Lean checks the same HTTPS or loopback HTTP
root and trailing slash as 0.38.0. A link from ordinary web content cannot
trigger the typed action. The root selected for a future sync is read
from saved Settings. The existing Lean merge plan omits the per-device
session. The remote transport and control remain pending.

The focused Lean check covers the saved session round trip and opt-in,
the typed-only pod action, a preserved theme, refused cleartext remote
and accepted loopback roots, and exclusion of the session from sync.
Lean checked the opt-in and typed-only theorems. No Rust files changed.

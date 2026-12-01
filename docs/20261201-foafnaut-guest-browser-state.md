# Browser state over the private Guest client

[Private Guest migration](https://github.com/danbri/factoidal-core/issues/1300)
uses the same bookmark, history and Settings document plans as `WebState`.
The privileged `WebGuestState` module consumes those plans with the linked
fixture's existing `NativeGuestClient.Profile`. It supplies typed LWS
operations to the in-process client, whose transport has the one logical
private origin and no socket listener.

An edit reads just the named JSON-LD resource. Creation uses the
Lean-planned parent path and slug. A replacement is conditional on the exact
strong ETag from the resource read. A 412 propagates as a failed edit so a
caller can reread and merge. Container traversal uses the existing LWS
client's pagination. The adapter filters the listing to browser-state
paths and finite direct data resources before assembling the existing
browser page input. The page never receives directory or key capabilities.

`WebGuestState.listedPath_rejects_other_authority` states that a listing
entry at another authority cannot become a local profile path, for any
parent. It relies on the existing private client's target rule. This
theorem says nothing about file permissions or package binding. Guards
cover the Settings path, a bookmark inside a different directory and a
traversal path. The private fixture at `e0bc2a870` independently exercised
the native callbacks, encrypted restart, and denial of network access.

The first adapter checkpoint did not change browser startup. The native
linkage and profile attachment follow below. A configured client for a
remote pod remains part of the same acceptance item.

## Native renderer boundary

The native shared library links `web_guest_shim.c` and a native-only Lean
closure. The ordinary desktop document dispatcher, the Wasm renderer
and the command-line renderer have no Guest imports or exports.
`web_guest_state_open` needs a live callback table with the current ABI
version, a leased Rust directory context, and the stable seed region.
JSON never supplies a callback, path capability, token or endpoint.
`web_guest_state_call` uses the same opaque handle for the typed browser
operations. It accepts an OS time as seconds for LWS and milliseconds
for browser records. Closing the Lean state must precede dropping the
table and its exclusive file lease.

The production C shim and the earlier linked fixture share the exact
file and entropy marshallers. Both passed Clang C11 syntax checks with
warnings treated as errors. A synthetic Lean 4.33.1 ABI exercise linked
the production C bridge and passed open, bounded entropy, file-effect row
transfer, a read after open, error handling and close. That exercise used
the same exported argument types and synthetic callback values. It did
not link the production Lean Guest closure. The native package test
covers the real Rust lease, an attempted raw LWS operation, a bookmark
and visit, restart, and rejection of a Guest operation by the ordinary
document dispatcher. That test still requires a matching package.
The browser profile attachment and old snapshot import follow below.
Listener inspection and production timings remain due.

## Native profile attachment and migration

The native browser `ProfileStore` now lazily opens and shares one Guest
handle across its tabs and pending navigation. Its normal Settings,
bookmark, visit, saved-view and local search paths still consume the
ordinary `WebState` model. The new privileged adapter uses that model
to choose a write path, reads only that resource, applies the same merge
to the exact current body, and conditionally writes it with its ETag.
The browser never supplies an endpoint or raw HTTP operation.

The host holds both the previous native snapshot lock and the Guest file
lease for the handle's lifetime. This prevents a concurrent writer from
changing the old native profile during migration. The bridge copies its
callback table. Rust keeps the context on a stable allocation and closes
the Lean handle before releasing either file lease. Failure to acquire a
lock or import the snapshot disables the profile for that process with
a Guest unavailable error. There is no writable fallback to the old
profile or another implicit destination. An explicitly no-state browser
opens neither lease.

The previous private `bubblewrap/state.json` is read and never renamed,
removed or modified. Lean validates the complete bounded snapshot before
writing. Each destination resource update is durable. If an import
stops partway, a new browser launch reruns the checked merge with the
same source. A destination can hold a subset of imported records until
a later launch completes the merge.
No prior Deno LWS directory or remote pod is imported by this path.
Each launch still validates the existing old snapshot when present.

A dedicated packaged fixture creates a previous profile through the
existing snapshot transaction, opens the real Guest-backed profile,
verifies the bookmark and a persistence round trip, refuses a second
writer, and compares the old file byte for byte. No package replay or
timings are recorded here. Clang and Rust formatting checks are source
checks. The synthetic Lean/C ABI exercise checks table ownership across
open, import, read and close without testing any LWS behaviour.

## Second parity block integration

This storage branch starts from `8fa6bf0c5745`. Guest transactions use
the same `WebState.profileTransaction` response fields as that block.
The installed fixture now checks that migrated script mode and encoding
are both read, that a subsequent change to each is retained through
reopen, and that the independent cookie lease can coexist with Guest
profile custody. The prior source snapshot is still compared byte
for byte. The native Cookie profile keeps its separate legacy
`cookies.txt` path and lock.

Source checking used the existing Mac Rust target cache in a separate
checkout. The installed renderer replay still needs the exact combined
package. The private Lean closure and runtime linkage must be checked
together before the Guest backend ships.

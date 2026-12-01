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

The browser still uses the existing profile backend. Remaining work is to
link a production native-only C shim, close each Lean profile before
releasing its Rust file lease, select the privileged backend from the
ordinary browser profile entry points, and verify import of legacy
resources. A configured client for a remote pod is a separate part of
the same acceptance item. No runtime, timing or package claims are made
for this adapter alone.

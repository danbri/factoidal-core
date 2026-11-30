# Native lifecycle for the private Guest pod

The native-only `Wasm.Ops.NativeGuestPod` module opens a sealed local LWS
profile behind a directory the host has already leased. It accepts a
generated local owner identity, a private storage key and an explicitly
configured issuer with its public keys. `newGuestMaterial` delegates
the identity and storage key to the existing did:key and LWS storage-key
generators, with independent host entropy. Guest is the account label
at this boundary. The low-entropy account pair does not authenticate an
LWS request.

Lean reuses `lwsOpen`, `lwsLoad`, `lwsStepWith`, `lwsRead` and
`lwsPersist` for the startup, request hydration and file effects. The
typed file plan keeps the existing operation order and binary region.
The host supplies bounded read bytes, entropy and durable file effects.
The façade serialises requests per handle and releases a changed response
after persistence. If the host fails an effect, the in-memory handle
closes and the next caller must reopen the durable generation. The
existing close operation also cancels a loading storage handle.

This module does not open sockets or register a browser-facing API.
OS directory ownership and the lifetime lease, storage and issuer key
custody, issuer routing or refresh, and browser call sites remain host
integration work. The app can use a new private pod directory and the
separate read-only legacy exporter once it has a destination migration
policy. The current native profile and legacy pod are outside this
change. Ordinary browsing imports no new code from this module.

Lean checked `checkedPlan_keeps_bytes` with standard axioms only. On
Apple Silicon the test harness used an in-memory file host, actual
native HACL cryptography and issuer-signed test Bearer tokens. It
checked unauthenticated and other-agent refusal, exact UTF-8 resource
bytes, stale ETag refusal, sealed reopen, wrong storage-key refusal,
loading cancellation, and close/recovery after an injected write
failure. No profile belonging to a real person was read.

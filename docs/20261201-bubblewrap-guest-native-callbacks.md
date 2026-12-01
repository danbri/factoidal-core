# Private native Guest file callbacks

The native desktop library can borrow an already opened `GuestFiles`
lease as a versioned C callback table. The table carries the opaque lease
context and three callbacks for bounded reads, ordered file plans and OS
entropy. Paths and file data use length-delimited UTF-8 and binary spans
respectively. Reads distinguish an absent file from a failed operation.
The ordered plan names write, append, remove and rename operations.
The Rust callback checks its typed input before applying the existing file
host's complete path and byte-range checks. The host's key record and lock
are reserved. Errors carry a status code and no sensitive file or key data.

The table borrows one exclusive lease. Calls are synchronous and serial,
and any eventual Lean handle must close while that lease and table are
still live. This checkpoint does not expose an engine function accepting
the table, add a call to the renderer JSON dispatcher, open a socket, or
read a current profile. The ordinary profile continues to use its
existing snapshot transaction.

## Checks

Seven Apple Silicon synthetic tests passed with networking denied, including
malformed effect, null-span and ordered binary-plan tests at callback entry.
The C11 header compiled for Apple Silicon and the freestanding Linux
x86-64 target with warnings treated as errors. An Apple Silicon C caller
used that header to call the Rust table and checked the version, binary
write/append/read, absent file and entropy on a synthetic directory.
Clippy passed for the exact Guest source with the native package's
dependency versions.

## Standalone linked fixture

The Apple Silicon fixture drives the existing Lean client through the
C callback bridge and the actual Rust file host. It creates and reads
one bookmark with a typed LWS operation, closes the Lean profile before
releasing its Rust lease, checks that the retired capability rejects
another effect, and reopens the same exact UTF-8 body and ETag. A synthetic
legacy snapshot is compared byte for byte. The process runs with networking
denied.

Run from the repository checkout using the retained Lean and Cargo caches.

```sh
FOAFNAUT_GUEST_LEAN_BUILD=/path/to/formal/lean4/.lake/build \
CARGO_TARGET_DIR=/path/to/existing/native-cargo-target \
FOAFNAUT_LEAN_LOCK=/path/to/leanlock.sh \
bash labs/demos/foafnaut/native-desktop/fixtures/guest/verify-macos.sh
```

The fixture requires a compatible Lean module cache, the cached HACL
archive and the generated Ed25519 and ChaCha20-Poly1305 wrappers. The
script compiles only four Guest-specific Lean modules from source and the
fixture's own boxed calls. It links a standalone test plugin, exports only
the six generated test symbols, and puts its synthetic profile and build
outputs in a fresh temporary directory.

## Next integration

1. Add a native-only Lean/C shim next to `web_render_shim.c` and link it in
   the native branch of `build-web-render.sh`. Keep its symbols and
   capability separate from WebDocument, WebSession and their request
   dispatch. The privileged host owns the explicit lease and stable seeds.
   Its C/Lean handle should wrap `NativeGuestClient.openProfile`, with
   `FileHost` closures forwarding only the three callback effects. Pair a
   successful open with `NativeGuestClient.close` while the callback and
   file lease are still live. Check the ABI version before invoking a
   callback. Turn absent reads into `none` and any failure into an IO
   error so Lean closes a failed operation before reopen.
2. Give the privileged native profile adapter typed bookmark and history
   operations. Reuse the resource naming, page generation, JSON-LD and
   merge rules in `WebState.lean`. Keep its millisecond visit time separate
   from the issuer's seconds clock. Fetch a resource and preserve its
   exact strong ETag for updates, passing 412 back through Lean for an
   explicit reread and merge. A failed Guest open must leave its disk
   unchanged apart from the effects already accepted by Lean.
3. Test the linked capability before making any profile selection
   available. Use a synthetic fresh directory, real native cryptography
   and a denied network sandbox. Exercise persistence across reopen,
   key refusal, partial-effect recovery and a failed callback. Confirm
   that a page cannot reach the reserved logical origin or invoke the
   native capability, and inspect the process for new TCP, UDP or Unix
   listening endpoints. The standalone fixture now covers linked disk
   effects and ordered close on Apple Silicon. Repeat the acceptance on
   the packaged native capability when it exists.
4. Review the integration at the current native `profile.rs` transaction,
   search and visit entry points, their `main.rs` browser routes, and the
   `settings.rs` preferences calls. Keep normal startup on the existing
   profile until the capability and data migration are complete. A future
   migration uses a separate explicit source and destination, with the
   old profile available for recovery.

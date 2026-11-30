# Native Guest file and key custody

The Rust file host opens `guest-pod` beneath the existing native
`bubblewrap` profile directory. The caller derives that directory from
the native OS user-data location. The host holds a private directory
descriptor and an exclusive lease for the life of the Guest handle.
Nested operations use descriptor-relative opens with no symlink
traversal. File checks require owner-only permissions and regular,
single-link files. On macOS, access-granting extended ACLs are also
refused.

A fresh directory gets one versioned, atomically written 0600 seed
record. Its independent OS-random regions supply the Lean did:key,
storage and issuer generators. The file host refuses a missing key
record when durable pod data already exists. It also refuses a malformed
record. Fresh request and nonce entropy comes from the OS separately.
The seed record is protected by the OS account and is not exposed to
LWS plan actions. The sealed data and its OS-private seeds live under
the same profile, so this does not provide a separate external vault.

The host mirrors the existing LWS plan operations, retaining their
order and binary slices. A bounded read distinguishes bytes from a
missing file. A plan checks all names and ranges before action. Writes
sync the temporary file before a sibling rename. Appends sync the
journal, and directory changes sync their directory. On an error after
a partial disk effect, the existing Lean lifecycle closes the handle
and reopens the on-disk generation.

Five Apple Silicon tests passed, including the extended ACL check.
The same Rust source passed all four applicable tests on arm64 Linux
in the existing Rust image with networking disabled. Cargo formatting
and Clippy passed. Tests use synthetic directories. The module has no
socket, renderer service or active `ProfileStore` caller.

The next app seam can keep a `GuestFiles` lease beside the opaque Lean
profile handle. Its private ABI needs only a bounded read callback, an
ordered plan callback and an entropy callback. Open receives the three
seed regions once, then the browser can submit typed Lean LWS operations
through the native handle. Frozen previews use their existing profile
path.

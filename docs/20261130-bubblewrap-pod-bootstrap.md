# Private native pod selection

BubbleWrap uses the trusted Settings form's `storageRoot` effect to select
an endpoint. Lean validates and canonicalises the address using
`WebPodEndpoint`. A successful selection can be read back by the same
validator. Blank input selects Built-in Guest. The engine returns a versioned
record containing only the canonical root. The read answer gives the
configured root and origin, or the Guest mode when no record exists.

The native host keeps `pod-selection.json` in its private `bubblewrap`
profile directory, separate from `state.json` and the Guest pod directory.
It holds the existing profile lease across the read or write. It reads a
bounded, owner-only, regular file with no symlink or hard-link aliases.
Replacement writes a new private file, syncs it, renames it into place and
syncs the directory. A reader already holding the old descriptor can finish
reading the complete previous record.

The form remains disabled until the native backend consumes the selection.
The `podSelection` engine operation validates supplied bytes, and the
native bootstrap performs filesystem operations only. It leaves the synced
Settings and Guest objects alone and opens no network connections.

The complete Lean endpoint and host contract modules passed scoped checks.
They prove that a successful choice can be re-parsed from its canonical
address and that the endpoint query requires no host capabilities.
Lean guards exercise canonical round-trips, the default and explicit Guest
choice, malformed records and remote HTTP rejection. Three offline Rust
profile tests passed, including mode, separate paths, old-descriptor atomicity,
symlink and hard-link rejection. Clippy passed. The packaged probe
`packaged_engine_persists_only_the_canonical_pod_choice` requires the rebuilt
engine and uses only a temporary directory.

# Native Foafnaut cookie persistence

[Migration item 19](https://github.com/danbri/factoidal-core/issues/1306)
tracks cookie handling against the Foafnaut 0.38.0 host. That host loaded
`cookies.txt` from the profile root and used the existing Lean wire
operations to write only unexpired persistent cookies.

The native window now reads that same profile file before its initial
navigation. Lean uses `Cookies.Jar.ofWire`, `Cookies.Jar.persistent` and the
native jar bound to read either the legacy decimal-header representation
or the current escaped `CJ2` format. Lean writes the same `CJ2` format as
the Deno baseline's `keep` operation. An invalid field is handled by the
existing wire decoder. Expired and session cookies never enter the restored
jar. Private/no-state runs and headless engine checks use only memory.

Rust keeps the process-scope jar across tabs. The profile host holds an
advisory writer lease for the life of the native browser, checks profile
and cookie file permissions, and replaces the file atomically with a
mode-0600 copy. A second native process keeps its own in-memory jar if the
writer lease is held. A lazy disk writer coalesces changes for one second
and flushes the last update on normal close. It handles only bytes from
Lean. The non-native legacy host does not coordinate with the native lease.

`L4Factoidal.Net.NativeHttpCookies.persistentWireJar_no_session` uses the
existing `Cookies.persistent_no_session` theorem. It states that every cookie
in the filtered and bounded jar has an unexpired expiry. It does not prove
that the filesystem obeys the host's permission checks or that an
interrupted process flushes its last update.

The packaged regression writes pre-CJ2 cookie wire to a private profile,
sends HTTPS effects through the native navigation interface, closes the
writer, and opens the same directory with a fresh engine. It covers
restoration of the old format, retention of an admitted Max-Age cookie,
absence of session and expired cookies after restart, private mode and
lease contention. It still needs to run with the combined installed
candidate, followed by the visible two-run receipt and the full role and
redirect matrix. The exact local snapshot check here was Rust formatting
and Git whitespace validation. No build, timing or Lean axiom output is
recorded from this Mac below the local disk floor.

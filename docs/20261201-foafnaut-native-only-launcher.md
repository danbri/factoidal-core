# Native-only Foafnaut launcher

The npm launcher selects a verified BubbleWrap package on Apple Silicon
macOS and Linux x86-64. Plain `foafnaut`, `--update`, `--latest`, `--which`,
`--list` and `--version` use the same managed release selection on both
platforms. Mac development builds use `--bleeding-edge`. An extracted native
package can be selected explicitly through `FOAFNAUT_NATIVE_PACKAGE` or
`nativePackage` in the launcher configuration.

The old Deno option, package lookup, installer, environment overrides and
app-specific argument forwarding are removed. Old browser binaries are
invoked directly from their marked packages when comparing desktop parity.
The existing `--native` spelling is accepted as an alias for plain launch.
The existing `--browser URL` spelling and a plain URL both open a window
with browser controls.

The launcher tests exercise Mac and Linux package selection, download
integrity, provenance, no-network launch and rejection of the Deno option
even with an old application installed. This change touches JavaScript
packaging and tests. It adds no Rust or Lean behaviour. [Migration item 47](20261201-foafnaut-parity-acceptance.md)

## Command-line address routing

The launcher forwards web arguments without classifying a URL by
regular expression. The native browser passes the argument to the
same Lean `shellRoute` request used by the address bar. That supplies the
resolved URL for an initial network load. The existing `--file` path
supplies the local-file grant. The launcher retains OS path conversion
and recognition of an explicitly named existing local file.

Rust changes are in `native-desktop/src/navigation.rs`, which submits the
same route request as the address field and carries the URL reply, and
`native-desktop/src/main.rs`, which sends that URL to the existing
startup loader. The installed check exercises a bare host, a qualified
address and refusal of a file URL submitted as a web address.

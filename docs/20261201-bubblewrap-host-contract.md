# BubbleWrap document host contract

The 0.39.0 Apple Silicon and Linux x86-64 packages use the same Rust
document adapter and different native window bridges. The Lean checker now
recognises `bubblewrap-macos` and `bubblewrap-linux` as separate targets
with the shared session call, font and image byte exports, and document
decode. The legacy `macos` target still names the Deno desktop host and the
`linux-window` id retains its earlier declaration. The operation and trace
field lists are unchanged.

Each BubbleWrap model grants GPU window presentation, input, page and
resource transport, font file access, profile storage and clipboard. Page
Canvas/WebGPU and printing are separate from the declared window capability.
The two targets permit the document trace's `address` field for shell
actions and `liberal` for remote document requests. This records the shared
field vocabulary, which is coarser than admission of a particular request.

`L4Factoidal.HostContract.bubbleWrap_relax` proves that lookup under either
BubbleWrap name yields exactly those two fields. Lean reports `propext`.
`L4Factoidal.HostContract.bubbleWrap_trace_no_hostCors` proves that a call
in a conforming trace for either declaration cannot carry the host CORS
relaxation. Lean reports `propext`, `Classical.choice` and `Quot.sound`.
The latter theorem assumes the given trace conforms to the declaration
and concerns the calls it contains. Runtime evidence depends on how the
host records its calls and on the engine enforcing the policy.

With Lean 4.33.1, the two HostContract modules, the required JSON modules
and `WebHostContract.lean` checked against this source under the shared
lock and a 1.5 GiB Lean memory cap. The guards exercised the two new
target lookups, window and page graphics capability separation, an
accepted session call through the JSON entry point, forbidden CORS
delegation, missing print capability and rejection of a session symbol
for the legacy macOS target. The four Deno source-contract checks passed.
The premerge directory inventory check passed against the exact 102
component directories. A walk of 478 project modules in the Dataflow
report input closure found no HostContract dependency. The runtime is
unchanged.

The existing trace test uses legacy hosts. A follow-up should record one
bounded BubbleWrap fixture through the Rust session and byte entry points,
including the native link hit and navigation steps. Review how that trace
accounts for per-session history and for operations such as
`nativeLinkHit`, which the current common operation list does not cover.
The package checks establish running examples of the documented platform
features. The synthetic traces exercise the checker.

[Host-contract work](https://github.com/danbri/factoidal-core/issues/458) ·
[Native desktop migration](https://github.com/danbri/factoidal-core/issues/1233) ·
[0.39.0 Apple Silicon installed checks](https://github.com/danbri/factoidal-builds/actions/runs/46540236702) ·
[0.39.0 Linux visible controls](https://github.com/danbri/factoidal-builds/actions/runs/46540236794)

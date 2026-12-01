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

The existing multi-host trace test still uses legacy hosts. Package
checks exercise the released platform features separately.

[Host-contract work](https://github.com/danbri/factoidal-core/issues/458) ·
[Native desktop migration](https://github.com/danbri/factoidal-core/issues/1233) ·
[0.39.0 Apple Silicon installed checks](https://github.com/danbri/factoidal-builds/actions/runs/46540236702) ·
[0.39.0 Linux visible controls](https://github.com/danbri/factoidal-builds/actions/runs/46540236794)

## Recorded Apple Silicon package fixture

The fixture in `labs/demos/foafnaut/native-desktop/fixtures/host-contract`
runs the signed 0.39.0 host's existing `--check-file` entry point. A small
test relay forwards calls and return pointers to the sealed renderer
dylib. It passes fixture data over a private pipe with a 16 MiB
transcript limit. The receipt keeps operation names, viewport, relaxation
field names and SHA-256 digests. It drops the raw data. The run uses a
temporary home and no window or server.

Tested archive SHA-256
`7c9b6f165fb5a3f53fc1aaf1f995ea0216743920f520b6f9a56953121ed4c2b2`,
host and engine commit `79361b6b828c8c90ee7235ab7949bf66a88810de`.
The fixture checked the sealed archive and its manifest against the
extracted files, the code signatures, and the release build identity.
The direct and relayed host runs returned identical output, with one
script log, zero script errors and 7,528 scene floats. The relay recorded
one document session and nine calls in order: decode, inspect,
scriptPlan, bundledFonts, fontBytes twice, scriptSession, bundledFonts
and render. The current Lean checker accepted all nine. A synthetic
control that added `hostCors` to the recorded render was rejected.

Run the recorder from the repository root, supplying an already
extracted Apple Silicon package and its independently verified archive:

```sh
python3 -I labs/demos/foafnaut/native-desktop/fixtures/host-contract/record.py \
  --package "$PACKAGE_DIR" --archive "$ARCHIVE" --sha256 "$ARCHIVE_SHA" \
  --core "$CORE_SHA" --work "$NEW_WORK_DIR"
```

Run the checker using Lean 4.33.1 with the current `WebHostContract`
olean and its imports in `LEAN_PATH`. From `formal/lean4`, the local
shared-build command is:

```sh
probe=../../labs/demos/foafnaut/native-desktop/fixtures/host-contract
~/working/foafnaut-tools/leanlock.sh "$PWD" "$(command -v lean)" \
  -M 1536 -R "$probe" --run "$probe/check.lean" "$NEW_WORK_DIR/trace.json"
```

This is a single-host trace of the local document pipeline through the
released host and engine, checked against the new model by a separate
Lean process. It does not exercise image transfers, sockets or TLS,
window input, multiple sessions or rendering to a visible surface.
Its SHA-256 digests serve this trace, independently of the legacy
harness's digest algorithm. The next fixture should record a visible
navigation and classify the native link hit operation before checking
that trace.

[Published Apple Silicon archive](https://github.com/danbri/factoidal-builds/releases/tag/build-79361b6b828c-foafnaut-native-darwin-arm64)

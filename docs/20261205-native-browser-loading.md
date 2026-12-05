# Shared native browser loading and document inputs

5 December 2026. Continuing the existing browser reconciliation in
[the draft branch](https://github.com/danbri/factoidal-core/pull/1437) and
[the native browser work](https://github.com/danbri/factoidal-core/issues/1233).

## What the extraction changes

The shared browser controller already represented navigation, history and
tabs, but the code that loaded its destinations and prepared document
requests still lived in the desktop executable. Reimplementing those steps
in each mobile adapter would recreate the divergence this branch is meant
to remove.

The desktop browser now consumes two reusable Rust modules in
`bubblepop-native-core`: `loading` and `document`. These carry the existing
Lean operations, owned request/reply continuations and prepared document
fields. Lean continues to decide URLs, origins, redirects, POST rewriting,
DNS address admission, cookies, script startup, download classification,
layout and page content. This change adds no Lean policy or renderer path.

| Responsibility | Shared Rust code | Platform adapter |
| --- | --- | --- |
| Request/answer/cancel lifecycle | `TransferJob`, owned `WireRequest`/`WireReply`, terminal states and existing bounds | Monotonic deadline fact; actual socket, TLS and HTTP-codec execution |
| Session and document ownership | Retained `SessionId`, document generation and a distinct per-job identity | Keep the native engine on its existing owner lane; supply the live session |
| Navigation and resource results | Existing start/answer JSON, final URL/type/headers, inline-body decoding and Lean download effect | Selected-file capabilities, content decoding, resource installation and persistence |
| Streaming download | Header-level `CompletedTransfer`/`TransferHead` | Existing `StreamBody`, `DownloadWriter`, staged-file completion/failure and socket disposal |
| Cookie envelope | Explicit `NetworkSession` contract; reject mismatched replies before querying it | Existing current jar, wall-clock facts, profile persistence and failure handling |
| Document fields | Borrowed `DocumentInputs` for JSON requests, binary request preparation and session layout | Own original source and loaded resources, enforce budgets, execute ABI calls |

The desktop loading and document implementations delegate through these
modules. There is no second loader with different page rules. Networking,
filesystem access, native codecs, image/font installation, profile locks and
window systems remain outside the portable crate.

## A reply has an owner and a particular job

The previous private desktop key contained the native session pointer,
document generation, Lean continuation ID and step. Two assumptions needed
to become explicit before exposing that key to independent platform callbacks.
An allocator can reuse a session pointer after destruction. Navigation and
subresource tables also have separate numeric ID sequences, so two concurrent
operations can have the same numeric ID and step in the same document.

Each owned native session now receives an opaque allocation-backed `SessionId`.
Retained owners and tickets keep that identity allocation alive; later native
handle reuse cannot give a replacement session the same identity. Each loading
job has its own additional retained identity. The reply check includes session,
document generation, job, ID and step. The public reply constructor consumes
the corresponding ticket. Late, duplicate, cross-tab and cross-job replies are
rejected before the network-query adapter can change cookie state.

An external Rust/Wasm adapter may mint one fresh identity per owned engine
session and retain it for that lifetime. The identity is not permission to
call a native handle. Native `Session` remains non-`Send` and non-`Sync`, with
exclusive borrows for calls. Wire tickets contain owned values and identity
tokens, without native session borrows, sockets or HTTP-codec handles.

The desktop accessibility cache now retains the same `SessionId` instead of
the native pointer. Closing and replacing a page session therefore asks Lean
for a complete tree and retires the old platform objects, even when the new
session reports the same numeric layout serial. Same-session unchanged and
scroll-only updates keep their previous reuse rules. Retaining the identity
does not keep a closed native session alive.

Cancellation revokes the local outstanding ticket before attempting the engine
query. If that query fails, the job stays terminal and retains the exact
cleanup ID for a retry on its original session. Query errors and malformed
control replies cannot be resumed as partially consumed operations. A completed
result can be taken only once. The host must still abort/drop its outstanding
I/O; dropping the complete engine session releases its own continuations.
The shared code does not promise that a platform DNS call already executing
can be interrupted immediately.

## Preserve bytes, streams and existing bounds

The continuation retains the existing 64-step limit. The adapter supplies
whether its monotonic deadline has passed. Buffered reply lengths are checked
against the existing request limit before the answer can reach the engine;
inline Base64 is bounded before and after decoding. This also protects late
image budget subtraction when another platform supplies the byte transport.

Final response body storage moves into the result without a copy. Redirect
bodies are discarded. Duplicate response headers and the final redirect URL
remain available. DNS and HTTP transport failures still become the existing
empty-address or status-zero records for Lean; engine/ABI errors remain errors.

Streaming navigation shares the same control continuation but retains the
actual stream in the desktop adapter. A header-level completion returns
metadata, not an apparently successful empty document. The existing reader or
writer must drain the accepted body before reporting successful completion;
transport or writer failures retain their existing failure results and drop
the stream. Redirects drop the preceding stream. Inline navigation without a
stream still requires the existing `bodyBase64` field; malformed inline
completion refuses.

The desktop `NetworkSession` implementation delegates to its existing
`Session::call_network` method. It reads the shared opaque jar on each accepted
step, uses wall-clock seconds separately from transfer deadlines, and preserves
the existing profile-saving behaviour. There is no blanket cookie-free
implementation for a raw native Session.

## Identical document inputs for both frame transports

`DocumentInputs` borrows source, URL, syntax, stylesheets, failed resources,
imported sheets, held images, web fonts, the image-discovery viewport and the
document's opaque startup-render map. Constructing the view does not clone
the resources or retain an engine session. Its returned `Cow` borrows only
the caller's request when no additions are needed.

The extraction preserves the former omission and overwrite rules. A remote
render/hit request carries its document resources; a session's outer request
receives them through its layout object. Raw inspection and default-input
admission still see the original scripts, inline handlers and frame owners.
A skipped-script notice is a presentation receipt, not permission to erase
that source evidence. An empty retained startup map remains distinct from
no startup receipt. The existing object-valued host-request precondition is
documented rather than replaced with new parsing or page policy.

Desktop JSON requests, binary packet preparation and session layout options
all use this view. The resource record remains owned by the existing desktop
Document; moving its whole asynchronous loader and platform capabilities is
a further step. The abstraction deliberately does not infer current viewport
or text scale from the earlier image-discovery dimensions.

## Verification

The combined implementation passes **51 portable-core unit tests** and the
final current-source core/desktop formatting and all-target Clippy checks with
warnings denied. The earlier combined gate passed **48 ordinary desktop
tests** and the core `aarch64-linux-android` compiler check; its 89 ignored
engine/GPU/measurement cases were not executed by that ordinary invocation.
The final unit pass includes nine loading contracts, seven document-input
contracts and the actual native-handle reuse test in the Session ABI fixture.
These are executable Rust checks, not formal proofs of arbitrary adapters.

The complete engine-backed browser suite then passed **85/85 in 30.98 seconds**
with the extracted paths in use. It covers actual page/subresource transport,
redirects and POST, interleaved cookie updates, streamed downloads and failed
staging, generation-owned late images, Settings lifetimes, HTML/SVG/CSS,
editing, navigation, tabs, selection and the existing accessibility receipt.
It uses serial tests, `FOAFNAUT_AUDIO_SINK=null`, and excludes the GPU and
measurement cases. No socket/TLS or stream implementation was replaced.

Two existing fixtures now compare independent JSON/binary sessions for final
imported CSS and unavailable-runtime HTML/SVG. They keep exact float bits,
shader, tiles, dimensions and geometry arrays. The latter also preserves raw
author-script counting and default-input refusal across selected-file and URL
loads. Its newly added admission request initially flattened the native event
fields. The first full suite therefore passed 84/85 and reported
`default input: event required`. Serialising the existing native Event under
`event` repaired that test-only request; seven focused pure tests and the
targeted engine case passed before the fresh full 85/85 run. Production
document code remained byte-identical during this correction. Both full-suite
logs are retained in the [validation record](20261205-native-browser-loading-checks.json).

The engine is the verified Settings build from
`7843b009088a929183503532935ca0d6c1a4c535`, SHA-256
`542c315d99d712569a4d2103dce999026d59ee46b63a4ae41d5cefb7d8beb4ab`.
The host starts from `22af61b0c3199d249cd168d37f2482fae86df4dd` plus the
published extraction and test changes, with every executed Rust source hash
recorded. All **2,844 captured engine inputs** match the original verified
source snapshot and witness. Only Rust-host and worknote inputs differ; no
Lean/C rebuild was needed. The final suite log SHA-256 is
`62bcdc707110a30ee8d1153d2d9ccf57345bb29e4bdd1103a462051ecac148aa`.

The phone collector's **93/93 fixture tests** passed in 8.35 seconds with
20,792 KiB peak child RSS and unchanged collector/test inputs. This checks
dependency traversal, module closure and source pinning. The exact published
loading commit `b5e35bece4de84fd405d66c709880463f7ffd17f` has **48 required
and one optional** collected source file. Every SHA-256 and Git blob ID was
checked. Both new modules and the consistently pinned consumer lockfiles are
included, without a desktop source dependency.

That commit's [native compiler workflow](https://github.com/danbri/factoidal-core/actions/runs/47565993309)
passed all three jobs: UIKit syntax against device and Simulator SDKs and
both Apple mobile Rust targets; Linux core/Vulkan-renderer/desktop checks
and Android checks of both shared crates; and macOS core/Metal-renderer/desktop
checks. These results are distinct from local engine execution and from
installed platform acceptance.

After that checkpoint, the two-file accessibility identity follow-up passed
desktop formatting, all-target Clippy with warnings denied, the extended
accessibility engine regression and the existing Settings close/reopen
lifetime regression. The AX test destroys and recreates a session, confirms
that its layout serial repeats, requires a full retired tree, and then checks
that unchanged reuse resumes. Original scroll and distinct-page checks remain.
The core's earlier pooled-handle test deterministically covers native-address
reuse; the engine test does not claim to force the allocator. All 49 phone
source files remain byte-identical after this desktop-only patch. Its
[separate validation record](20261205-native-browser-session-lifetime-checks.json)
retains commands, source hashes, logs, baseline CI and exact phone collection.
The full 85/85 result above belongs to the preceding loading checkpoint;
the follow-up reruns the two affected lifetime cases. Native AppKit object
callbacks and installed device interaction still require platform acceptance.

The first desktop lint pass caught a now-test-only `FormPost` import left in
production scope after extraction. Scoping that import with `cfg(test)` repaired
the warning; its failed receipt is preserved. No gate was relaxed. The
[retained validation data](20261205-native-browser-loading-checks.json) includes
exact commands, source hashes, the fixture correction and both full-suite
outcomes.

The tests are host transport evidence. The unchanged Lean engine retains its
previous proved statements; this Rust extraction adds no new theorem or Lean
proof escape. The exact Settings-engine/source receipts and earlier failed
candidates remain in [the Settings worknote](20261205-native-runtime-settings.md).

## Platform and performance boundary

The `base64` dependency is pure Rust and pinned consistently in all four
consumer lockfiles. The phone source collector follows the shared Cargo and
module closure; it needs no manual exception for either new module.
`SessionApi::new` and all C exports are unchanged. The UIKit view owns the Rust
Session behind an opaque pointer, so the added Rust lifetime token does not
change the Objective-C allocation contract.

This provides common loading and document transport. UIKit still needs its
actual cookie/profile-aware `NetworkSession` adapter and full browser-controller
effects. The existing Hub browser needs an explicit Rust/Wasm worker binding;
its current same-origin/copy restrictions are not replaced by native networking
authority. Android needs its platform effects and UI integration. Input/IME,
accessibility, file selection, clipboard, external-open and window lifecycle
acceptance remain platform tasks.

The preceding [optimised measurements](20261205-native-browser-layout-sections.md#optimised-rust-host-five-paired-runs-on-the-settings-engine)
remain attached to their recorded pre-extraction host source. This extraction
does not establish an additional speedup. A session and a transfer job each
gain one retained identity allocation; request steps use identity reference
counts. The document view itself borrows the existing fields. Device timing,
GPU presentation and reproduction of the reported 55 Hz are still unmeasured
here. No installed application, release or completed migration is claimed.

# Native script and sound Settings

5 December 2026. Implementation on `wip/bubblewrap-native-ui-reconciliation`,
continuing the [native browser reconciliation](https://github.com/danbri/factoidal-core/pull/1437).

## The missing browser behaviour

The Deno browser restored and changed the script engine and sound permission.
The native profile already represented those choices in Lean, but the Rust
window restored only theme, search and encoding, and asked for the default
script engine at every startup. The native Settings page therefore could not
govern the ordinary page lifecycle. The audit's Settings and audio rows remain
open for their wider acceptance obligations; this change repairs that specific
missing transport.

`run_html.ts` is the historical reference for the `scripts` and `permit-audio`
commands and saved choices. The new implementation has no production
TypeScript dependency. Lean reduces the choices, decides author-script
startup, supplies warnings and renders Settings. Portable Rust owns the typed
messages and per-document snapshots. Desktop Rust performs profile and module
I/O and passes the choices to the existing engine session interface.

## One policy, including memory-only windows

`WebRuntimeSettings` is the small common Lean module used by the profile and
script planner. It owns the established engine names, aliases and default;
the sound toggle; command authority; and warning text. Missing or unknown
stored engine names retain the established BubblePopJS default. Explicit
invalid edits refuse. A saved sound grant requires the actual JSON boolean
`true`; a string such as `"true"` does not grant it.

The native route admits preference effects from typed commands or the actual
committed Settings document. A page-supplied base URL is insufficient. The
profile read and every successful Settings change return canonical `scripts`
and `permitAudio`, with an explicit diagnostics array. Unrelated profile
resources and Settings fields are preserved.

The Rust adapter uses that same Lean profile transaction for saved profiles
and memory-only windows. The latter keeps the returned snapshot in memory.
It has no alternate Rust implementation of aliases, defaults or toggles.
Reply types are validated before host preferences change. Sound enablement
and restoration warnings are delivered to the existing Console; restore
warnings wait until the first tab exists.

## A choice belongs to a document start

`native-core::runtime` defines owned `RuntimePreferences`, `ScriptPlan`,
`CachedScriptPlan` and `DocumentStartup` transports. A pending document's
cached plan is reused only if its script setting still matches. At actual
startup, a changed setting causes a new Lean plan request. Previously
executed deferred-image effects are not replayed.

An author-capable plan checks the selected runtime's availability on the
actual engine session. Lean interprets the returned engine/module facts and
supplies a refusal if needed. Selecting an unavailable QuickJS guest retains
that selection and displays the reason; it does not silently run BubblePopJS.
The native guest loader is still a separate missing implementation. A static
plan that needs no session pays for no availability query.

Each document retains its chosen plan, render disposition, Console diagnostic
and chrome marker. Changing the window preference does not relabel an open
tab or replace its active session. Reloading or opening a new document uses
the current choice. A newly created strict input-only or CSS session reads
the current sound permission while retaining that document's author-script
decision. Existing sessions retain their original sound choice.

Reopening a closed tab restores its history, grants, scroll and title, but the
interim blank document owns its current script marker. The destroyed session's
marker is not copied into that new page while a reload is pending or fails.
The matching-engine lifetime test covers this transition; the source compiler
checks alone do not execute it.

## Rendering a page whose scripts do not run

Lean's startup plan supplies an explicit render disposition. The exact pair
`scripting:false` and `scriptDisposition:"skipped"` acknowledges that the
author source was deliberately skipped. This keeps a selected local page
visible when scripts are off or a selected runtime is unavailable. A lone
raw `scripting:false` retains its existing strict refusal, as do unrelated
unsupported features. Rust copies the disposition; it does not turn on a
broader liberal mode to conceal a failure.

Raw inspection and default-input admission continue to inspect the original
source, including scripts, inline handlers and child frames. They do not
receive the skipped-render disposition. The normal source counter already
counts inline handlers; the plan's separate zero-count/form tests check
robustness against a stale or explicitly supplied count.

HTML notice insertion uses appended arena nodes, preserving existing source
IDs. The same presentation DOM feeds layout, style-dependent measurements,
hit testing and font discovery, including fallback fonts. Notice and
disposition fields enter the layout cache key. SVG refusals appear through
the Console and browser marker. These facts require the real engine tests as
well as proof checks; a stored notice string alone does not establish that a
person can see it.

## Verification

The bounded Lean preflight checked all nine affected production modules,
12 shared Settings guards, 45 new Settings guards and 35 existing runtime-plan
guards. The module pass took 58.25 seconds with 2,300,764 KiB peak child RSS.
A tests-only retry reused those identical checked modules after correcting a
fixture's indentation; it took 5.62 seconds with 1,424,196 KiB peak child RSS.
Both used an 8 GiB address-space cap and 16 MiB stacks. All 7,218 protected
production cache files and both embedded HTML assets retained their bytes and
timestamps. The applied nine-file overlay matches checkpoint SHA-256
`3133a2c437a816f68310d3a595b10026149f3c2b12cf7a40afad3a2de6c60aaf`.
The combined receipt is `lean-settings-test-retry-qc23drxk/receipt.json`;
`native-settings-preflight-4.log` and `native-settings-preflight-5.log` retain
module and guard output. Earlier failed attempts are retained separately.

The combined Rust source passed formatting and all-target Clippy with warnings
denied, 34 portable-core tests, the core Android target compiler check and
48 ordinary desktop tests. The latter compiled but did not execute 89 ignored
engine/GPU/measurement cases. The full phone-source collector fixture suite
passed 93 cases, including seven new portable-module collection and pinning
cases. These checks use the normal collector; no hand-maintained source list
was added for `runtime.rs`.

The following receipts distinguish the failed first full build, its source
repair, the successful clean matching engine, and actual browser execution.
The final full browser suite passed 85/85; compiler and pure-data checks alone
would not establish that Settings govern a real page or sound session.

The first full build from clean published
`7fee6adb42aa1c7c0d1e62b76a3e0d5118e9d493` ran from 19:48:36 to
19:50:47 UTC. Its production modules compiled, but the explicit hygiene-import
coverage gate refused the build: the new `WebRuntimeSettings` module had been
added to `LAB_MODULES` without its required direct import in `LabHygiene`.
The source correction adds that one import. No hygiene baseline or build gate
is relaxed. The failed build log is retained as
`native-engine-build-7fee6ad.log`; that attempt did not execute the full lab
test phase or produce a verified Settings library. The earlier verified
`7e68e95d` package remains intact.

The targeted import/hygiene recheck passed in 5.84 seconds, with
2,362,596 KiB peak child RSS. `LabHygiene` now covers 63 lab modules; its
escape counts remain 2 unsafe, 2 implemented-by, 1 partial definition,
0 extern and 1 opaque. The formal counts remain 0 unsafe, 0 implemented-by,
153 partial definitions, 38 extern and 2 opaque, across 625 modules (627 with
the native HTTP imports). Both `lab_ratchet` and `native_ratchet` have no
axioms. Baseline and gate bytes are unchanged, as are all 7,220 protected
production artefacts. The log and receipt are
`native-settings-hygiene-check.log` and `native-settings-hygiene-receipt.json`;
the corrected `LabHygiene.lean` SHA-256 is
`c7e138e87d6a983cc43127c80cf546b63f969754592ccc59f39f1fe76d39e558`.

### Exact native engine build at 7843b00

The complete native engine build passed from clean published commit
`7843b009088a929183503532935ca0d6c1a4c535`, tree
`efb9e50e7915096b3f9a5fa09d2490680be90e9f`, on 2026-12-05 from
19:55:00 to 20:01:40 UTC (**6 minutes 40 seconds**). It used the pinned
Lean 4.33.1 toolchain, an 8 GiB address-space limit, 16 MiB stacks, two native
C compiler workers, the single build slot, `LAB_SKIP=1` and `LAB_TESTS=1`.
The formal dependency fingerprint was unchanged. The build reused 57 lab
modules before the regenerated build facts and 656 unchanged native C objects;
it did not discard the expensive formal Layout/interpreter caches.

Both production hygiene gates passed with the new explicit
`WebRuntimeSettings` import. The 63 lab modules retain 2 unsafe declarations,
2 implemented-by declarations, 1 partial definition, 0 extern declarations
and 1 opaque declaration. The formal closure remains 625 modules, or 627
with native HTTP, with unchanged escape counts. The separate targeted check
of this exact hygiene source reported no axioms for either ratchet theorem.
No baseline, threshold, import-coverage check or test gate was relaxed.

All **19 registered lab test files** passed, including **45 new Settings
guards** and **35 existing runtime-plan guards**. The **12 guards in
`WebRuntimeSettings`** are also covered by the source-matched module preflight
and reused production compilation. All 16 native CPU raster checks passed;
both native HTTP and streaming HTTP exchange/lifetime transcripts passed.
The no-GMP, self-contained library and paint-budget checks passed. These
checks establish the build and its stated tests; they are separate from
GPU presentation, installed application behaviour and display timing.

The start snapshot captured all tracked `.lean` sources plus the engine's
`tools/wasmvm/quickjs/prelude.js`: **2,834 source hashes**. After the build,
every snapshot hash, all **708 source hashes** in the build witness and all
**693 generated-C hashes** matched. The focused preflight receipt separately
pins the two embedded browser page templates used by the affected source
closure. The source witness records an empty working tree and
`nativeProducedAfterCurrentC=true`. Build facts identify version `0.42.0`,
this exact commit, `dirty=false`, `release=false`, and the measured hygiene
counts.

| Artifact | Verified value |
| --- | --- |
| Library size | 84,946,488 bytes |
| `libweb-render.so` SHA-256 | `542c315d99d712569a4d2103dce999026d59ee46b63a4ae41d5cefb7d8beb4ab` |
| `source-witness.json` SHA-256 | `07435c7ff3d846f7a79d86f4d4b0323b4d77a6198f26513dccb19ed32fee7a4b` |
| `source-start.json` SHA-256 | `7cecccc15833bc2bde8ad1edf504dcdac15db2c908716fc1b2989fc1c547de80` |
| Complete `build.log` SHA-256 | `be0e4e0c905b4747c767831c6a341dd1024c468df571c8d35ea3323e939bdfdf` |

The separate local package is
`/workspace/scratch/8ef2949b0563/branch-engine-7843b00/`. It contains the
verified library, actual adjacent copies of all **38 bundled font files**
checked by SHA-256, build facts, source witness, start snapshot, complete
log, focused preflight, targeted hygiene and final verification receipts.
The earlier verified `7e68e95d` package remains intact. The failed `7fee6ad`
attempt remains labelled as a failure, with its log and receipt and no
packaged library; the missing hygiene-root import stopped it before the
full test phase and native link.

### Phone source closure and platform compiler checks

The phone collector directly read and verified **46 required and 1 optional
committed file** at `7843b009…`. The new portable core `runtime.rs` is in
that closure, with SHA-256
`006cf4f322530f52405b723cf5cf74ad53e7ca30df87e4b560291d755c726a0f`.
The closure has no dependency on desktop source files. The collector follows
the shared Cargo dependencies and Rust modules; no manual source-list
exception was needed for Settings.

The collector's **93/93 tests** ran on the preceding `7fee6ad` Settings
commit. The final revision changes only the explicit hygiene import and its
worknote: all 47 host-source blobs and the collector/test implementation
inputs are unchanged. The package records that executed commit and source
equivalence explicitly. These receipts verify source packaging; they do not
build or install the UIKit application.

The [native compiler workflow](https://github.com/danbri/factoidal-core/actions/runs/47562262550)
completed successfully for this exact published commit:

| Platform job | Verified checks |
| --- | --- |
| [iPhone/iPad targets](https://github.com/danbri/factoidal-core/actions/runs/47562262550/job/145806004518) | UIKit syntax with both device and Simulator SDKs; locked Rust host/shared-renderer checks for `aarch64-apple-ios` and `aarch64-apple-ios-sim` |
| [Ubuntu 24.04](https://github.com/danbri/factoidal-core/actions/runs/47562262550/job/145806004714) | Shared core, Vulkan renderer and desktop formatting/lint/unit tests; locked Android target checks for both shared crates |
| [macOS 15](https://github.com/danbri/factoidal-core/actions/runs/47562262550/job/145806004756) | Shared core, Metal renderer and desktop formatting/lint/unit tests |

The platform jobs do not link/install the complete UIKit or Android application.
The separate [full Lean corpus workflow](https://github.com/danbri/factoidal-core/actions/runs/47562262673)
was still running when this receipt was checked; the native workflow's success
is not a claim that every repository workflow had completed.

### Matching-engine browser execution

The first matching-engine browser suite ran against this exact library with
`FOAFNAUT_AUDIO_SINK=null` and reported **83 passed, 2 failed**. All previous
77 applicable browser cases passed. The two failures are in new Settings
fixtures: a data-URI image creates no pending resource-plan work, so that
fixture did not construct the cached plan it intended to test; the CSS
fixture omitted its 40-pixel baseline width, leaving `width:auto` and an
invalid animation/hit negative control. Both fixtures were corrected
without changing production engine or host code. The corrected fresh full
suite then passed **85/85 in 31.80 seconds**, against the same engine bytes.
The host checkout was `7843b009…` with only
`native-desktop/src/document/runtime_settings_tests.rs` changed. That test
file's SHA-256 was
`781eb5d7e40c5da5aed94a1e59c0f9a3fcf537c34271f3cec0aead1b4ca97d36`;
the runner recorded all relevant Rust source hashes unchanged throughout.
The exact command used the unoptimized Rust test profile, ran the ignored
engine-backed cases serially, and excluded `gpu::` and `measure_` tests.
The full-suite log and JSON receipt are in
`settings-browser-validation-corrected/suite.{log,json}`; the log SHA-256 is
`4395dd1e79e5c2f0f13248fb95eb83a0344506f0035fc7e80c0aed4ecf4183a3`.
The initial 83/85 result remains part of the record rather than being replaced
by the corrected run.

The passing cases exercise persisted settings across a new Engine,
memory-only changes, first-frame preparation and pending-load invalidation,
selected-engine refusal without fallback, document/tab marker ownership,
old/new session choices, local and remote unavailable-engine notices, and
default/permitted sound with the explicit null sink. All preceding 77
applicable browser regressions also passed in the same fresh run. These are
engine and host execution checks; physical sound and installed interaction
remain separate gates.

## Proved statements and limits

| Theorem | Statement | Boundary not proved |
| --- | --- | --- |
| `WebRuntimeSettings.permitAudioIn_missing` | Missing saved permission yields false. | Correct host restore/passing of that value. |
| `WebRuntimeSettings.permitAudioIn_string` | Every string-valued saved permission, including true, yields false. | Correct reading/writing of profile bytes. |
| `WebRuntimeSettings.chooseAudio_invalid` | Invalid audio arguments produce no new choice. | Persistence or output of an admitted choice. |
| `WebRuntimeSettings.command_untrusted` | Neither typed nor committed-Settings authority yields no preference effect. | Correct host authority facts. |
| `WebRenderScript.documentPlan_none` | Canonical None never requests an author-capable session, including form-only/stale-count requests. | Host obedience or input-only source admission. |
| `WebRenderScript.documentPlan_selected` | Every plan retains the selected canonical engine, whether it starts or refuses. | Engine availability. |
| `WebRenderScript.documentPlan_unavailable` | A nonempty unavailable reason cannot request an author-capable start. | Truth of the host capability receipt/reason. |
| `WebState.Settings.runtimeEdit_preserves` | Restoring the old two runtime fields after a runtime-only edit recovers the entire original Settings value. | Atomic I/O or unknown JSON properties outside the Settings schema. |
| `WebDocument.explicitScriptSkip_requires_false` | Explicit skip admission requires the exact JSON scripting:false flag. | Host provenance of the receipt. |
| `WebDocument.explicitScriptSkip_absent` | Without scriptDisposition the explicit skip predicate is false. | Acceptance of unrelated unsupported features. |
| `WebDocument.withScriptNotice_unchanged` | With no explicit skip, presentation uses the identical DOM. | Elapsed time for request inspection. |
| `WebDocument.scriptInspection_legacy` | Without acknowledgement, inspection is exactly the former strict/liberal script inspection. | Input-only startup permission. |
| `WebDocument.scriptInspection_skipped` | Acknowledged disabled sources produce no script fetch descriptors. | Removal of source nodes or permission to execute them. |


The successful nine-module pass in `native-settings-preflight-4.log` reported:

- No axioms: `WebState.Settings.runtimeEdit_preserves`.
- Only `propext`: `WebRuntimeSettings.permitAudioIn_missing`,
  `WebRuntimeSettings.permitAudioIn_string`,
  `WebDocument.explicitScriptSkip_requires_false`,
  `WebDocument.explicitScriptSkip_absent`,
  `WebDocument.scriptInspection_legacy`, and
  `WebDocument.scriptInspection_skipped`.
- Only `propext`, `Classical.choice`, and `Quot.sound`:
  `WebRuntimeSettings.chooseAudio_invalid`,
  `WebRuntimeSettings.command_untrusted`,
  `WebRenderScript.documentPlan_none`,
  `WebRenderScript.documentPlan_selected`,
  `WebRenderScript.documentPlan_unavailable`, and
  `WebDocument.withScriptNotice_unchanged`.


The source statements preceded the implementation. The final checked new
declarations use no `sorryAx`, user axiom or new proof escape. The initial
availability proof did not typecheck and was repaired by Boolean case splits
without changing its statement or executable planner. Finite guard cases and
the universal statements above are separate from native runtime acceptance.

## Platform and performance limits

The portable runtime and browser-marker code has no window-system or profile
dependency. The desktop adapter is implemented here. The existing UIKit and
Android adapters still need to consume the full preference, loader and
browser-controller effects. Compiler target checks do not establish that
integration or installed-device behaviour.

The conservative input-only admission still rejects original sources with
author scripts, inline handlers or frame owners. Rendering a page with scripts
skipped does not yet supply general interactive scripting-disabled browsing
for those sources. That policy needs its own bounded implementation and
execution checks.

Null-sink delivery does not establish physical audio output. No installed
iPhone, iPad, macOS or Android result, or reproduction of the reported 55 Hz,
is claimed here. Five subsequent paired layout/CSS measurements used an
optimized Rust host and this exact Settings engine. Their retained samples,
per-run distributions, source/host receipts and tail limitations are recorded
in the [measurement dataset](20261205-native-browser-optimized-measurements.json),
[layout worknote](20261205-native-browser-layout-sections.md) and
[CSS worknote](20261205-native-css-runtime.md). They measure CPU-side calls and
decoding, not displayed frame time. The optimized host profile does not alter
the engine's recorded `release=false` build fact. Earlier unoptimized-host
measurements remain attached to their earlier source revisions.

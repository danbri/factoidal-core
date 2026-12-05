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

A clean matching native engine build and actual browser/runtime tests remain
pending at this source checkpoint. Compiler and pure-data checks do not
establish that Settings govern a real page or sound session.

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
The full clean build and runtime checks still follow this source repair.

The targeted acceptance covers persisted settings across a new Engine,
memory-only changes, first-frame preparation, pending-load invalidation,
old/new sessions and markers, local and remote unavailable-engine notices,
and default/permitted sound through an explicitly selected null sink. The
existing browser suite must also remain green.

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
is claimed here. The separate binary-layout and static-startup measurements
remain tied to their exact source revisions; final Settings timings must use
the new matching engine.

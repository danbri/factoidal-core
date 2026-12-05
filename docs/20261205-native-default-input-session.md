# Default editing in a scriptless native page

This continues the native browser/UI migration in
[issue 1233](https://github.com/danbri/factoidal-core/issues/1233) and the
[parity acceptance checklist](20261201-foafnaut-parity-acceptance.md).
It restores the missing session behind ordinary standalone `input`,
`textarea` and `contenteditable` editing. It does not add another browser or
change the document's actual script count.

## Statements before implementation

These properties were recorded in the patch preparation before editing the
implementation:

- A positive lazy-input plan admits the actual parsed DOM and returns the
  existing built-in default-input plan. The response describes a session
  decision separately from permission to run page scripts.
- A primary press on a link in the presented frame does not start a session.
  Other pointer buttons, movement, release, cancellation and unrelated
  lifecycle events also do not start one.
- The narrow input-only admission predicate rejects executable classic or
  module scripts, event-handler attributes and frame owners. It scans the
  whole node arena, including inert template contents. Data script blocks
  remain data.
- Direct input-only startup rechecks the source and refuses a pending
  startup continuation before it can enter the generic resume path.
- The host dispatches the original triggering event after startup and before
  the next queued event. The host integration tests exercise that replay;
  the admission theorems alone do not prove it.

These are admission and state properties, not a complete interpreter safety,
platform event-delivery or latency proof. The browser's existing built-in
focus/editing prelude still runs. General script-disabled pages containing
author code and nested browsing contexts require a separate policy.

## Why editing was missing

`WebRenderScript.plan` returns `run:false` when the real script count is zero.
The native host already overrides that with `formInputPlan` for an inspected
scriptless form. `WebDocument.inspectIn`'s `hasForm` covers enabled,
non-hidden form-owned controls; it does not cover every standalone editor.
The native event loop previously skipped page input when no session existed.
Consequently a normal standalone control could render but had no session to
process focus or typing.

The Deno reference in `run_html.ts` lazily starts its existing input dispatcher
on the first primary, non-link pointer press. Its page-key path waits for that
start; it does not itself initiate the lazy session. The native repair also
allows a page key to start the session, so keyboard-only Tab focus can work.
This is an explicit improvement rather than a claim that Deno already did it.
Keys consumed by chrome or viewport scrolling remain consumed. A committed
character without an editing focus must not invent focus or insert text.

## Lean decision and native integration

`WebDocument` exposes this request through the existing document/session ABI:

```json
{
  "op": "defaultInputSessionPlan",
  "url": "https://example.test/controls.xhtml",
  "event": {"kind": 2, "a": 30, "b": 13, "time": 11, "flags": 0},
  "presentedLink": false
}
```

The original document source and current resources accompany the ordinary
document request. The URL and any explicit syntax field use the same XML/HTML
selection as startup. A positive reply has this contract:

```json
{
  "startSession": true,
  "engine": "bubblepop",
  "inputOnly": true,
  "runPageScripts": false
}
```

`WebRenderScript.defaultInputPlan` owns admission. It first checks the raw
event predicate, then the DOM predicate. Kinds 5, 9 and 16 are the existing
native key/text bridge events. Kind 2 admits only a primary press whose
presented hit is not a link. The ordinary plan's `scripts` input remains the
real script count; the host does not report a fictional script to create a
DOM session.

`WebScripts.inputOnlyDocument` runs before startup continuation handling,
parses the source once and carries the checked arena into the new start.
The input-only branch supplies no author script sources and does not reuse
an older parsed-start cache. It rejects an external engine and refuses
pending startup state. Ordinary starts return immediately from this extra
check without parsing again.

The Rust host's `start_default_input_session` validates the reply and calls
the same `start_document_session` used by normal startup. That shared helper
retains the current loaded stylesheets, imports, images, fonts, viewport and
response metadata. It does not use an early cached CSS-animation hint.
The event loop installs the returned commands, wake/presentation state,
title and Console output before continuing with the original event. It does
not consume the triggering down or Tab and wait for another event to focus
the page.

The link boolean comes from `native_link_hit` on the actual presented frame.
`Browser.input` returns no action on pointer down even when it retained a
link press; absence of a click action is therefore insufficient evidence.
Ordinary link presses keep the existing release/navigation path.

A review found a second ordering case: a native link down can be followed by
a key that creates the lazy session before link up. That new session never
received the down. The browser therefore retains whether the original press
was dispatched to a session and uses that receipt at release; the current
presence of a session alone cannot transfer ownership of a held press. The
interleaving has its own matching-engine regression.

## Admission boundary

The script check uses the same classifier as source loading, including SVG
script elements and whitespace in the type attribute. The handler check is
conservative for unnamespaced alphabetic `on*` names. Template contents are
also checked even when presently inert. JSON and other data script blocks
are permitted.

Frame-bearing documents are declined rather than losing their frames.
Setting `Page.Limits.frames` to false would not be a sufficient guarantee:
the existing `WebScripts.leanTurn` srcdoc/frame pump can create a sandboxed
child realm independently. This repair does not add persistent scripting
permission state to every frame and host command.

Existing input defaults handle code-looking URL attributes without
evaluating them: `WebRoute.decide` refuses `javascript:` links, and
`HTML.FormSubmission.plan` does not admit that scheme in its default GET or
POST paths, including a submitter's `formaction`. GET planning also supports
`data:` and supplied user-agent schemes; native routing refuses `data:` page
navigation. The existing `plan_post_http` theorem concerns POST schemes and
empty GET bodies, not a general author-code execution guarantee.

The new predicate establishes an initial-source boundary for ordinary
input. It does not prove that an arbitrary future WebDriver evaluation,
trusted host command or new default-action implementation cannot introduce
executable content. It is not a replacement for the general scripting-off
setting. Pure CSS-only startup before any user input is also separate;
scriptless pages are not eagerly instantiated by this change.

## Checks completed on 5 December 2026

An exact-source probe copied the new admission/plan definitions and the new
startup guard from the final source, with their real script classifier,
parser, data types and formal imports. Lean 4.33.1 checked it from the explicit
`formal/lean4` working directory, using the built formal import directory,
two threads, a 16 MiB stack setting and a 4 GiB virtual-memory cap.
All 20 guards passed with no warnings. The final process returned zero in
0.644 seconds, with 858,460 KiB maximum resident memory. These are compiler
measurements, not browser startup or frame timings.

All eight checked theorems reported only `propext`, `Classical.choice` and
`Quot.sound`:

| Theorem | Property checked |
| --- | --- |
| `WebRenderScript.inputOnlyAllowed_nodes` | Admission implies every arena node satisfies the source predicate. |
| `WebRenderScript.inputOnlyAllowed_noFrames` | Admission implies no arena node is a recognised frame owner. |
| `WebRenderScript.defaultInputPlan_ineligible` | An ineligible event produces no plan independently of the DOM. |
| `WebRenderScript.defaultInputPlan_admitted` | A positive plan implies DOM admission. |
| `WebRenderScript.defaultInputPlan_input` | A positive plan returns the existing default-input plan. |
| `WebRenderScript.defaultInputPlan_link` | A presented-link press never starts this session. |
| `WebScripts.inputOnlyDocument_normal` | Ordinary startup bypasses the additional parse/check. |
| `WebScripts.inputOnlyDocument_pending` | Pending startup is refused before parsing or resumption. |

This probe checks those exact pure definitions, guards and proofs. It does
not replace checking the complete three modules, the stateful dispatcher or
the shared library compiled from this source. Initial probe failures in a
reserved parameter name, a Boolean proof and an unavailable `Except` guard
method were corrected before this successful result. No proof escape hatch
was added.

All seven Rust tests compile, including the press-ownership interleaving
regression. All-target Clippy with `-D warnings` passed; the ordinary desktop
suite reported 47 passed, 69 ignored and no failures. `git diff --check` passed.
The seven new matching-engine tests subsequently ran and all passed, as
recorded below.

The existing external-program confirmation regression was extended to
change the current session flag between native down and up. It passed with
the verified base engine in 0.44 seconds, including the unchanged one-use
OS-effect grant. This checks the retained press receipt and confirmation
route, without exercising the new lazy-start operation or opening an
external application.

## Compiled-engine checks

`native-desktop/src/input_session_tests.rs` provides seven headless integration
tests. All seven passed serially on the clean source checkpoint
`e7f83b8b58415bdee803258e8b1551306af577b0`, using the engine built from that
same checkpoint. The library's SHA-256 was
`8c591649116033c7a87a7fab7536fcd1b95589ca926fdb52c9a8c17b0f0229a4`.
Its build stamp reports `dirty=false`, and the source witness, generated C,
library and 38 adjacent font files were verified before the test run.

The complete build checked all 62 lab modules, both hygiene ratchets and all
17 lab guard files. Its native raster checks passed 16/16, and both HTTP
transcript checks passed. This supplies the complete-module and native-library
check that the earlier pure probe deliberately did not claim.

The test command was:

```sh
PATH=/home/agent/.cargo/bin:$PATH \
  CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0 \
  FOAFNAUT_TEST_ENGINE=/absolute/path/to/libweb-render.so \
  cargo test --locked --offline -j2 \
    --config 'target."cfg(unix)".runner = ["env","-u","SSL_CERT_FILE","-u","SSL_CERT_DIR"]' \
    input_session_tests -- --ignored --test-threads=1
```

Run this command from `labs/demos/foafnaut/native-desktop`. The recorded run
reused the shared Cargo target cache. It reported **7 passed, 0 failed** in
1.52 seconds; the complete Cargo invocation took 1.902 seconds and its maximum
child resident memory was 128,920 KiB. These are test-suite measurements,
including several sessions and fixture operations, not individual startup or
frame latency measurements. No fixture or implementation repair was needed
for this run. The passing cases cover:

- First-frame down/up/text FIFO release, lazy startup and rendered text in
  standalone input, textarea and contenteditable, plus a data-script page.
- First Tab through both Mac and SDL key bridges; first text with no focus
  inserts nothing, then Tab and typing work.
- Presented-frame link evidence, no lazy start on that press, navigation on
  its release, and no session for unrelated events or other buttons.
- A held native link press followed by lazy session creation from a key;
  release still uses the original press owner and navigates normally.
- Refusal of author scripts, handlers and frames by the plan and by a direct
  forged input-only start; refusal of an external engine.
- Inert code-looking data, value, link and form-action content through actual
  key and pointer defaults.
- URL-inferred XHTML syntax: uppercase `SCRIPT` is inert XML, lowercase
  `script` is executable and declined, and the admitted page remains editable.

The tests replay the shared first-frame reducer, production starter and key
adapter, and the pointer hit/dispatch contract. They do not create a native
window or prove physical event order. The native loop only queries this plan
while there is no session and an eligible raw event has reached page input;
there is no new query on ordinary pointer movement or idle frames. The
non-starting-event test executed that refusal boundary against the compiled
engine. Cold/warm individual startup latency has not yet been measured.

The policy and operation are part of the shared Lean engine available to
iPhone, iPad and macOS hosts. This slice wires the Rust desktop loop. It does
not establish that UIKit already calls the new lazy-start operation, visible
editing on each installed platform, complete input parity, or a 55 Hz browser
result. Those platform and acceptance checks remain open.

# Remote debugging and automation for BubblePopView (the webview case)

Date: 2026-12-03. Status: survey done; stages proposed; stage 0 needs no decision; stages 1 to 3
need the two decisions of section 6.
Tracking: https://github.com/danbri/factoidal-core/issues/1386 (BubblePopView: remote debugging
and automation).

Owner, 2026-12-03, verbatim: "Also consider looking at our implementation of remote debugging
technologies (the chrome devtools protocol or w3c headless thing) for the browser. It ought to be
applicable to webview usecases too."

Earlier decision that this record continues (CLAUDE.md, "Foafnaut timelines, remote debugging and
WebDriver scores", owner, 2026-11-27): a run's timeline as a Trace Event Format file; live remote
debugging with WebDriver BiDi first, then a part of the Chrome DevTools Protocol only where
Chrome's own panels need it; a debug port is a security surface.

Related work: https://github.com/danbri/factoidal-core/issues/372 (developer tools: console,
MCP, WebDriver BiDi, Chrome DevTools Protocol), https://github.com/danbri/factoidal-core/issues/1203
(BiDi stage 1 shortfalls), https://github.com/danbri/factoidal-core/issues/1337 (iOS host and
BubblePopView), https://github.com/danbri/factoidal-core/issues/1381 (frame path),
https://github.com/danbri/factoidal/issues/1120 (feature-combination invariants). Records:
`2026-11-14-input-webdriver.md`, `2026-11-27-foafnaut-webdriver-bidi.md`,
`2026-10-28-feature-combination-safety.md`.

Method: a read of `main` at 9be164d38 (no build, no run). Each statement below names its file.
A statement marked "not tested" is a reading of the code path, not a result.

## 1. Why this matters for the webview case

A webview is a browser engine inside another program's window. The program that embeds it has no
address bar, no console and no developer tools of its own. The established answer on other
platforms is an opt-in switch on the view and a tool on the development machine:

- `WKWebView.isInspectable` (iOS 16.4 and later), with Safari Web Inspector over USB.
- `WebView.setWebContentsDebuggingEnabled(true)` on Android, with `chrome://inspect` over the
  Chrome DevTools Protocol.

BubblePopView on the iPhone is in this position today. On 2026-12-03 the questions "does a tap
reach the page", "did sound start", "which frames are slow and why" each needed a new build with
a new print line, a person to tap the screen at the correct time, and a text log read by hand.
Section 9.12 of `2026-12-03-bubblepopview-frame-path.md` is an example: the slow path after a tap
was found only because the owner tapped the screen during a timed run.

## 2. What exists

### 2.1 WebDriver classic (Lean, one listener in a test runner)

- Lean modules in `formal/lean4/L4Factoidal/WebDriver/`: `Gate.lean` (whether the endpoint
  starts, whether a request is let in), `Protocol.lean` (the command table of WebDriver section
  6.2, session commands), `Window.lean`, `Page.lean` (page commands), `Actions.lean`,
  `Input.lean`, `Touch.lean`, `Keys.lean`.
- `Gate.isLoopback` accepts only `127.0.0.1` and `::1`. Theorems: `start_off`, `start_default`,
  `start_not_loopback`, `start_no_entropy`, `start_secret_length`, `admit_no_secret`,
  `admit_origin`, `admit_locked`, `admit_failures_mono`, `admit_refused_counts`.
- `Page.step` implements: navigate, current URL, refresh, title, page source, find element(s),
  active element, tag name, text, attribute, property, CSS value, element rect, enabled,
  selected, shadow root, execute script (synchronous). Every other command answers
  `unsupported operation`: element click, clear and send keys; perform and release actions;
  execute async script; screenshots; cookies; print.
- Engine side, `labs/demos/foafnaut/WebScripts.lean`: the `scriptSession` actions
  `webdriverStart` (makes the risk acceptance only when the request has `dangerouslyEnable: true`,
  calls `Gate.start`, gives back the secret) and `webdriver` (`Protocol.handle`, `Window.answer`,
  `Page.step`; a script call goes through the page prelude's `webdriverCall`).
- The `actions` action of `scriptSession` is the input path (`performInput`,
  `WebDriver.Actions.perform`, `PageEvents.dispatchLow`). The WPT test driver uses it. The HTTP
  endpoint does not route `POST /session/{id}/actions` to it.
- The only listener: `tests/browser-wpt/testharness-run.ts`
  (`--dangerously-enable-webdriver-endpoint`, `Deno.serve` on 127.0.0.1).
- Score, first run of 2026-11-27 (`skills/wpt-runs/SKILL.md`): 889 passed, 1,982 failed and
  1,033 errored (out of 3,904 subtests of `webdriver/tests/classic/`).

### 2.2 WebDriver BiDi (Lean stage 1, no listener)

`formal/lean4/L4Factoidal/WebDriver/BiDi.lean`: `connect` (through `Gate.admit`), message
parsing, `session.status`, `session.new`, `session.end`, `session.subscribe`,
`session.unsubscribe`, `browsingContext.getTree`, `browsingContext.navigate`. Every other command
answers `unknown command`. No host has a WebSocket listener. Plan and stages:
`2026-11-27-foafnaut-webdriver-bidi.md`.

### 2.3 Chrome DevTools Protocol

No server. The protocol is used only as a client, to drive headless Chrome in test tools
(`labs/demos/foafnaut/hub_*_check.mjs`, `tests/browser-wpt/reftest-gpu-check.mjs`,
`labs/demos/foafnaut/realpages/snapshot.ts`).

### 2.4 Timelines

`labs/demos/foafnaut/tools/trace_to_perfetto.py` reads the JSON lines of
`run_html.ts --log-all --perf-summary` and writes a Trace Event Format file for
https://ui.perfetto.dev or the Chrome DevTools Performance panel. It converts records that have
a numeric time `t`. The iPhone host's records (`bubblepopFrames`, `bubblepopTouch`,
`bubblepopTurn`) have no `t` and are one-second totals or slow-event lines, so they do not
convert. The reader for them is `tools/ios/frame-record.py` (statistics, no timeline).

### 2.5 The iPhone host

- `tools/ios/BubblePopView.m` sends each touch as a WebDriver pointer action sequence through
  the `actions` action (source `touch1`, pointer type `touch`). Lean decides the hit target and
  user activation.
- `tools/ios/view-host/src/lib.rs`: `bpk_view_query` passes any JSON request to the engine's
  `web_session_call`. The actions `webdriverStart` and `webdriver` are in the same engine
  library that the device build compiles, so the WebDriver logic is in the app already. Not
  tested on a device.
- No iOS file opens a socket. Launch arguments: `-BubblePopRenderScale`, `-BubblePopShaderTest`,
  `-BubblePopGpuLoop`.
- `tools/ios/touch-replay.py` sends scripted touches to the engine library on Linux or macOS.
  Nothing sends scripted touches to the app on the phone.

## 3. Gaps for four uses

| Use | Reuse | New |
|---|---|---|
| Send a tap or an action sequence to the app from the development machine | the `actions` request that the host sends for a touch; `Gate`, `Protocol.handle` | scripted actions from a file (stage 0); a loopback listener in the app and a route from the Mac to the phone's loopback (stage 1); `Page.step` cases for perform actions, release actions and element click (stage 2) |
| Read the page's state | execute script, find element, element rect, page source, title (they work in the `webdriver` action today) | the transport (stage 1); execute async script; console lines as events (BiDi `log.entryAdded`, stage 3) |
| Screenshot | the host's one snapshot (`writeSnapshot`, 3 s after start); the engine's CPU render (`cpu: true`) | a `takeScreenshot` case in `Page.step`: PNG from the CPU render, or a read of the drawable (stage 2) |
| Frame timeline | `trace_to_perfetto.py`; the time split of `bpk_view_timing` | one record for each frame, turn and touch, with a time, behind a launch argument (stage 0) |

## 4. Stages

**Stage 0: scripted input and a timeline, with no listener.** No new security surface.

- Launch argument `-BubblePopActions FILE`: a file in the app bundle with WebDriver action
  sequences and their times (the format of `tools/ios/touch-replay.py`). The host sends each
  sequence through the `actions` request at its time. A phone run then has a tap at a fixed
  time with no person, and the same file runs on Linux.
- Launch argument `-BubblePopTrace 1`: one line for each frame (`t`, the time split, the frame
  class), each turn and each touch, in the record form that `trace_to_perfetto.py` reads. Off by
  default: a line for each frame costs time in the frame.
- Check: the tap-at-32-s run of section 9.12 of the frame path record, with no person, and its
  timeline opened in Perfetto.

**Stage 1: the WebDriver endpoint in the app.** A new listening surface (section 5).

- A listener on `127.0.0.1` in the view host, off by default, started only by a launch argument
  whose name starts with `-BubblePopDangerously`. For an app that embeds BubblePopView: a
  property on the view that the app sets in its code, off by default (the form of
  `WKWebView.isInspectable`).
- Requests go to the main thread and then to the `webdriver` action, with path, `Host` and
  `Origin` unchanged, so that `Gate.admit` decides.
- Route from the Mac: a USB forward to the phone's loopback (usbmux; for example the `iproxy`
  tool of libimobiledevice). Not tested. `Gate.isLoopback` refuses every other address
  (theorem `start_not_loopback`); a listener on a network address needs a change of `Gate` and
  an owner decision.
- A page loaded in the app comes from the `start` request, not from a fetch: the host handles a
  `navigate` answer by a new `start`.

**Stage 2: the commands a webview needs.** `Page.step` cases for perform actions and release
actions (to `performInput`), element click, take screenshot, execute async script. Each is also
a gain in the `webdriver/tests/classic/` score.

**Stage 3: BiDi on the same listener.** WebSocket transport; `script.evaluate`,
`log.entryAdded`, `input.performActions` (stages 3, 4 and 6 of the BiDi record). Firefox's
remote tools and WebDriver clients speak BiDi.

**Stage 4: Chrome DevTools Protocol.** Only the parts that Chrome's own panels need (decision of
2026-11-27). Not started.

## 5. Security rules that stage 1 must meet

From `skills/lean-risk-flags/SKILL.md`, CLAUDE.md ("Experimental code notice") and section 5 of
`2026-10-28-feature-combination-safety.md`:

- Off by default; the only way on is an option named `dangerously…`, chosen by a person; not
  reachable from page content.
- One acceptance of `Risk.webdriverEndpoint` (`formal/lean4/L4Factoidal/Risk.lean`), with a
  comment that names who decided, and a row in the register of open risks. A new acceptance
  needs the owner.
- The host binds only the address that `Gate.start` allowed. The 128-bit secret is in the path
  and is given only to the person who started the app.
- The experimental code notice and a warning on standard error at start. The survey found no
  such notice in `tests/browser-wpt/testharness-run.ts`, the listener that exists today; the
  landing of this record adds both lines there.
- The ten items of the feature-combination gate in the design record and the PR. The limits on
  message size and connection count (I13) are not enforced today
  (https://github.com/danbri/factoidal-core/issues/1203): an expected-failure test and the open
  issue.

## 6. Decisions for the owner

1. Route from the Mac to the phone: a USB forward to the phone's loopback, with no change to
   `Gate` (proposed), or a listener on a network address (needs a change of `Gate`).
2. Accept `Risk.webdriverEndpoint` for the iOS test app behind a launch argument.

Stage 0 needs neither.

## 7. Not in this record

MCP served by the browser (https://github.com/danbri/factoidal/issues/1121), the console of
https://github.com/danbri/factoidal-core/issues/372, and remote debugging of the desktop
browser's own window (the BiDi record covers it).

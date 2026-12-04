# Remote debugging and automation for BubblePopView (the webview case)

Date: 2026-12-03. Status: survey done; the owner decided the two questions of section 6 the same
day (a WebDriver endpoint behind a `dangerously` launch argument, over Wi-Fi, no cable); stage 0
and stage 1 are in work; nothing of stage 1 is built or tested yet.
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
| Send a tap or an action sequence to the app from the development machine | the `actions` request that the host sends for a touch; `Gate`, `Protocol.handle` | scripted touches by launch argument (stage 0); a listener in the app on the Wi-Fi address and the network mode of `Gate` (stage 1); `Page.step` cases for perform actions, release actions and element click (stage 2) |
| Read the page's state | execute script, find element, element rect, page source, title (they work in the `webdriver` action today) | the transport (stage 1); execute async script; console lines as events (BiDi `log.entryAdded`, stage 3) |
| Screenshot | the host's one snapshot (`writeSnapshot`, 3 s after start); the engine's CPU render (`cpu: true`) | a `takeScreenshot` case in `Page.step`: PNG from the CPU render, or a read of the drawable (stage 2) |
| Frame timeline | `trace_to_perfetto.py`; the time split of `bpk_view_timing` | one record for each frame, turn and touch, with a time, behind a launch argument (stage 0) |

## 4. Stages

**Stage 0: scripted input and a timeline, with no listener.** No new security surface.

- Launch argument `-BubblePopTaps "X,Y@MS;X,Y@MS"`: scripted touches in the form of `--tap` of
  `tools/ios/touch-replay.py` (CSS px, ms after the start of the session), and a drag form
  `X1,Y1>X2,Y2@MS+DURATION`. The host sends each one through the `actions` request at its time,
  as it does for a real touch. The value comes from the launch arguments only: no file, no
  socket. A phone run then has a tap at a fixed time with no person, and the same script runs on
  Linux. (The first form of this record named a file in the app bundle; a launch argument needs
  no new build for a new script.)
- Launch argument `-BubblePopTrace 1`: one line for each frame (`t`, the time split, the frame
  class), each turn and each touch, in the record form that `trace_to_perfetto.py` reads. Off by
  default: a line for each frame costs time in the frame.
- Check: the tap-at-32-s run of section 9.12 of the frame path record, with no person, and its
  timeline opened in Perfetto.

**Stage 1: the WebDriver endpoint in the app, over Wi-Fi.** A new listening surface (section 5).
The owner decided the route on 2026-12-03 (section 6): Wi-Fi, no cable.

- Launch argument `-BubblePopDangerouslyEnableWebDriverOverNetwork CLIENT`. `CLIENT` is the IPv4
  address of the one machine that may connect (the Mac's address on the same network; the Mac
  script reads its own address and gives it). Without the argument there is no listener. Optional
  `-BubblePopWebDriverPort N` (default 4444). The value comes from the launch arguments only; page
  content cannot reach it. For an app that embeds BubblePopView this argument does not exist: such
  an app keeps loopback only until the owner decides otherwise.
- `Gate` gets a network mode (`Gate.Launch.network`), accepted by a second risk token
  `Risk.webdriverEndpointNetwork`. `Gate.start` in network mode allows the bind only when the
  address and the client are private IPv4 addresses (10.0.0.0/8, 172.16.0.0/12, 192.168.0.0/16);
  it refuses the wildcard address, a public address and IPv6. The loopback mode, its theorems and
  its one acceptance do not change.
- The host finds the address of the Wi-Fi interface, asks Lean (`webdriverStart` with
  `dangerouslyEnable: true`, `dangerouslyEnableNetwork: true`, `address`, `client`, `port`), and
  binds exactly the address and port that Lean allowed. It prints the experimental code notice, a
  warning, and one line with the endpoint URL (the secret is in the path) on standard output, which
  `devicectl --console` carries to the Mac. It does not write the secret to the system log.
- Each request goes to the main thread and then to the `webdriver` action with its path, `Host`,
  `Origin` and the peer address of its connection. `Gate.admit` decides: the peer is the client,
  no `Origin`, `Host` is this address and port, the path starts with the secret, the endpoint is
  not locked.
- The listener is Rust `std::net` in the view host, in a module with no iOS dependency, so that
  its tests run on Linux. Limits in the listener: one connection at a time, a request head of at
  most 16 KiB, a body of at most 1 MiB, a read timeout; over a limit the connection is closed.
- A page loaded in the app comes from the `start` request, not from a fetch: the host handles a
  `navigate` answer by a new `start`.
- Mac side: `tools/ios/wd.py` (Python standard library only) reads the endpoint line of a console
  file and sends commands (`status`, `title`, `exec`, `rect`, `tap`, `screenshot`). A WebDriver
  client of another project can use the same URL as its remote end.
- iOS local network privacy: `Info.plist` gets `NSLocalNetworkUsageDescription`. iOS asks the
  person once to allow the app to use the local network; the person must allow it. Not tested:
  whether an incoming connection alone makes iOS show that question. If it does not, the host
  makes one outgoing connection attempt to the client address at start.
- Not tested, for a later stage: `devicectl` reaches the phone over Wi-Fi through an encrypted
  tunnel of the operating system. If a listener on the phone is reachable through that tunnel, no
  secret goes in clear text. This needs a test on the Mac and the phone, and an IPv6 rule in `Gate`.

**Stage 2: the commands a webview needs.** `Page.step` cases for perform actions and release
actions (to `performInput`), element click, take screenshot, execute async script. Each is also
a gain in the `webdriver/tests/classic/` score.

**Stage 3: BiDi on the same listener.** WebSocket transport; `script.evaluate`,
`log.entryAdded`, `input.performActions` (stages 3, 4 and 6 of the BiDi record). Firefox's
remote tools and WebDriver clients speak BiDi.

**Stage 4: Chrome DevTools Protocol.** Only the parts that Chrome's own panels need (decision of
2026-11-27). Not started.

## 5. Security of stage 1

### 5.1 Rules

From `skills/lean-risk-flags/SKILL.md`, CLAUDE.md ("Experimental code notice") and section 5 of
`2026-10-28-feature-combination-safety.md`:

- Off by default; the only way on is an option named `dangerously…`, chosen by a person; not
  reachable from page content.
- Two risk tokens in `formal/lean4/L4Factoidal/Risk.lean`: `Risk.webdriverEndpoint` (an endpoint
  exists) and `Risk.webdriverEndpointNetwork` (it is bound to a network address). Each has one
  acceptance for the iOS test app, with a comment that names the owner's decision, and a row in
  the register of open risks.
- The host binds only the address that `Gate.start` allowed. The 128-bit secret is in the path
  and is given only to the person who started the app.
- The experimental code notice and a warning at start. The survey found no such notice in
  `tests/browser-wpt/testharness-run.ts`, the listener that exists today; the landing of this
  record added both lines there.

### 5.2 Threats of the network mode

The loopback mode's table is in `2026-11-14-input-webdriver.md`. The rows that change:

| Threat | Loopback mode | Network mode |
|---|---|---|
| Another machine | no packet reaches the endpoint (`start_not_loopback`) | packets from the same network reach it. Let in: one client address, with the secret. The address check stops a machine that only connects; it does not stop a machine that can take the client's address on that network |
| Reading the traffic | not possible from another machine | HTTP in clear text: the secret, the commands and the page's answers can be read by a device that can capture the network's traffic. With the secret that device controls the page while the endpoint is on. **Accepted risk** (`Risk.webdriverEndpointNetwork`): use only on a network where each device is trusted |
| A web page in a browser on the same network posting to the port | `Origin` refused; `Host` check | the same: `Origin` refused (`admit_origin`); `Host` must be this address and port; and the page's machine is not the client |
| Guessing the secret | lock after 16 refusals | the same lock; a refused peer is counted too |
| The app left running with the endpoint on | ends with the process | ends with the process; the launch argument is needed again at each start; one line on the console at start says that the endpoint is on |
| A device that is not the client locks the endpoint | not possible from another machine | a device on the network that is not the client can lock the endpoint with 16 connections (each refused peer is counted). The endpoint then refuses all requests until the app starts again. This is the conservative choice: it is a denial of service, not a disclosure |

Not protected in stage 1, stated here so that nobody reads more into the gate: confidentiality
of the answers, and a network attacker who is on the path. TLS or signed requests are a later
decision of the owner; the crypto would come from a verified source (`skills/crypto-policy`).

### 5.3 Gate for a new surface (the ten items)

1. Kind: listener (HTTP, one port, in the iOS test app).
2. Principal: the holder of the secret at the client address. `Gate.admit`; the secret reaches
   the person through `devicectl --console`.
3. Access decision: `Gate.admit`, called by `Protocol.handle` before anything else. A refused
   request changes nothing but the count: `handle_refused`, `handle_no_secret`.
4. Credentials: the secret, received in each request path, in clear text (5.2). The endpoint
   sends no credential. No TLS.
5. Outbound requests: none from the endpoint. `navigate` gives the URL back to the host; a load
   from the network follows the page fetch rules.
6. Browser reach: no CORS headers; a request with `Origin` is refused; `Host` must be this
   address and port.
7. Limits: one connection at a time, 16 KiB head, 1 MiB body, read timeout (in the listener);
   the lock after 16 refusals (in Lean). The WebSocket limits of
   https://github.com/danbri/factoidal-core/issues/1203 are for BiDi (stage 3), not this stage.
8. Records: the console line with the endpoint. No request bodies in the one-second records.
9. Rows: a new row "WebDriver endpoint on a network address (iOS test app)" in section 7 of
   `2026-10-28-feature-combination-safety.md`, with invariants I2, I4, I7 and I13 and the
   theorem names of the Lean landing.
10. Defaults and notice: off; the notice and the warning at start; the option name starts with
    `-BubblePopDangerously`.

Perform Actions, Release Actions and Take Screenshot answer the WebDriver error `unsupported
operation` on this endpoint until the host gives them its input path and its frame
(https://github.com/danbri/factoidal-core/issues/1386; expected failures in
`tools/ios/test_wd_endpoint.py`).

## 6. Decisions of the owner

The two questions were: (1) the route from the Mac to the phone: a USB forward to the phone's
loopback with no change to `Gate`, or a listener on a network address; (2) accept
`Risk.webdriverEndpoint` for the iOS test app behind a launch argument.

Owner, 2026-12-03, verbatim: "2 dangerously webdriver, over wifi not need cable".

So: the endpoint is accepted for the iOS test app behind a `dangerously` launch argument, and the
route is Wi-Fi with no cable. The limits of the network mode in section 4 (one private address,
one client, no wildcard) and the reading that the decision is for the iOS test app only are the
coordinator's, not the owner's words.

## 7. Not in this record

MCP served by the browser (https://github.com/danbri/factoidal/issues/1121), the console of
https://github.com/danbri/factoidal-core/issues/372, and remote debugging of the desktop
browser's own window (the BiDi record covers it).

## 8. State on 2026-12-04 (answer to the owner)

Owner, 2026-12-04, verbatim: "did we finish wiring up rich remote debug API - like chrome devtools
API? do we need more?"

The answer was "no, not finished". The state by part:

- **WebDriver classic**: in Lean (`formal/lean4/L4Factoidal/WebDriver/`: `Actions`, `BiDi`,
  `Capture`, `Errors`, `Gate`, `HostKeys`, `Input`, `Keys`, `Page`, `Protocol`, `Touch`, `Window`).
  The full Web Platform Tests runs include the classic WebDriver tests since 2026-11-27: 889 pass,
  1,982 fail, 1,033 error (out of 3,904 subtests),
  https://github.com/danbri/factoidal-builds/actions/runs/45934172247 (full WPT run).
- **WebDriver BiDi**: stage 1 only: `session.status`, `session.new`, `session.end`,
  `session.subscribe`, `session.unsubscribe`, `browsingContext.getTree`, `browsingContext.navigate`.
  Open: https://github.com/danbri/factoidal-core/issues/1203 (BiDi stage 1 shortfalls).
- **Chrome DevTools Protocol**: none. Chrome's own panels cannot attach. Open:
  https://github.com/danbri/factoidal-core/issues/372 (developer tools: console input, MCP server,
  BiDi, Chrome DevTools Protocol).
- **Timelines**: `labs/demos/foafnaut/tools/trace_to_perfetto.py` writes the desktop host's trace
  records as a Trace Event Format file for Perfetto.
- **iPhone host** (phone build 14): the endpoint is in the app behind
  `-BubblePopDangerouslyEnableWebDriverOverNetwork CLIENT` (port option `-BubblePopWebDriverPort N`,
  default 4444; listener `tools/ios/wd-listener`); `-BubblePopTrace` and `-BubblePopSnapshotAt`
  write frame records and a window picture. No run on the phone has passed the endpoint option.

Proposed order after release 0.42.0 (coordinator's proposal, not a decision of the owner):

1. The first phone run of the endpoint, on one Wi-Fi network (iOS asks one time to allow local
   network use).
2. The phone's frame records as a Perfetto timeline.
3. BiDi `script.evaluate`, `log.entryAdded` and `browsingContext.captureScreenshot`.
4. No Chrome DevTools Protocol now: add a part of it only where a Chrome panel is needed.

Open decision: `Gate` refuses a Tailscale address (100.64.0.0/10), so the endpoint cannot be
reached when the phone and the Mac are on different networks. See
`docs/designissues/2026-12-04-ios-delivery-across-networks.md`, section 6.

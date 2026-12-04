# Foafnaut 0.42.0 release: the ident demo

EXPERIMENTAL UNDER-REVIEWED CODE - USE WITH CARE - DO NOT CREATE PUBLIC SERVICES USING THIS WITHOUT CAREFUL INDEPENDENT EXPERT REVIEW.

This release has one demonstration: the Foafnaut ident. It is a 30 second animation in CSS and
SVG with a Web Audio score. Foafnaut's own engine draws it and makes its sound. No engine of
another browser is used.

The page is `foafnaut-ident.html` in the browser's built-in pages. The new tab page has a link to
it. The same bytes are the page of the iPhone test app.

## How to try it

These commands give this release after its packages are published. The release issue at
the end of this note shows the state.

- **Apple Silicon Mac.** `npm install -g @factoidal/core`, then `foafnaut --update`, then
  `foafnaut`. Open the ident from the new tab page. Click "Tap to play with sound" for the sound.
  The package has an ad hoc signature. It is not notarized.
- **Linux x86-64.** `npm install -g @factoidal/core`, then `foafnaut --native --update`, then
  `foafnaut --native`. For sound, set `FOAFNAUT_AUDIO_SINK=alsa`
  (https://github.com/danbri/factoidal-core/issues/1410, Linux desktop: no sound by default).
- **In another browser (the Hub).** Not offered for this demo. On the published Hub engine, with no
  WebGPU, the page drew one frame and no animation, and the Hub has no sound
  (https://github.com/danbri/factoidal-core/issues/1408, Hub: the ident page).
- **iPhone.** The test app installs from Xcode on the owner's devices only. Phone build 14, the
  engine of this release, is built for the phone. It was not installed on the day of the release:
  the phone and the build machine were on different networks, and Apple's device connection
  needs one network or the cable
  (`docs/designissues/2026-12-04-ios-delivery-across-networks.md`). The newest phone build with
  measured numbers is build 13.

## What the work on this page changed

The first phone build of 2026-12-02 drew the page at 3.9 frames each second. Phone build 13
(commit `af8dd79c89a3`) serves 58.4 frames each second at 60 ticks from 5 to 20 s of the story and
60.0 of 60 after 25 s, at the full resolution of the screen (scale 3), with sound. At 120 ticks
it serves 115.1 and 120.0 of 120. The longest frame after the first 5 s is 33.3 ms.

The engine of this release is phone build 14 (app source commit `653062724246`). It adds the sound
repair and the page start repairs to build 13. It is not measured on the phone yet. On Linux its
gates pass: the picture compare of the layers path against the plain path on the page of the app
and on a set of 14 pages at scale 2 and at scale 3 (6 pass, 0 fail, 8 pages make no layer, at each
scale), and the frame budget gate (104 checks, 85 pass, 0 fail, 19 expected failures, 0 stale).

The changes are in the engine and in shared host code. None of them names the page.

- CSS animations of `transform` and `opacity` are computed in the render call. They need no
  script turn and no layout for each frame.
- Compositor layers on the GPU are the default frame path of BubblePopView on iOS. The plain
  path is kept for a device that is short of memory or whose GPU refuses the work. The desktop
  window does not ask for layers yet (https://github.com/danbri/factoidal-core/issues/1407).
- A frame with a new layout took 180 to 228 ms on the phone. It takes 33 ms.
- A script turn that changes nothing makes no layout.
- The Web Audio engine sends each audio buffer one time, and computes no kernel when no node is
  active. On Linux the gate count of kernels for one quantum at rest is 0. Phone build 13, which
  does not have this repair, used 445 ms of CPU each second at rest on the engine's task threads.
- The start of a page costs fewer instructions: session creation 1,605 M to 837 M, the first
  script turn 8,864 M to 7,780 M (Linux instruction counts). On the phone, build 13 shows the
  first picture 415 to 443 ms after the start of the app.
- BubblePopJS: `%` of two integral numbers below 2^53 uses no big integer.
- Tools: a frame budget gate with budgets in the repository (`tools/frame-budget.py`, 17 runs on 8 documents),
  a picture gate for layers against the plain path (14 pages), instruction counts for one render
  call, one record each second on the device, CPU by thread group, the phone build chain as a
  script, and a check of the engines build that runs with no Emscripten
  (`tools/engines-lab-check.py`).

Record of each phone build, with its commit id:
`docs/designissues/2026-12-03-bubblepopview-frame-path.md`, section 9.

## What this release does not show

This is one page. The numbers above are for it.

- No other page has been measured on the phone.
- On the desktop, the real pages survey of 2026-11-25 had 24 everyday pages: 6 usable, 17 slow,
  1 unusable.
- Web Platform Tests: 92.82% of 2,275,702 subtests at release 0.38.1 (85.49% without
  `encoding/`).
- The iPhone host has no scroll, no network request and no tabs. It is the first stage of the
  browser on iOS (https://github.com/danbri/factoidal-core/issues/1337, iOS host and BubblePopView).

After this release, speed work is judged on a set of pages of different kinds. Plan:
`docs/designissues/2026-12-04-ident-demo-release-and-general-picture.md`, section 5.

## Open items

Each one has an issue. None of them held the release.

- https://github.com/danbri/factoidal-core/issues/1389 (steady frame: no engine call on a tick
  where nothing can change; audio turns at rest).
- https://github.com/danbri/factoidal-core/issues/1383 (compositor layers: the memory peak of 481
  to 578 MB during motion on the phone).
- https://github.com/danbri/factoidal-core/issues/1384 (cost of one sound quantum).
- https://github.com/danbri/factoidal-core/issues/1398 (start of a page: one frame of 168 to
  474 ms in the first 2 s).
- https://github.com/danbri/factoidal-core/issues/1391 (pages that make no layer).
- https://github.com/danbri/factoidal-core/issues/1404 (a frame budget count that is not stable
  between runs).
- https://github.com/danbri/factoidal-core/issues/1386 (remote debugging and automation of
  BubblePopView).
- https://github.com/danbri/factoidal-core/issues/1229 (the Hub engine link on Linux).
- https://github.com/danbri/factoidal-core/issues/1407 (the desktop window asks for no compositor
  layers; with layers asked at 1512x982 CSS pixels and scale 2, 880 of 880 frames fall back to
  the plain path, 863 of them for a raster above the size limit).
- https://github.com/danbri/factoidal-core/issues/1408 (Hub: the ident page draws one frame; no sound).
- https://github.com/danbri/factoidal-core/issues/1409 (the chip reads "Sound: on" when no sound can
  play).
- https://github.com/danbri/factoidal-core/issues/1410 (Linux desktop: no sound by default).
- https://github.com/danbri/factoidal-core/issues/1411 (the SVG style sheet reader refuses a CSS
  string).
- https://github.com/danbri/factoidal-core/issues/1414 (compositor snapshot: a Thunk in a value
  shared with tasks).
- https://github.com/danbri/factoidal-core/issues/551 (engine size: the renderer Wasm is 2.78%
  larger than at release 0.38.1; the size reference was moved for this release).
- https://github.com/danbri/factoidal-core/issues/1415 (30 Lean modules are reached by no build
  root; none is in the work of this release).
- https://github.com/danbri/factoidal-core/issues/1416 (three stale Hub node tests).
- https://github.com/danbri/factoidal-core/issues/1417 (the status page is at its paint budget).

Builds, checks and the state of the packages of this release:
https://github.com/danbri/factoidal-core/issues/1406 (release 0.42.0: the ident demo).

Claims: 13 in foundation/claims.toml (0 reviewed by the owner); `python3 -I tools/claims-gate.py` exit 0.
Defects found by proof since the last release: 0 in danbri/factoidal-core (label found-by-proof); danbri/factoidal was not counted (the release session has no access to it).

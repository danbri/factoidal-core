# Ordinary browser compositor comparison

This harness (`tools/ios/test_browser_compositor.py`) uses
the existing `replay-frame-loop.py` ABI helpers and CPU composite reference. It
does not draw a GPU surface, run UIKit/AppKit, or measure installed frame cadence.
The baseline is the verified exact-source 7843b00 package, whose shared library
SHA-256 is `542c315d99d712569a4d2103dce999026d59ee46b63a4ae41d5cefb7d8beb4ab`.

## Frozen workload and counts

The viewport is **400 × 300 CSS points**, at backing scales 1 and 2. Browser
chrome's actual device-pixel height is obtained from `shellInfo` and recorded;
the harness does not guess or subtract a hard-coded height. There are five
generic timed cases:

| Case | Startup / shell | Purpose |
| --- | --- | --- |
| HTML transform/text/link | Ordinary Lean startup plans; shell and native hit token | Required plain `no-layers` control: HTML transforms are outside current paint targets; keep real moving HTML and link ownership |
| Mixed HTML/SVG/text/link | Ordinary Lean plans; shell and native hit token | Required composite: animated SVG inside ordinary HTML, with positive HTML page-link hits |
| Standalone SVG opacity | Ordinary plans and liberal SVG document input; shell and native hit token | Required composite: CSS opacity and a base rectangle at y=900 translated into view; negative page-link hits |
| Existing phone content-key fixture | Existing direct BubblePop session startup; no shell or native token | Positive control for the already working phone compositor path |
| Static HTML text/link | Ordinary plans; shell and native token; no session expected | No-animation overhead and explicit `no-layers` fallback control |

The shell-free fixture is read directly from
`tools/ios/fixtures/layers-content-key.html`; its actual source hash is recorded.
The four browser fixtures are adjacent to this contract. No fixture identifies
itself to the engine or uses a fixture-specific rendering path.

Correctness uses **14 staged samples for each of three HTML cases**, **12 for
standalone SVG**, and **7 for the phone control**, at both scales: **122
independent frame pairs**. Every pair
has its own plain and composite-session histories. Browser stages are initial,
identical repeat, moving, loading B, loading A again, scroll B, scroll repeat,
scroll A again, Find, selection, splash, clear marks, animation end, and repeated
end. Standalone SVG omits Find and selection: its SVG text enters as primitives,
not the ordinary WebRender glyph runs required to make those marks. The actual
Find/selection marks are mandatory on all three HTML cases. A→B→A occurs under
the same document/layout. The phone samples are initial,
repeat, 256, 512, 1024, 2048, and repeated 2048 ms.

Timing uses **33 ordered render samples per workload/scale/mode**, at 16 ms
cadence, in fresh sessions separate from correctness. Browser mutations occur at
indices 8 (loading B), 16 (loading A), and 24 (wheel -80); the remaining frames
are labelled by their homogeneous chrome/scroll state. The phone control has no
shell mutations. One run is `5 × 2 × 2 × 33 = 660` render calls. Five baseline
runs are **3,300 calls**; five candidate runs add **3,300**, for **6,600** render
calls in five before/after pairs. Initial, mutation, and steady-state samples are
retained separately, with every raw ordered observation. No pooled percentile
is reconstructed from per-run summaries.

`--quick` correctness is an explicit preflight subset: one scale (1×), first
three stages per workload, **15 frame pairs**. It does not replace the 122-pair
acceptance run. `plan` emits the complete machine-readable workload before any
library is loaded. Requests, fixture hashes, helper hash and harness hash are
retained with every receipt.

An additional isolated session for each animated browser fixture/scale issues
two shell-free composite renders and `layerCount` queries: **12 eligibility
renders** in the full run, **6** in quick mode. This records whether plain HTML
actually has compositor layers independently of native-token fallback. It is
never used as the picture reference for either compared browser stream.

## Exact startup and frame requests

Each mode has a different `web_session_new` handle. Both receive the same source,
resources, viewport, font bytes and input times. Plain reference rendering never
runs on the composite session. The harness carries host facts and Lean replies;
Lean owns the plans, fonts, chrome, scroll and animation values.

For ordinary fixtures, startup follows the current native host:

1. `historyPush` from `{entries:[],index:0}`, followed by `shellCommitFocus` and
   `shellEdit` only if Lean requests address focus.
2. `inspect` establishes author-script count and form presence. `scriptPlan`
   uses `setting:""`, `host:"native"`, and those inspected facts. An author run
   would be checked through `scriptSession/info` and a second `scriptPlan`.
3. Retain `plan.render` unchanged in document requests and session layout. If
   `plan.run` is false, ask `documentRuntimePlan` using the complete source and
   viewport. Start only the returned BubblePop input-only plan; assert
   `startSession:true`, `engine:"bubblepop"`, `inputOnly:true`,
   `runPageScripts:false`. The static control must decline a session.
4. Before start/frame as required, query `bundledFonts` with commands, URL,
   viewport and shell; load each requested adjacent font through
   `web_session_font_call_bin`, verifying its SHA-256, family and nonzero glyph
   count. Record all loaded font requests and the verified 38-file package.
5. `scriptSession/start` uses the chosen engine, document URL, resources `[]`,
   `tabTitleHint:true`, width, height, and layout options. Add `inputOnly:true`
   only when the Lean plan says so. Never grant audio.

At 2×, native viewport fields are **both** `zoomUnit:200` and
`textScalePercent:200`; at 1× they are omitted. The shell-free control uses the
same fixed viewport convention to isolate the shell boundary, with the existing
phone direct-session startup. It is not an installed-phone scale-policy test.
Standalone SVG inputs use `syntax:"xml"`, `liberal:true`, and resources `[]`,
including those layout fields in startup. No network is performed.

Presentation requests follow engine wakes through 16 ms ticks:

```json
{"op":"scriptSession","action":"presentation","session":"<own session>",
 "ms":"<now minus returned clock>","full":false,"compositor":true}
```

The start turn's commands are retained; subsequent commands/animated fields
replace them only when present. A frame carries the retained animation sample
and the exact `timelineMs` used for that visible frame.

The common frame body is:

```json
{"op":"render","url":"https://example.test/<fixture>","commands":[],
 "checks":false,"cpu":false,"layoutSections":true,"nativeAnimation":true,
 "shell":{"address":"<url>","focused":false,"canBack":false,"canForward":false,
          "scale":1,"scroll":0,"tabs":[{}],"active":0,"loading":null,
          "loadFailed":null,"nativeConsole":true,"script":"<Lean marker>"},
 "nativeScroll":true,"nativeLinkFrame":"<own last shown token>"}
```

Values shown as placeholders come from that session's receipts; all concrete
requests are recorded. Shell-free frames omit shell, nativeScroll,
nativeLinkFrame and layoutSections, preserving the existing phone packet
boundary. Ordinary startup render fields are copied unchanged. Find adds
`find:{query:"Moving",current:0}`; selection adds `selection:"all"`; splash
adds `splash:{ms:100,reduce:false}`. Wheel stages carry `wheelMotion:-80` or `80`.

Composite requests add:

```json
{"compositeLayers":1,"compositeHave":["<own held raster ids>"],
 "compositeShaders":"<own received shader version>",
 "layerLimits":{"textureDimension":8192}}
```

Correctness alone adds `compositeCpu:true` to this request and `cpu:true` to the
independent plain request. Timing never adds either CPU option. In fallback,
the candidate packet's scene data/tiles are compared byte-for-byte to the plain
CPU packet's scene; no extra reference render is injected into the candidate
session. Correctness queries and font I/O are excluded from timed renders.

## Acceptance and baseline boundaries

The established CPU gate is unchanged: **zero pixels above channel difference
64, at most 1% above 8, and no missing rasters**. The existing comparator's
premultiplied blend, edge coverage, rounding and fraction calculation are used
unchanged. Exact layout bytes, browser metadata and actual link-hit replies have
their own strict checks and are never relaxed by the picture tolerance. Tokens
are local capabilities: compare positive existence and hit results, never token
integers across independent sessions. Also query the previous shown token after
issuing the next frame, before acknowledging the new frame.

Final mode requires composite replies for mixed HTML/SVG and standalone SVG
and for the phone positive control. Find, selection and splash must explicitly
report `marks` fallback; clearing them must return the supported mixed browser to composite; standalone
SVG checks the same recovery after splash. Pure HTML transform remains a required
`no-layers` fallback, byte-for-byte equivalent to plain. Static control must stay non-animating and explicitly report
`no-layers`; its mark stages additionally report `marks`.

Only explicit `--baseline-mode` permits the historical native-token `marks`
fallback on otherwise supported browser frames, and only with the exact 7843
baseline library hash. It records those rows as **legacy fallback observations**,
not as candidate acceptance. It does not waive picture, metadata or hit failures,
and the phone control still must composite. The final candidate mode has no
fallback allowance for ordinary supported browser cases.

The pure HTML transform limitation is retained as required `no-layers` fallback
in both before and after runs, tracked under the existing paint/compositor scope
(#1233/#1383). A separate mixed HTML fixture carries the supported composite
acceptance; it does not substitute for or hide the pure HTML case. Any other
expected-composite fixture reporting `no-layers` is recorded distinctly in
baseline mode and fails final candidate acceptance. Every reason list is retained.

## Timing scope and provenance

`renderMs` retains `replay-frame-loop.py::render_raw`'s existing boundary:
`perf_counter` starts before Python `json.dumps(...).encode()` and the ctypes
call; it stops as the native call returns. It includes request serialization and
ABI/native engine work, and excludes packet copy, free, JSON/section decoding,
CPU comparison, GPU upload/drawing, display sync, startup, font I/O and scheduling.
Wrapper wall/CPU time is separately labelled and includes packet decoding; it is
not substituted for the call measurement.

Before/after libraries are loaded in **different subprocesses**. Each logical
run has ten isolated workload/scale children, each running plain and composite
(66 calls), for the same 660 calls/run. Pairs alternate complete before→after
and after→before runs; within each child plain/composite order alternates by
run index. Correctness uses the same workload/scale isolation. Each child keeps
the 8 GiB address-space bound; no two engine libraries are loaded together.
Every coordinator and worker explicitly sets `FOAFNAUT_LEAN_THREADS=2` before
loading an engine. This is the pool control read by `web_render_shim.c` in both
verified libraries. `LEAN_NUM_THREADS` and `LEAN_STACK_SIZE_KB` are Lean compiler
settings; they do not configure this loaded library's native pool or stack.
Receipts record the relevant environment, memory counters and whole-process
`Threads` count, which may also include non-Lean threads.
The current pre-change run is correctness/eligibility only. Five actual
alternating old/new timing pairs run after the candidate library exists; five
early baseline runs are not described later as interleaved observations.
Receipts contain UTC timestamps, machine/CPU description, load average, process
CPU activity snapshots, source/helper/fixture/library/font hashes, exact source
witness references, phase, animation time, packet bytes, raster activity, and all
raw timings. A maximum 1,200-second process cap and minimum 4 GiB free disk gate
apply. Contended or failed observations are retained and reported, not silently
discarded. These numbers cannot establish 55 Hz or installed browser parity.

## Preserved first preflight and unsupported-source control

`baseline-quick-01.json` remains unchanged. It exposed a harness assumption that
`scrollPosition` is always present (the native host updates it only when present),
and a separate real SVG hyperlink limitation. The original valid SVG source is
retained byte-for-byte as `fixtures/browser-standalone-link-unsupported.svg`. Its
`<a href>` currently makes the SVG reader report `SVG not drawn`, with diagnostic
`unsupported attribute on a: href`. A separate one-render-per-scale control
(**2 full / 1 quick diagnostic calls**) records that result; it is never counted
as rendered-link acceptance. If that diagnostic changes, the control requires
explicit review. The supported standalone compositor fixture removes only that
unsupported wrapper; the HTML fixtures retain mandatory positive page-link and
previously shown token checks. The baseline and updated source hashes remain
separate. No rendering tolerance changed.

## Commands and resource isolation

Run from the repository root; use fresh output names, because existing receipts
are never overwritten. `plan` and `--help` do not load an engine.

```sh
python3 tools/ios/test_browser_compositor.py plan --repo . --output /tmp/browser-plan.json
python3 tools/ios/test_browser_compositor.py check --repo . --lib "$baseline_engine" --baseline-mode --quick --output /tmp/browser-baseline-quick.json
python3 tools/ios/test_browser_compositor.py check --repo . --lib "$candidate_engine" --output /tmp/browser-candidate.json
python3 tools/ios/test_browser_compositor.py pair --repo . --before-lib "$baseline_engine" --after-lib "$candidate_engine" --output /tmp/browser-pairs
```

A full `check` runs one subprocess per workload/scale and collects every child
receipt into its parent JSON, preserving individual logs in a sibling `.parts`
directory. A failed child stays in the denominator; remaining independent
children continue. `--case` and `--scale` select a single bounded worker for
diagnosis, and the receipt records the reduced denominator. `measure` uses the
same isolation, with no CPU pictures. `pair` verifies identical harness, helper,
contract and fixture hashes across all ten complete old/new runs. Each complete
series has a 1,200-second cap; isolated children have a maximum 600 seconds and
8 GiB address space. Require at least 4 GiB free disk before starting.

The original single-process full baseline passed 115 rows, hit the 8 GiB cap
allocating a NumPy array at the first phone 2× row, and left six further phone
rows unattempted. Its receipt is retained. All seven phone 2× rows then passed
in a fresh process under the same cap. Thus all 122 distinct planned rows are
covered across those two receipts; this is explicitly not a fresh successful
single-process 122-row run. The per-workload/scale coordinator was added after
that result. The first candidate quick run passed 15/15 pairs. Its full isolated
run passed 97 of 99 attempted pairs out of 122 planned: mixed HTML/SVG 2× failed
at the initial CPU comparison and standalone SVG 2× at the repeated comparison,
both unable to allocate a 14.6 MiB NumPy array. All 12 eligibility renders and
both unsupported-source controls completed. Peak resident memory was below
392 MiB while virtual memory reached the unchanged 8 GiB limit. Both failed
workers and all unattempted rows remain in the receipt.

Those earlier attempts set the two Lean compiler environment variables but
omitted `FOAFNAUT_LEAN_THREADS`; the identical native shim therefore selected
its default pool of six workers on this host. The corrected protocol explicitly
sets the native pool to two, records the environment and actual process thread
count, and reruns the complete baseline and candidate matrices before timing.
The address-space limit, fixtures, picture tolerance, metadata checks, startup
plans and sample counts are unchanged. The earlier observations are retained;
they are not presented as runs under the corrected two-worker protocol.

The durable raw baseline observations and failure history are in
`docs/20261205-browser-compositor-baseline.json`. They are correctness evidence,
not timing measurements. No early five-run baseline timing series was run.
The next timing gate is five actual alternating before/after pairs with the
verified old library and a matching rebuilt candidate.

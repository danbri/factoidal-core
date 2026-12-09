---
name: rendering-performance
description: Checklist and tools that keep one frame of Foafnaut, BubblePopKit or BubblePopView inside its time budget. Covers the frame budget at 60, 90 and 120 Hz, the design questions to answer before code is written, the checks to run before a change lands (scene size, rows of invisible primitives, script turns in a frame, instructions for each render call, watched runtime functions, number conversions through Lean core), the checks on a device (build flags, time split of a frame, display rate), and the traps of 2026-12-03 with their cost. Use before any change to the paint path, scene compile, tile listing, shader, animation, host frame loop or device build; before you report a frame rate; and when a page is slow or its motion is not smooth.
---

# Rendering performance: frame budget, checklist, tools

Owner, 2026-12-03, verbatim: "We do not want to end up with graphics this slow and janky ever again so a
checklist and some built-in code based tooling would be invaluable here."

Why this skill exists: on 2026-12-03 the Foafnaut ident page ran at about 7 frames in a second on an iPhone.
A read of the whole frame path found the causes in one day
([`docs/designissues/2026-12-03-bubblepopview-frame-path.md`](../../docs/designissues/2026-12-03-bubblepopview-frame-path.md)).
None was hard to find. Each had been in the tree for weeks, because no check looked for it. One of them was
already a written rule of [`lean4-performance`](../lean4-performance/SKILL.md) with a tool; the tool only
listed, and no build ran it. So: a speed rule in this skill has a command, and where it can, a gate.

Tracking: https://github.com/danbri/factoidal-core/issues/1381 (frame path: 60 to 90 Hz on the iPhone, frame
budget gate). Targets for frames, hitches and jitter, with their evidence:
[`perceived-performance`](../perceived-performance/SKILL.md), section "Targets". Read that skill for how to
report a distribution; this skill is about where a frame's time goes and how to stop it from growing.

## Rules

1. A frame has a budget, and every stage reports its share: script, engine render call, decode and upload,
   wait for the drawable, GPU pass. Without the split, a slow frame does not say which stage to change.
2. A claim about cost names its measurement. Three "obvious" statements were wrong on 2026-12-03 (section
   "Traps", item 9).
3. Gate on counts (bytes, rows, primitives, calls, instructions): they repeat exactly on any machine. Report
   wall times with the machine load: on a shared machine they do not repeat.
4. Measure the worst frames, not a typical one. The ident page was 21,287 rows at 7.5 s and 134,363 rows at
   10.5 s (a zoom).
5. A change that makes a check pass removes the check's expected failure and lowers its budget in the same
   commit.
6. A fix whose cause is measured goes on the device, and is measured there, before work starts on a new
   measuring tool. A tool for the next question (for example a GPU cost proxy on another machine) waits
   until the known fixes are deployed. Owner, 2026-12-03, verbatim: "Metrics are essential BUT I am worried
   to see you messing with linux gpu mechanics when the expected fixes we know about are undeployed. Your
   fine grained metrics will be essential for squeezing out final efficiencies of course." Cost: on
   2026-12-03 the cull of invisible primitives was measured on Linux at 10:55 (render call 31.5 to 7.9 ms)
   and was not on the phone two hours later, while a session started a Linux tool to estimate GPU work.

## The budget

| Display rate | Period | Notes |
|---|---|---|
| 60 Hz | 16.7 ms | every iPhone; the limit in Low Power Mode |
| 90 Hz | 11.1 ms | head-mounted displays (WebXR) |
| 120 Hz | 8.3 ms | ProMotion iPhones and iPads; needs the Info.plist key of the device checklist |

The whole frame must fit in one period: all main-thread work between two display callbacks, and the GPU pass.
A frame that takes 17 ms at 60 Hz is shown for 33 ms. Work that does not have to be in the frame (script
turns for timers, layout of content off the screen, audio graph changes) runs on another thread or between
frames.

A time measured on the Linux VM does not give the time on the phone. On 2026-12-03 a script turn was 89 ms on the 4-vCPU cloud VM and 70 to
78 ms on the iPhone; no ratio for the render call is known, because the phone's "render ms" included the wait
for the drawable. Use Linux for counts and for before/after of the engine; use the device for the budget.

## Checklist 1: design, before code

Answer each question in the design record or the pull request. "Not known" is an answer; it becomes a
measurement task.

0. **What exists already?** Search the issues and `docs/designissues` for the stage that you change, and
   name the related work in your record. On 2026-12-03 the kept-frame protocol of November (issues
   [398](https://github.com/danbri/factoidal-core/issues/398) and
   [1124](https://github.com/danbri/factoidal-core/issues/1124)) was found to be reached only with
   `layers:true`; two hosts written later never sent it.
1. **What changes between two frames?** Only work that depends on a changed input may run in a frame. Test:
   send the same request twice; the second call must cost a small part of the first. (Finding 4.3: on the
   path that the iPhone host uses, the same request cost 29 ms each time.)
2. **What can paint no pixel?** Opacity 0, `visibility:hidden`, a transform with determinant 0, a shape off
   the canvas or cut away by a clip, a group with opacity 0. Each must cost a constant, not its geometry.
   (Finding 4.1: four ellipses with `opacity:0` were 77% to 97% of the scene rows.)
3. **Does the cost follow the screen or the document?** Curves are flattened to 1/64 device pixel after the
   full transform, so a shape under a zoom of 166 gets 166 times the segments, on the screen or not. Work
   must be bounded by what meets the canvas.
4. **In which form does a value cross a boundary?** Numbers stay numbers from the script or the animation to
   the scene. Text is parsed once, when the value is made. (A transform printed as text by the script turn
   and parsed again by the render call: `slotKey` 9.9%, `toTextPrecise` 3.9%, `transformList` 3.3% of a
   render call; each keyframe value matched against the CSS grammar again in every turn: 39% of a turn.)
5. **Which thread, and does a frame wait for a script?** An animation that is a function of time
   (`transform`, `opacity`) is computed in the render call; it needs no script turn. Input never waits for
   page scripts (owner, 2026-11-25, `CLAUDE.md`).
   The UI thread never waits for the engine: the iOS host in browser mode and the Android host post ticks
   and inputs to one render thread (`tools/ios/view-host/src/async_loop.rs`, issue 1505); a long layout
   shows as `renderMessageMsMax` and `ticksBusy` of the `bubblepopMain` record, and the main thread's
   longest call as `mainBlockedMsMax`. A new host input is a message of that queue, not a direct call.
6. **Which path does each host use?** Name the request fields that each host sends (`layers`, `have`,
   `shell`, `layoutSections`, `nativeAnimation`). A host that does not send the field does not get the fast
   path. State on 2026-12-03, by a search of each host's source: the Deno host sends `layers:true` and
   `have` (kept page layer, kept compile, byte patches, scroll in the band with no engine call); the Hub
   sends `layers:true` with no `have`; the Rust desktop host (`labs/demos/foafnaut/native-desktop`) sends `shell` with no `layers`; the
   iPhone host (`tools/ios/view-host`) sends neither. The last two get `WebDocument.plainArtifact`, which
   keeps an answer only when the whole request is the same and no animation value is present.
7. **What does one pixel cost on the GPU?** Samples for each pixel, times items listed in the tile, times
   the tests for each item. State it for the worst tile of the worst frame. (16 samples at edges; every
   listed item is tested, the hidden ones too; the grouped shader keeps three arrays of 64 for each sample.)
   Before a rule that does less work for a pixel with no edge, estimate the share of such pixels from
   pictures (`tools/frame-budget/edge-share.py`: 0.7 to 1.4% of the pixels of the ident page are next to a
   colour change), then count it on the engine's own scene, hidden items included, before the shader is
   changed.
7a. **How many copies of each shader function does the driver compile?** Drivers inline every function
   (Mali's compiler and Mesa's NIR do): a function called at N sites is compiled N times. The scene
   shader called `samplePixel` at 16 sites, and the moto g06 (Mali-G52) compiled the layer raster
   pipeline for 23.8 s; with one call site in a loop over the offsets, Mesa lavapipe takes 385 to 472 ms
   against 1,546 to 1,680 ms (2026-12-08, issue 1495). Check: `the_fragment_calls_sample_pixel_at_one_site`
   (native-renderer); measure with `VK_ICD_FILENAMES=/usr/share/vulkan/icd.d/lvp_icd.json cargo test
   --features vulkan --lib pipeline_compile -- --ignored --nocapture` (`FOAFNAUT_WGSL_FILES` adds texts).
8. **Is there a count at which behaviour changes?** Name each such limit and test both sides of it. (Above
   65,536 scene rows the samplers take 4 samples at an edge, not 16: a change of scene size changes the
   picture.)
9. **How will the phone report this stage?** Each stage writes its time and sizes to the frame record
   (owner, 2026-11-05: "we must eng for observability, perf, debugging and automatic ai optimization from
   beginning").
10. **Which states does the page have, and what does a frame cost in each?** List them: first play, replay
    by script, a timer that runs, a sound context that runs, a pointer that moves. For each state name
    what asks the host for a script turn and how often, and what a turn costs when it changes nothing
    (target: no layout). A turn that changes nothing must cost less than 1 ms. (2026-12-03, phone: the
    first play had no turns and ran at 36 frames per second; with a running sound context the engine
    asked for a turn each 25 ms and each turn computed a layout of 47 to 72 ms: 3 to 13 frames per
    second. Each touch event cost 8 layouts, 1.6 to 2.0 s, because the page read a box after each
    write of an inline `transform`. Frame path record, section 9.12.)
11. **Where does a kept raster land on the target grid?** A raster that the host samples with a linear
    filter has its origin on a whole target pixel, and scale 1 when its layer is at rest. If not, each
    edge of the layer is soft. The check is the compare of the composed picture with the plain picture
    (`layers_run`, `labs/demos/foafnaut/native-desktop/src/gpu.rs`): the exact rule at a sample at rest;
    the `edges` rule at a sample in motion, with a text that names the animation
    (`tools/ios/layers-gate-pages.json`, checked by `tools/ios/test_gate_pages.py`). (2026-12-03: with
    layers on, the text of two HTML chips was soft: the op of their raster was a translation of
    (131.189, 0.625). Fix: `WebLayers.snapRegion`. Layers record, section 11.8.)

## Checklist 2: before a change lands

Commands run from the repository root on Linux, with the native engine library (`build-web-render.sh
--native`, [`foafnaut`](../foafnaut/SKILL.md) section "Build"). Record once, then measure:

```sh
python3 tools/ios/replay-frame-loop.py --lib LIB --html PAGE --points 402x778 --scale 3 --frames 240 --step 50 --record REC
```

| Check | Command | Catches |
|---|---|---|
| Scene size and the largest primitives | `python3 tools/ios/perf/scene-stats.py LIB REC 150 210` | a primitive that holds most rows; items in a tile; grouped shader in use |
| Time of a render call, packet sizes | `python3 tools/ios/perf/render-loop.py LIB REC 200 230 8` (add `--no-change` for the same request each time) | data that grows with zoom; no reuse between equal frames |
| Instructions of 8 render calls | `tools/ios/perf/callgrind-render.sh LIB REC 205 215 8 OUTDIR`, then `callgrind_annotate --inclusive=yes OUTDIR/callgrind.out.1` | which function holds the cost; read the first 30 lines every time |
| Phases of a render call | `python3 tools/ios/perf/render-phases.py OUTDIR/callgrind.out.1 8` (after the row above) | which phase holds the cost: animation values, values into the display tree, scene from the tree, tile lists, scene write, request and reply. The rows add up to the total; a row of 0 means a function was renamed |
| Runtime functions in the profile | in that output: `lean_cstr_to_nat`, `lean::mpz`, `l_Float_ofScientific`, `lean_byte_array_push`, `lean_dec_ref_cold`, `toTextPrecise` | number conversions through the big-number code, bytes pushed one at a time, text round trips; each above 1% to 2% is a finding |
| Values made shared, and calls in the first turn | `python3 tools/frame-budget.py gate --lib LIB --ir DIR --instructions`: metrics `calls.lean_mark_mt`, `calls.lean_dec_ref_cold` (pages with `layoutRender`), `firstTurnCalls.lean_mark_mt`, `firstTurnCalls.lean_dec_ref_cold`, `firstTurnCalls.lean_int_big_mod`, `firstTurnCalls.…CssValues_expandF` and `instructionsFirstTurn` (pages with `firstTurn`, driver `tools/ios/perf/callgrind-gates.sh`) | a new forced `Thunk.mk`, task result or shared `IO.Ref` value read in a loop (trap 24); big-integer `%` in a script; shorthand expansion again in each cascade; a slower first second of a page |
| Number conversions and literals through Lean core | `python3 tools/lean-literal-parse-audit.py --conversions --count labs/demos/foafnaut/.build/web-render/ir` (also with no mode, and `--float-literals`) | a render module without `import L4Factoidal.Prim.FloatOfNat`; a `Float` literal parsed in a loop. The target for frame-path modules is 0 |
| Same pixels before and after | `replay-frame-loop.py --replay REC --out DIR` with both libraries, then `--compare DIR1 DIR2` | a speed change that changes the picture |
| Tests and pages | `python3 tools/foafnaut-ab.py gate BASE BRANCH` ([`foafnaut`](../foafnaut/SKILL.md), "A/B gate") | lost reftests, changed real pages |
| A composited page still answers as an animated one | `python3 tools/ios/test_delayed_animation_write.py --lib LIB`; `tools/ios/replay-frame-loop.py --host-rule phone` (trap 12) | state that only a measure kept up to date (trap 16); frames the host does not draw |

The gate runs these checks against budgets kept in the repository (`tools/frame-budget/budgets.json`, pages
in `tools/frame-budget/pages.json`):

```sh
python3 tools/frame-budget.py gate --lib LIB --ir labs/demos/foafnaut/.build/web-render/ir                  # counts: about 1 minute
python3 tools/frame-budget.py gate --lib LIB --ir labs/demos/foafnaut/.build/web-render/ir --instructions   # with callgrind: about 4 minutes
python3 tools/frame-budget.py measure --lib LIB --instructions --out A.json    # then: compare A.json B.json
python3 tools/frame-budget.py ratchet --lib LIB --instructions --ir DIR        # after a fix: new budgets (add --write)
python3 tools/test_frame_budget.py                                            # the tool's own tests, no engine
```

Each line is `PASS`, `FAIL`, `XFAIL`, `STALE` or `NOT RUN`. A known shortfall is `XFAIL` with the issue that
tracks it; when the value reaches its target the line is `STALE` and the gate fails until `ratchet --write`
removes the entry and lowers `max` (rule 5). A check that could not run is `NOT RUN`, never a pass;
`--require-all` makes that a failure. Gated: scene bytes and rows at the worst frame, rows of primitives that
paint nothing (opacity 0) or are off the canvas, items in a tile, script turns in a frame, instructions for
each render call, for the same request sent again, and for a script turn, the share of each watched runtime
function in a render call, the count of conversion and literal sites in the generated C, and (page
`ident-sound`, with `quietFrom` and `actions`) the layouts of quiet presentation turns and of each input
(trap 15), and (page `ident-sound-memory`, `"sound": true`: two runs in child processes, with and without
sound, null audio sink) the anonymous resident memory that sound adds (`audioAnonMb`, max 60 MB) and the
buffer sample bytes that the page sends to the sound engine (`audioSampleBytesSent`, max 384,000: the noise
buffer once). The engine before https://github.com/danbri/factoidal-core/issues/1387 (a copy of the buffer for
each `AudioBufferSourceNode`) fails it with 255 MB. Shown, not gated: times.
`python3 tools/foafnaut-ab.py frames BASE BRANCH` compares two commits; `gate` there runs it after `pages`.

A `max` is set outside the spread of its metric. Before you write a new budget for a ratio or a count
that can move between runs, run `python3 tools/frame-budget.py measure --lib LIB --instructions --out N.json`
three times (`compare A.json B.json` shows the difference) and set `max` to the highest value plus 5 percent
(the rule of `ratchet`). A metric that moves more than 5 percent between runs of one library is a defect of
the measure: file it. A value above `max` is `FAIL` whatever `xfail` says, so an expected-failure mark does
not clear such a check. Cost: on 2026-12-04 `status-static layersAskedPercent` had `max` 110% while the
measure gave 107.2% to 112.3% in 8 runs. The gate was red or green by chance for one day, and the freeze of
phone build 14 stopped on it (https://github.com/danbri/factoidal-core/issues/1404, frame budget count not
stable).

State on `main`, 2026-12-03 (ident page, library of `main` d18300106): 23 checks, 6 pass, 17 expected
failures that name https://github.com/danbri/factoidal-core/issues/1381. Add a page to `pages.json` when a
new kind of content matters (text page, canvas page, scroll). Not done: no build of
`danbri/factoidal-builds` runs the gate yet, and the `foafnaut-ab.py gate` path with it has not been run end
to end (issue 1381, item 13).

Profile method that works here: callgrind with `--instr-atstart=no`, warm-up calls, then `callgrind_control
-i on PID`, the measured calls, `callgrind_control -d PID`. `--toggle-collect=FUNCTION` collects nothing when
the function is called through Python `ctypes`. Symbols of the lab modules have no `L4Factoidal_` prefix
(`NativeSVG`, `NativeGraphics`, `WebPaint`, `WebDocument`).

## Checklist 3: on a device

1. **Full optimisation, and the same flags as the reference build, for all C that Lean generates** (Lean
   core, runtime, engine): `-O3` today, `-fwrapv`, `-ffp-contract=off`, `-DNDEBUG`, the heartbeat removal.
   Owner, 2026-12-03: "Slower builds for faster perf are generally worth it, unless we are making a test
   build for some specific quick check that isn't for device/graphics perf." A quick-check build gives no
   speed number. State the flags in the report. On 2026-12-03 the phone
   had Lean core at `-O1` without the two float and overflow flags, the engine at `-O2`, and Linux had both
   at `-O3` (finding 4.5).
2. **The frame record has the split**: engine call, decode and upload, wait for the drawable, submit, GPU
   time. The iPhone host's "render ms" of 57 to 62 ms included the wait for the drawable; it was read as
   engine time for a day.
3. **GPU time is measured, not inferred.** Metal gives it for each command buffer (`GPUStartTime`,
   `GPUEndTime`); the Metal performance HUD (`MetalHudEnabled` in Info.plist) shows frame rate and GPU time
   with no code. The iPhone host's record has `gpuPassMs`: the render pass time from wgpu timestamp queries
   (`Features::TIMESTAMP_QUERY`), at most one frame each 500 ms, read back with no wait; -1 when there is no
   valid sample. A sample stays in the records until a new one comes, so use `gpuPassMs` only from a record
   where `gpuPassSamples` went up; `frame-record.py` does this, and a run with one sample is a data defect
   (exit 1). Cost: on 2026-12-03 the phone gave `gpuPassMs` 107.743 in all 84 records. It was one sample,
   read once and repeated; the host of that run had no count. `gpuPassRejects` counts pairs that are not
   valid (a word 0 or all bits set, which is Metal's `MTLCounterErrorValue`, or end before begin);
   `gpuPassRejectZero`, `gpuPassRejectMax` and `gpuPassRejectOrder` split it by reason (the phone run of
   2026-12-03 had 78 rejects of 91 chosen frames, with no reason recorded). `gpuPassMapFailures` counts
   failed readbacks. To split the GPU time of the pass, the test option `-BubblePopShaderTest NAME` removes
   part of the fragment work (`foafnaut-ios`, Speed work); a number from it is never a frame rate of the
   product. Status: the counts are written on Linux and tested on
   lavapipe (Vulkan), not yet run on the phone (issue 1381, item 6).
4. **Display rate.** A `CADisplayLink` on a ProMotion iPhone calls back at 60 Hz unless the app's Info.plist
   has `CADisableMinimumFrameDurationOnPhone` and the link has a `preferredFrameRateRange`. Low Power Mode
   holds the display at 60 Hz. Record the rate that the link reports. On the iPhone test app the rate is the
   launch argument `-BubblePopDisplayHz 60|80|90|120` (record field `preferredHz`); compare served frames
   with the ticks the display gave (`frame-record.py` line `rate:`, served/tick), never with a fixed 60, and
   report `thermal`, `lowPower` and `cpuMs` beside the frame numbers of each rate.
5. **Draw for the time of display.** The frame's animation time is the display link's `targetTimestamp`, not
   the time at which the callback runs
   ([`docs/designissues/2026-12-02-audio-animation-clock.md`](../../docs/designissues/2026-12-02-audio-animation-clock.md)).
   BubblePopView does this by default (`-BubblePopFrameTime target`; `callback` is the old rule, for
   comparison runs). Check it in the record: `frameTime`, `timeStepMsMin` and `timeStepMsMax` (steps of the
   animation time between made frames), `callbackLateMsMax` and `tickIntervalMs`; `frame-record.py` line
   `steps:` gives the seconds whose max - min step is above 2 ms (frame path record, section 9.24).
6. **The device build is in the repository.** Build the phone engine only with `tools/ios/build-device.sh`:
   one set of flags, `-O3 -DNDEBUG -fwrapv -ffp-contract=off` for all C that Lean generates. A build with
   `BUBBLEPOP_OPT` lower than `-O3` is a quick-check build; no speed number comes from it. The full flags are a
   condition for a speed number, not a repair: on 2026-12-03 the same engine source at `-O3` in place of `-O2` and `-O1`
   gave 8.0 against 7.7 frames per second on the phone (record section 9.4), because the cost was work done in each
   frame, most of it in runtime functions that were already at `-O2`. Do not expect a frame rate gain from flags; measure the work. Status on 2026-12-03: the steps `runtime`, `libuv`,
   `core-c`, `core` and `engine` ran on a Mac (runtime 35, core 907 and engine 706 files at `-O3`); the steps `fetch`, `inputs`, `app`, `install` and `console` are not
   yet run on a Mac (item 6 of https://github.com/danbri/factoidal-core/issues/1381, frame path). Check: `python3 tools/ios/test_build_device.py`.
7. **Heat and energy are part of the result.** Owner, 2026-12-03: "jank is never great but it really kills
   the mobile experience. Nobody will sit through animations if they seem to be slowing down the phone,
   making it run hot, use up their batteries". A frame that meets 16.7 ms and uses a full core still makes
   the phone hot. The frame record has, for each second: CPU time of the process (`getrusage`), the thermal
   state (`ProcessInfo.thermalState`: nominal, fair, serious, critical) and Low Power Mode
   (`isLowPowerModeEnabled`). Report CPU time for each second of wall time and the thermal state at the end
   of a run of 5 minutes. Proposed budget (a session's, not the owner's): the state stays `nominal` or
   `fair`. Fields of the iPhone host's `bubblepopFrames` record: `cpuMs`, `cpuShare`, `thermal`, `lowPower`;
   the time split of item 2 is `engineMsMean` to `presentMsMean`. Reader:
   `python3 tools/ios/frame-record.py FILE [--compare OTHER]`. Status: The host compiled on a Mac against the iPhoneOS 27.3 SDK with no warning and ran on the phone on 2026-12-03 (commit d5747adae, 84 records) (issue 1381,
   item 6).
7a. **Find the limit before a fix.** `frame-record.py` prints one line from the medians of the records
   after the first 3 seconds. If `acquireMsMean` > 2 ms: "limit: GPU or display". Else if `cpuShare` >= 0.9:
   "limit: CPU (main thread)". Else "limit: not clear". Reason: the surface has 2 drawables (wgpu
   `desired_maximum_frame_latency` 1). The CPU waits in `get_current_texture` when both are in use, and a
   drawable is free again only when the picture before it is on the display. A long wait shows that the GPU
   or the display sets the frame rate. Cost: on 2026-12-03 the phone run (drawable 1206 x 2334, about 8 frames
   per second) had `acquireMsMean` 20 to 37 ms when the CPU work was short and a GPU pass of about 108 ms. In
   that state, the flags-only build and any CPU fix give no gain in frame rate. For an A/B test of the GPU
   limit, start the app with the test option `-BubblePopRenderScale 2` (or 1): the page keeps its CSS size and
   the GPU draws fewer pixels. The record has `scale`, and `--compare` warns when two runs differ in scale. A
   speed number from a scaled run is not a number of the release build unless the report says so.
   When the frame is CPU-limited, the GPU pass time is hidden; the test option `-BubblePopGpuLoop SECONDS`
   draws one kept scene again on every tick with no turn and no engine call, so the redraw rate shows the
   larger of the GPU pass and the display interval (`gpuLoop` true; the reader gives a loop verdict, never
   "CPU"; `skills/foafnaut-ios`, Speed work).
8. **No work when nothing changes.** With a page that does not animate, the host makes no engine call and
   no GPU submit: count both for 10 s. The iPhone host skips the render call when nothing changed (field
   `skipped`, against `ticks` and `renders`), and writes `bubblepopIdle` when the display link stops and
   `bubblepopIdleEnded` with the CPU time of the idle period (`cpuMs` near 0) when it starts again. Status:
   compiled on a Mac and run on the phone on 2026-12-03 with an animated page; the idle lines are not yet
   checked with a page that stops (issue 1381, item 6).
8a. **One summary for each phone run.** `python3 tools/ios/perf/phone-records.py CONSOLE_FILE [...]` reads the
   one-second records of a run and prints, by part of the ident page (0 to 5 s, 5 to 20 s, 20 to 25 s, 25 s
   on): frame rate, largest frame time, engine call, wait for the drawable, GPU pass, CPU time for each second;
   the sound output counts and the quantum time of chosen seconds (`sinkRun.window`); and, for a run with
   `-BubblePopLayers 1`, frames in composite mode against fallback frames with the fallback reasons, rasters
   made, raster pixels, texture bytes, composite ops, GPU raster and composite time. A report of a layers run
   gives the fallback share of each part: a run where most frames fell back measures the plain path.
   `fps` counts new pictures only. With layers, a tick that the engine answers with `compositeSame` is not a
   frame: compare `served/s` (frames plus those ticks) of a layers run with `fps` of a plain run. The tool
   warns when a console file has touch records or a record of more than 3 s: a touch can start the page
   again, and the parts after it are not the parts of a run with no touch (2026-12-03: a touch was in three
   of five runs; ask for the phone to lie on a table during a run).
8b. **A touch cost comes from a scripted tap, and a new path gets a picture from the device.** The launch
   option `-BubblePopTaps "X,Y@MS"` (grammar: `tools/ios/touch_script.py`, on `main` with phone build 9) sends a tap at a fixed time; its
   touch records have `scripted:true`, and `phone-records.py` prints one row for each touch with `scripted`
   or `finger`. After a run, `tools/ios/perf/pull-window.sh NAME` copies the picture that the app wrote of
   its window 3 s after start. Look at that picture before you report a frame rate of a new path: a path
   that draws a wrong picture fast is not a result. The picture is at 3 s of wall time, not at an equal
   animation time (2026-12-03, section 9.18 of the frame path record: the first scripted tap gave touch down
   1.7 s with 9 layouts on the two paths, and the first layers run with no finger touch).
8b. **Sound at rest: no kernel runs when no node is actively processing.** Each Web Audio node kind states
   in `Render.idleOut` when it is not actively processing (Web Audio API 1.1, section 1.5.3 and the
   tail-time table of each interface), with a theorem or `#guard`s that the idle output equals the
   computed output (or, for a cut tail, differs by less than a stated level), and an on/off comparison of
   a real page (`lake exe webaudio-replay compare DUMP 40`: `skipIdle` on and off). A kind with no rule is
   computed in every quantum. When no node is actively processing, a quantum is one block of silence with
   no walk of the plan (`Render.quietUntil`, `RenderSide.quantum`). Counters: `Render.Counts` for the last
   quantum and by second of context time (op `audioRuns`, field `counts`); counts by context time do not
   depend on the load. Gate: page `ident-sound-rest` of `tools/frame-budget.py` (`audioKernelsQuantumAtRest`
   max 1, `audioKernelsSecondMax` max 33,000; fitted on the app page). Cost of not having this (issue
   1384, https://github.com/danbri/factoidal-core/issues/1384): on the app page every
   `AudioBufferSourceNode` that had started stayed "active" for ever, and the 76 biquads after them kept
   tails that never reached exact zero, so 322 kernels ran in each quantum after the score had ended
   (1.1 ms of each 2.67 ms quantum on the iPhone, build 7). With the rules: 0 kernels at rest, 1.7 to 1.8 us
   per quantum on Linux. To find the kernels of a page: run it with `FOAFNAUT_AUDIO_DUMP=PATH`, then
   `lake exe webaudio-replay counts PATH 60` (audio plan, section 16).
9. Traps of the phone itself (trust, lock, stack size, audio session, safe area):
   [`foafnaut-ios`](../foafnaut-ios/SKILL.md).

## How to report a frame-rate result

Page, viewport and scale, commit, machine, load, number of frames. Then p50, p95, max of the frame time and
the share of frames over 16.7 ms and over 8.3 ms ([`perceived-performance`](../perceived-performance/SKILL.md)
rules 1 to 4), with the counts beside them: data bytes at the worst frame, rows, script turns in a frame,
instructions for each render call. Say which numbers are from Linux and which from the device.

Name the state of the page for each number (first play, replay, sound on or off, touch or no touch), and
give `turns` for each second beside the frame rate. A frame rate with no state named is for the state the
run happened to be in. The page file is an input: give its SHA-256 (2026-12-03: two phone builds ran an
older page file with no sound at load, and their frame rates were read as "with sound").

## Traps, each with its cost (2026-12-03)

1. A shape that paints nothing was compiled, sent and listed in every frame: 2.16 MB of scene data for a
   frame whose visible content needs 62 KB; the render call 29 ms where 14 ms was enough.
2. `Float.ofNat`, `Nat.toFloat` and `Float.ofInt` of Lean 4.33.1 read a 16-digit literal from text in each
   call: 18,074 calls and 25% of a render call, from one loop in `SVGCurves.lean`. Known since 2026-11-09
   ([`lean4-performance`](../lean4-performance/SKILL.md), "Integers through GMP"); the module lacked one
   import.
3. The script ran a turn for every frame of a CSS animation: 89 ms for each frame, of which 39% matched
   keyframe text against the CSS grammar again.
4. The phone host did not ask for the kept compile, so each frame compiled the whole scene.
5. A claim from the read of one function was wrong: "`Primitive.tileListing` clamps tile indices, so the
   shader tests an off-canvas primitive in the edge tiles". Measured: 0 of the 53, 31 and 40 off-canvas
   primitives of three frames were in any tile; a clip had cut their box to nothing. The clamp exists; the
   case did not occur. A count from the decoded packet settled it in a minute.
6. The phone's "render ms" was the engine call plus the wait for the drawable.
7. The phone build used lower optimisation levels than the build that was profiled. Measured cost on the
   phone: none on the frame rate of the ident page (8.0 against 7.7 frames per second with the same source at
   `-O3`; record section 9.4). The session expected a gain from the flags before it measured one.
8. A profile with `--toggle-collect` through `ctypes` reported 0 instructions; a count from a small debugger
   sample was wrong. Use the method above.
9. Wrong before measurement: "the head JSON is a large cost" (24 KB); "the data upload is small" (2.16 MB);
   "`Float.ofNat` is a machine conversion"; "the conversion cost is a new finding".
10. Audio in the same page: the audio render plan was made again for each graph operation (cost about
    N^3.6 in the number of nodes), and the script got 500 instructions for each millisecond, so the score
    started 10 s late or not at all. A frame-path review covers the audio thread too. Memory of the audio
    thread counts in the footprint: each `start()` of a buffer source sent its buffer again and the engine
    kept a copy for each node (271 MB on the ident page, issue 1387). Gate: page `ident-sound-memory`.
11. A fixed-size local array in a fragment shader, sized for the worst case and indexed inside a loop, cost
    the GPU limit on the phone. The grouped shader kept three arrays of 64 (65) entries for each sample and
    indexed them in the item loop: 7.3 frames per second on the ident page, 48.7 ms of each 126.5 ms frame
    waiting for the drawable. With 8 entries: 12.3 frames per second, no wait. Size such an array to the
    scene (`gpuDepthSteps` in `SVG.lean`; record finding 4.4). The cause inside the GPU compiler is not known.
12. The CSS compositor first gave no `nativeAnimation` in the render reply of a composited frame. The frame
    replay made a render call for every tick, so its frames moved; the iPhone host keeps its display link
    only while `nativeAnimation` is true or a `nextWake` is set, and would have drawn 3 frames of 60 (found by
    reading the code). `tools/ios/replay-frame-loop.py --host-rule phone` draws by the host's rule and exits
    1 when a tick it did not draw would show other values. Run it for any change to what stops or starts a
    host's frame loop ([`docs/designissues/2026-12-03-css-compositor.md`](../../docs/designissues/2026-12-03-css-compositor.md),
    "Host contract").
13. A cache that a later call reuses must not cost more to make than the work it saves on the first call.
    The compositor snapshot first read the keyframes of every animation; on the ident page at 10 s it cost
    425M instructions against 344M for one `overridesWhere`, and a presentation turn went from 714M to 769M
    instructions (`instructionsPerPresentationTurn` above its budget). The keyframes are now read per
    animation when a time first needs them.
14. A frame loop makes the engine call and then waits for the drawable. With two drawables (wgpu
    `desired_maximum_frame_latency` 1), the two waits are in sequence on the main thread. When their sum is
    more than one display interval, each frame takes two display intervals, at any resolution. iPhone, ident
    page, 2026-12-03: at scale 3 and at scale 2 the frame rate was 25.8 frames per second (`frameMsMedian`
    33.2 ms). At scale 3 the engine call was 17.8 ms and the wait (`acquireMsMean`) 16.6 ms. At scale 2 the
    engine call was 16.6 ms and the wait 18.4 ms. Fewer pixels gave no gain. With `frameLatency` 2 (three
    drawables): 35.8 frames per second at scale 3 and 49.8 at scale 2. Read `frameMsMedian`,
    `acquireMsMean` and `frameLatency` together. When `frameMsMedian` is near two display intervals and the
    engine call and `acquireMsMean` are each near one, the number of drawables sets the frame rate. Cost of
    one more drawable: the picture is up to one display interval later after an input.
15. A turn that changes nothing must cost no layout. On the iPhone the sound page has a turn every 25 ms
    (its `AudioContext`), and each presentation turn made a layout with nothing written: 33 to 72 ms for
    each turn (frame path record section 9.12). Two causes: the presentation measured whenever the
    timeline time had moved, and animation events that no script hears stopped the compositor. Gate:
    `quietPresentationLayouts` of page `ident-sound` in `tools/frame-budget.py` (budget 0; 344 layouts
    in 559 quiet turns before A3, 161 after;
    [`docs/designissues/2026-12-03-css-compositor.md`](../../docs/designissues/2026-12-03-css-compositor.md),
    "A turn that changes nothing"). Each task in the 2 to 20 s story writes nothing to the document; the
    remaining layouts come at the ends of CSS animations. Check a turn's writes before you
    blame its task: a copy of the page with a `MutationObserver` that logs each write shows them.
16. A state that a measure notes goes old when measures stop. The style change reads the animated
    properties that the last measure noted (CSS Transitions 1 §3), and on a composited page no frame
    measures, so a delayed animation was not on the list and a script write started a wrong transition
    (`tools/ios/test_delayed_animation_write.py`; fixed by `Host.noteNow`). When you remove a measure
    from a path, list what the measure also noted, and who reads it later.
16b. Before you remove a frame, list who waits for it. The end of each CSS animation queued the finish
    steps for its `Animation` object, and no script held one: the page asked two frames and made a layout
    for each end. The first fix dropped those acts for every animation; then an animation that a script
    held from `getAnimations()` resolved its `finished` promise at the next task, 714 ms, not in the
    frame of its end, 340 ms. Now the acts are dropped only where no script holds the animation, and a
    held animation that waits keeps the frames (`tools/ios/test_held_animation.py`; record
    [`docs/designissues/2026-12-03-css-compositor.md`](../../docs/designissues/2026-12-03-css-compositor.md),
    "Animations that a script holds (A4)").
17. Count layouts by reason before you name a cause. `tools/frame-budget.py measure` prints the reason
    of each turn layout and each layout-class render call in the windows of `layoutWindows`
    (`layoutReasons`; reasons from a closed list, record section "The reason of each layout"). On page
    `ident-sound`, A4 removed 91 of 161 quiet turn layouts, and the layout render calls of the first 5 s
    stayed at 62: the 15 frames that an act made not composited are composited now, but an opacity
    animation runs in them, so their reason went from `actWaiting` to `nonSlotValue:opacity` (60 of 62).
    A fix is judged on the count of its own reason, and the gate is the count of the window.
18. A value that can no longer change must cost nothing in a frame. At 25 s of the ident page, about 124
    of 144 CSS animations had ended, and each frame still computed the progress of each one
    (`Timing.progress`, `Timing.phase`, `Fix.mul` on big integers: 12.0 M of 72.7 M instructions of a
    render call). And the hold time that an end sets was in the compositor key, so each end made a turn
    layout. Now each part carries its settled progress (`Compositor.Settle`, made once with the
    snapshot), and the end hold is not in the key (`Compositor.keyPlayer`): 2.65 M, and 0 quiet turn
    layouts (record, "Ended animations as segments (A5)"). Measure a page late in its run, when most of
    its animations have ended, as well as at its start.
19. A limit that two sides of a contract check has one source, or a test that reads both. The engine
    admitted a frame of layer textures up to 256 MiB (`WebLayers.pageCap`); the host refused above 64 MiB
    (`PAGE_BUDGET_BYTES`), and after one refusal it turned layers off for the session with one console
    line. Three phone runs with `-BubblePopLayers 1` measured the plain path, and one build and run cycle
    (about 15 minutes) went to the constant. An earlier defect hid it on Linux: the engine fell back on
    each frame, so the host cache was never asked. Now a unit test of the host reads both caps from
    `WebLayers.lean` (`caps_are_equal_to_the_engine_caps`). After a run with a new path, read the count of
    frames that took the path before any other number (item 8a), and search the console for `refused`.
20. A gate that decides a default runs on the page that the app shows, and on a set of pages of other
    kinds. The picture compare that made layers the default of phone build 9 ran on
    `foafnaut-ident-cut-paper.html` (the default page of `layers_run`, `gpu.rs`) and passed 6 of 6 at scale
    2 and at scale 3. The app bundles `foafnaut-ident-sound-noconv.html` (`DEFAULT_PAGE` in
    `tools/ios/build_device_lib.py`). The first run of the compare on that page, on the same library, failed
    3 of 3 samples at scale 2: share 0.42% to 0.49%, longest row 359 to 441 px, largest difference 91
    levels. `css-finite-animation.html` failed 2 of 3 samples on the row rule (180 px). Cause on the app's
    page: the composite op of the raster with the two HTML chips was a translation with a fraction
    (131.189, 0.625), and a linear filter then moves 0.12 to 0.24 of the coverage of each edge pixel to the
    adjacent pixel; the cut-paper page has no such slice (record:
    `docs/designissues/2026-12-03-foafnaut-ios-browser-foundation.md`, section 3). Cost: the default of
    build 9 was recorded in CLAUDE.md as checked when it was not checked on the page of the app. Before a
    gate result decides a default, read the page name of the gate and the page name of the app from their
    files and compare them. A rule with numbers fitted on one page (the 32 px row) says so, and is run on
    pages with other shapes (long straight edges, text, boxes) before it is called a pass.
    Second case, 2026-12-04: the opacity-slot branch (os3 to os9) was accepted for phone build 14 with
    the picture gate on the page of the app only, and with the frame budget of its own branch. On the
    merged library, the page set failed on `many-svg` at scale 2 and 3 (a sample in motion that had the
    exact rule). Three watched-call budgets of `lean_mark_mt` also failed
    (https://github.com/danbri/factoidal-core/issues/1414, compositor snapshot: a Thunk in a value shared
    with tasks). Rule: accept a branch that changes the frame path only after these gates pass on its
    library merged with the current integration branch: the page-set picture gate at scale 2 and at
    scale 3, and the whole frame budget gate. Cost: the freeze of build 14 came about 4 hours late (a
    container restart was part of that time).
21. Before a picture difference is called a defect, find out if the layer moves at that sample time. On
    2026-12-04 the compare at scale 3 failed at 1.5 s on the page of the app with one row of 40 px (limit
    32) at the edge of a dark bar. The page source gave the answer in a few minutes: the bar is a drop
    that falls at about 54 px for each frame (animation `fall`, delay 1.15 s, duration 1.03 s). A raster
    that is held while its layer moves is sampled between pixels, which is expected; a fix for a layer at
    rest could not change it. The sample now has the `edges` rule with that reason, and the page has one
    more sample at rest (4.5 s, exact rule).
22. Count the calls of a function before you say it runs once. On 2026-12-04 a render call with a new
    layout on the page of the app was 2,678 M instructions, of which 2,438 M were `ElemKeys.of` (the
    keys of every element of the document), called 120 times for one document: once for each candidate
    element of `importantOverAnimation`. The source bound it with `let` before `fun id =>`; the compiler
    put it inside the specialised `List.filter` loop. A `Nat` made from a 64-bit hash (`ancBit`) was a
    big number, and each `%` on it a library call: 908,710 calls of `lean_nat_big_mod`, 822 M instructions,
    in the same call. Found by callgrind call counts (`calls=` lines), not by reading the source
    (section 9.21 of `docs/designissues/2026-12-03-bubblepopview-frame-path.md`; issue
    https://github.com/danbri/factoidal-core/issues/1395). After the two repairs the same call was 185 M.
    Check: `tools/frame-budget.py measure --instructions` gives `instructionsLayoutRender` and
    `calls.lean_nat_big_mod` and `calls.lean_float_to_string` of one render call with a new layout on the
    page of the app, on status.html and on long-text.html with one class change (pages with
    `layoutRender`); their budgets are in `tools/frame-budget/budgets.json`. Lean side of both traps:
    `skills/lean4-performance/SKILL.md`, the fifth cost of "A function that returns a function" and "A
    `Nat` made from a 64-bit hash".
23. A host asks for the layout as sections (`layoutSections: true` in each render request). Without it
    a render call with a new layout writes every box, glyph run and link as JSON text: on long-text.html
    360,545 calls of `lean_float_to_string`, about 1,270 M instructions of one call (2,796 M with JSON,
    1,525 M with sections, 2026-12-04, section 9.23 of the frame path record). From commit 617c5ac97 the
    plain path (no `shell`) also gives sections, kept with the layout (`layoutKept`), so a frame with the
    same layout does not make them again. The iOS host, `replay-frame-loop.py` and
    `tools/frame_budget_lib.py` send the field; `tools/ios/test_render_request.py` fails when one of them
    stops. A request without the field gets the same bytes as before (`tools/ios/test_answer_bytes.py
    OLD_LIB NEW_LIB`). The Rust desktop host sends a `shell` and does not ask for sections; it reads boxes
    and links only in its self-checks.
24. An instruction count does not show locked reference counts. The Lean runtime marks a value as
    shared between threads when it comes out of a forced `Thunk.mk`, when it goes into a task closure
    (`BaseIO.asTask`), and when it goes into an `IO.Ref` that is itself shared. Each later read that takes
    a reference to it, or to an object that can be reached from it, uses locked (atomic) increments and
    decrements, and callgrind counts each as one instruction. From 2026-11-27 (`a834b9d38`) the code of
    every compiled JavaScript function came from a forced `Thunk.mk`: one register-machine step took
    about 1.9 times the user CPU time, and the instruction count rose 8% (1,299 to 1,402 for each
    iteration of a numeric loop). Record: `docs/designissues/2026-11-30-register-machine-step-cost.md` on
    branch `wip/471-jit-next`, https://github.com/danbri/factoidal-core/issues/471 (JIT tracking). The
    repair was measured on 2026-11-30 and stayed on that branch; it is not on `main` on 2026-12-04. On
    2026-12-04 the brief for the loop work of https://github.com/danbri/factoidal-core/issues/1398 (start
    of a page) was written from instruction counts and without a read of issue 471. Cost: one agent step
    that compared the evaluator with the slowed machine, and four days in which every page ran compiled
    code at about half speed. Rules:
    - A speed number for engine code is user CPU time and instructions together (runs interleaved, at
      least 5, least and median, load average beside them).
    - Check, from a callgrind profile (`callgrind_annotate FILE | grep -E "lean_mark_mt|lean_dec_ref_cold"`):
      the count of calls of `lean_mark_mt` (each call marks one value and all that it reaches) with
      its inclusive instructions, and the count of calls of `lean_dec_ref_cold` for one step of a
      loop that frees nothing (a decrement of a shared object goes there; so does the free of an
      object that is not shared, and the profile cannot tell the two apart). In Lean 4.33.1 the
      increment of a shared object is an inline atomic instruction with no call
      (`lean_inc_ref_n` in `lean.h`): no profile count shows it, only CPU time.
      The first text of this rule (commit 114b5e7b3, 2026-12-04) named `lean_inc_ref_cold`, written
      from memory with no check. The symbol does not exist in our toolchain, so the check would
      have read 0 on every page. Three agent briefs carried it for about 20 minutes; one agent
      found it with `nm` on the library. Rule: before a check names a runtime function, find the
      function in the header and in the built library (`nm LIB | grep NAME`).
    - Gate: `python3 tools/frame-budget.py gate --lib LIB --ir DIR --instructions` checks
      `calls.lean_mark_mt` (one render call with a new layout, pages with `layoutRender`) and
      `firstTurnCalls.lean_mark_mt` (the first presentation turn, pages with `firstTurn`) against
      `tools/frame-budget/budgets.json` (measured + 2%); `calls.lean_dec_ref_cold` and
      `firstTurnCalls.lean_dec_ref_cold` have a wide margin, because a free of an unshared object
      counts too. CPU time is still the only measure of the locked increments.
    - A value that a loop reads at each step does not come from a forced `Thunk.mk`. Use `Thunk.pure`,
      or compute the value when its owner is built. Measured case (issue 1398, ExpandMemo, commit
      3f8148857): a `Thunk.mk` for each declaration of a kept rule, forced at the first cascade,
      marked 59 more values in turn 2 of the app page (`lean_mark_mt` 2,317 to 2,376 calls); the turn
      still went from 259 to 189 ms CPU (median of 7) because each value is read a few times only.
    - Before a brief for speed work on a part of the engine, read the tracking issue of that part for
      repairs that are measured and not on `main`. Land those first (rule 6).
25. A reason that a frame record gives after a presentation turn names the state after that turn's own
    style measure. On 2026-12-04 the frames after a turn that started CSS animations gave `actWaiting` and
    `pending`. The fix os3 removed the acts of the animations that no script holds before the turn
    (`WebScripts`, `dropUnheld`). The measure inside the same turn then made the animations, with new acts
    and a pending play task, so both layouts stayed. Cost: one lab build (499 s) and its check runs, and a
    wrong cause reported to the coordinator. Before a fix acts on a state, print that state where the fix
    runs and after each step of the turn: op `compositorValues` with `anims: true` gives each animation's
    origin, pending task, acts, start time and hold time (record
    `docs/designissues/2026-12-03-css-compositor.md`, "os2 to os5").
26. A picture compare between two paths is valid only where both paths show the same time of the timing
    model. The start-time picture check of 2026-12-04 compared the compositor path (values at
    `timelineMs`) with the path with no compositor, whose turn values are those of the last animation
    frame time (the clock rounded down to a multiple of 16 ms, `EventLoop.frameSlot`): 9 ms late in that
    run. 15 of its 28 pictures failed, all in motion, and build 11 gave the same values. Cost: about one
    hour of runs (run A 02:47 to 03:14, run C to 03:30, run C again with another `animationTime` 03:33 to
    03:50, which changed no pixel). Before a compare of two paths, compare their animated values at the
    same tick (`compositorValues` against the turn's `animated`); compare pictures only at frames where
    the values are equal, or where nothing moves.

27. A scroll of a page with no animation was a plain frame: the layout was kept, but the scene of the
    view was made, culled, tiled and sent again for each step of a pan or fling (long text, scale 3:
    render median 104.9 ms on an idle Linux machine, 175.7 ms under load). Since 2026-12-07 such a page
    with `compositeLayers: 1` and `nativeScroll` is a composite of fixed rasters (page tiles, the thumb,
    the chrome) and a scroll step only moves ops: render median 1.5 ms under the same load, one frame
    of about 60 ms when a new tile is made (section 14 of
    `docs/designissues/2026-12-03-gpu-compositor-layers.md`). Measure a scroll as the phone sends it:
    `tools/ios/replay-frame-loop.py --scroll-step 8 --wheel --native-links --composite`. A page with a
    paint target still scrolls with plain frames (open, same record). A sentinel `Nat` of 2^32 or more
    (first `fixedView` was 2^62) is parsed from decimal text at each use: the literal gate found it.

28. A tile ahead made in a frame of its own was still a slow frame. Scroll tiles cost 40 to 90 ms each
   on the Linux VM, and the cost follows the rows the tile scene keeps (the tile and 512 rows of
   `bandMargin` on each side), so smaller tiles do not fit one frame either. Fix (2026-12-07): the
   sections of a tile ahead are made by a Lean worker task (`Task.spawn` in `WebLayers.fixedFrameOf`);
   the frame that draws the tile takes the result. The runtime marks all that a task can reach as shared
   between threads: the first task over the page scene cost 61 to 66 ms in its frame, once per page; giving
   each task a new tile scene made on the main thread cost 36 to 83 ms in every frame that started one.
   Measure task work with `replay-frame-loop.py --pace`:
   without it the frames run back to back and a task has no time to end. Record section 14.1 of
   `docs/designissues/2026-12-03-gpu-compositor-layers.md`.

29. A shader that compiles in 40 ms on a desktop GPU compiled for 23.8 s on a phone (moto g06, Mali-G52,
    first start after install, 2026-12-08): the fragment called the large `samplePixel` at 16 sites and the
    driver inlined each one. Desktop timings and naga's SPIR-V size do not show it (naga keeps functions);
    Mesa lavapipe inlines as phone drivers do, so measure there (checklist 1, item 7a). The pipeline was also
    compiled after the document start, in series; now the host asks the engine for the shader texts
    (`gpuShaders`) at the first tick and compiles on a thread into the Vulkan pipeline cache while the
    document starts (`bpk_view_prepare_gpu`, `gpuWarm` line). Record: section 14 of
    `docs/designissues/2026-12-07-foafnaut-android.md`.
30. A page canvas drawn by the Lean Canvas 2D raster costs its pixels in each script turn: Particle Rex
   (804x1748 canvas) fills the whole canvas two times, sets a clip of most of it and draws several large
   translucent polygons in each frame. The turn was 70 to 80 ms with a render of 3.8 ms (issue
   https://github.com/danbri/factoidal-core/issues/1502). Coverage arrays made for each draw were about
   25% of that; with them removed (2026-12-08) the turn is about 51 ms, and the rest is per-pixel
   compositing in Lean. Check: `python3 tools/ios/bench-canvas-turn.py --lib LIB` (turn median and p95;
   `--page` for a copy of the page with a draw group cut out). The CPU work removed on 2026-12-08 gave
   about 30%; a 60 Hz turn for such a game needs the canvas commands drawn by the GPU (the `gpu` command
   replay of the Deno host). See [`lean4-performance`](../lean4-performance/SKILL.md), "A per-pixel array for each draw".


29. A count of new pictures from a replay on the wall clock with no pace measured the replay. On
    2026-12-08 `tools/ios/test_ident_frame_rate.py` ran `replay-frame-loop.py --host-rule phone` with no
    `--step`: a skipped tick took about 1 ms, the next tick asked for a picture 1 ms later, and the engine
    answered `compositeSame` (the composed picture is the one on screen), which was right. The sound case
    gave 143 of 177 on one run and passed on another, with the load of the machine. Rule: a frame-rate
    count from a replay uses display ticks (`--step 16`, or `--pace --step 16`); a count of new pictures
    is judged with what moves on the page: a `compositeSame` answer is a defect only when the CPU
    picture of that tick differs from the last drawn one (`--pixels DIR --pixels-at I J`; check 2 of the
    test). Finding of the same day, issue https://github.com/danbri/factoidal-core/issues/1511 (ident page
    frame rate on the phone): with 16 ms ticks the ident page gives a new picture at every tick of the
    intro (180 of 180 in seconds 1 to 4, with and without sound) and about 17 for each 60 ticks after
    about 20 s, when only `step-end` animations (steps 240 ms apart) and figures off screen move; two
    `compositeSame` ticks whose compositor values changed gave 0 pixels and 1 pixel (12 levels) of
    difference. Read the phone's `compositeSame` of each second before you call 17 a regression.
31. With the GPU canvas path (contract 9.12, 2026-12-08) the Particle Rex turn is 5.6 ms median
   (p95 8.2 ms) against 53 ms with the Lean CPU raster, at the same load (4.1 to 4.4) on Linux:
   `python3 tools/ios/bench-canvas-turn.py --lib LIB --turns 60 [--gpu-canvas]`. The turn keeps
   each draw as an op and the host's GPU draws it. A draw that the GPU path does not take (a shadow,
   a clip that is not an axis-aligned rectangle, an operator other than the six of `Op.gpuBlend?`, a
   conic gradient, `putImageData`) draws the kept ops on the CPU and sends the whole bitmap again:
   for a page that does such a draw in each frame the turn is the CPU raster again plus a texture
   upload. Before a speed claim for a canvas page, check that its frames carry `canvasDraws` and no
   `pixelUpdates` of the whole canvas (`canvasOps` and `pixelBytes` of the `layers_run` summary
   with `FOAFNAUT_LAYERS_GPU_CANVAS=1`). Particle Rex uses `Math.random`, so two sessions differ
   (its ground specks); the picture check of the GPU path uses the deterministic fixture
   `tools/ios/fixtures/canvas-gpu-ops.html` (4 pixels over 16 levels, longest row 1 px, at 1.5 s
   and 3 s on lavapipe).

32. The thread that does the work needs the priority, not the thread that waits for it (moto g06,
    2026-12-08): the frame loop's render thread had display priority and a hint session, but the
    engine ran on the view host's engine thread at normal priority. One presentation turn took 4.4 s
    on a second start against 0.5 s on a first start, where a compile on another thread kept the
    clocks up. Check: `bubblepopEngineThread.set` true and `bubblepopHint.engineTid` not 0. A shader
    also holds only the draw kinds of its scene (`shaderKinds`); a host draws with any held pipeline
    whose kinds hold the scene's. Record: section 15 of `docs/designissues/2026-12-07-foafnaut-android.md`.
33. A write that the styles do not read must not forget the kept styles (Settings, moto g06, 2026-12-08):
    each typed character in a page text field wrote the control's value (node query op 169), which made the
    next read style the whole document; the key's check that the control is rendered
    (`PageEvents.rendered`) then made that cascade and a layout. 32 whole cascades for 33 keys, 97.0 M
    instructions a key on Linux, about 70 ms of engine time a key on the phone, 1.9 s for 33 characters to
    show. Fix: a value write is neutral for the styles when no rule reads a state that the value decides
    (`CSS.readsValueState`, `Carry.readsValue`): 11.2 M instructions a key, median 2.8 against 17.3 ms on
    the same load. Check: page `settings-typing` of `tools/frame-budget.py` (`keyWholeStyles` 0,
    `keyLayoutsMax` 1, `instructionsPerKeyTurn`). The `wholeWhy` field of a turn answer names the write
    that forgot the styles: read it before you name a cause.
34. The script command list is the document state of every frame: a frame replays all of it on the source
    document (`WebDocument.prepareDOMIn`), so a list that grows with input makes each frame cost more
    (Settings, 2026-12-08). Each typed key added one `setValue`, because `setValue` was a reading command
    (`Command.reads`) and no later write could take its place: the list had 4 commands after key 3 and 34 after key 33. A command
    that reads only immutable facts of its node and writes one value is a write with a key
    (`Command.writeKey`, `valueWriteKey`), so the last write takes the place of the earlier one. Check:
    `keyCommandsGrowth` 0 on page `settings-typing` of `tools/frame-budget.py`. Before you mark a new
    command kind as reading, name the command kinds that read what it writes.
35. Measure the request contract that the phone sends, not the one a tool sends by default (Particle
    Rex, 2026-12-09, issue https://github.com/danbri/factoidal-core/issues/1561). Both phone apps have
    layers on by default, and native-core `LayerRequest::augment` adds `compositeLayers` 1,
    `compositeCanvas` and `gpuCanvas`: then canvas draws go to the phone's GPU as ops and the CPU raster
    does not run. `replay-frame-loop.py` without `--composite` sends none of these, so it measures the
    plain path (the fallback). The first hours of that session profiled the plain path (2,632 M
    instructions a frame) when the phones' path was 59.6 M. Check: pages with `compositeHost` in
    `tools/frame-budget/pages.json` (driver `tools/frame-budget/callgrind-canvas-frames.py`; "layers" is
    the phone default, "plain" the fallback). A whole frame on the engine thread only: valgrind
    `--separate-threads=yes`, or the sound render thread is in the count (12 M a frame for Rex).
    Record: `docs/designissues/2026-12-09-particle-rex-speed.md`.
36. A host sends the same document text with each render call; the C entry made a new Lean string of
    it each time (`lean_mk_string` checks UTF-8: 3 M instructions a frame for a 169 KB page, 5.6% of a
    Rex frame). `web_render_shim.c` `session_text` keeps the last one per plain session. Check:
    `lean::validate_utf8` in the profile of a frame is below 0.5%.
37. A frame cost can grow with play time (Particle Rex, 2026-12-09, issue
    https://github.com/danbri/factoidal-core/issues/1599). A window of 16 frames after 1 s showed 52.8 M
    instructions a frame; at 43 s of play the turn was 10 times longer and the process held 1.9 GB,
    because BubblePopJS has no collector and each frame callback copied two heap-sized arrays. The
    phone stopped responding after about 70 s. Before a speed result for a page with scripts, run it for
    90 s or more and report the turn, the render and the process memory against game time (record
    section 7 of `docs/designissues/2026-12-09-particle-rex-speed.md` has the harness).
38. A frame must not wait for a worker task (issue https://github.com/danbri/factoidal-core/issues/1495,
    2026-12-09): a scroll frame that drew a tile took the tile's sections with `Task.get`, and a frame
    that reached a tile with no task made it in the frame (66 to 71 ms on the Linux VM; about 6 times
    that on a moto g06). Now the engine reads which tasks have ended before each request
    (`WebLayers.markReady`, `IO.hasFinished`) and a tile that is not ready is drawn in a later frame
    (`compositeDeferred`). Check: page `long-text-fling-android` of `tools/frame-budget.py`
    (`scrollTileWaitFrames` 0). Before you blame the engine for a long phone frame, read the
    `bubblepopFrameSplit` line of that frame: on the moto new tab page the Linux replay with the
    phone's fields gave no engine frame above 2.2 ms. Record: section 14.2 of
    `docs/designissues/2026-12-03-gpu-compositor-layers.md`.
## Not measured or not built yet

GPU time on the phone; heat and energy on the phone; the engine's own phase times in the render reply
(`"stats": true`); a gate in the build of `danbri/factoidal-builds`. All are items of
https://github.com/danbri/factoidal-core/issues/1381.

Compositor layers (each animated subtree drawn one time into a texture, then composed with a matrix and an
opacity in each frame): design in
[`docs/designissues/2026-12-03-gpu-compositor-layers.md`](../../docs/designissues/2026-12-03-gpu-compositor-layers.md),
tracking https://github.com/danbri/factoidal-core/issues/1383 (compositor layers on the GPU). Until it is
built, a frame of a page with motion pays the whole-scene shader for every pixel: about 44 ns for each pixel
on the iPhone (125 ms at 1206 by 2334), whatever the scene content (frame path record, section 9.6).

A style change that moves no box (a class that sets only `color`) makes a whole layout and a whole scene today:
587 M instructions on the status page and 2,795 M on a page of 16,703 words, against 5 to 15 ms for a frame
where nothing changed (frame path record, section 9.21). Design in
[`docs/designissues/2026-12-04-style-change-without-layout.md`](../../docs/designissues/2026-12-04-style-change-without-layout.md),
tracking https://github.com/danbri/factoidal-core/issues/1397 (a style change that moves no box makes no
layout). Until it is built, count the layouts of a page's interactions with
`tools/ios/replay-layout-count.py` before you report that the page is smooth.

One walk of the item list for a pixel whose four samples agree (the shader walks the list 4 times for each
pixel today, 16 times at an edge): design in section 9.14 of the frame path record, tracking
https://github.com/danbri/factoidal-core/issues/1388 (scene shader: one walk for a pixel whose four samples
agree). Not built; its gain (1.9 to 3.4 times less GPU work) is an estimate from pictures, not a measurement.

Data kept between frames and on the GPU: in a steady frame of the ident page 2 to 5 transforms change and the
engine makes the whole scene again (72.7 M instructions at scale 2, 100.9 M at scale 3; tile lists 33 to 46%,
animation values 12 to 17%; frame path record, section 9.15). Stages K1 to K4 (kept compile and tile lists,
values, patches, a value table for a time window on the GPU):
https://github.com/danbri/factoidal-core/issues/1389 (steady frame: data kept between frames and on the
GPU). Not built. Design question 7 applies: before you say which phase is the cost, run the phase split; a
sentence in a design record said "the cost is not the evaluation of the values" with no measurement, and
the measurement gave 1/6 of the call.

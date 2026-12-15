#!/usr/bin/env python3
"""Frame budget gate: measure what the Foafnaut engine does for the frames of a page, and fail
when a budget is exceeded.

Owner, 2026-12-03, verbatim: "We do not want to end up with graphics this slow and janky ever
again so a checklist and some built-in code based tooling would be invaluable here."
Findings: docs/designissues/2026-12-03-bubblepopview-frame-path.md.
Tracking: https://github.com/danbri/factoidal-core/issues/1381 (BubblePopView frame path).

The tool needs an engine library that somebody built (`libweb-render.so`, from
`labs/demos/foafnaut/build-web-render.sh --native`, or the library of a factoidal-builds
release). It builds nothing. It sends the engine the same calls in the same order as
`tools/ios/replay-frame-loop.py` (and so as `tools/ios/BubblePopView.m`): a script session start,
a presentation turn whenever the clock reaches `nextWake`, and a binary render request for each
frame, with a fixed time step.

Commands (run from the repository root; LIB is the engine library):

  frame-budget.py measure --lib LIB [--pages tools/frame-budget/pages.json] [--instructions]
                          [--ir DIR] [--budgets FILE] [--out FILE]
      Print one JSON object with every metric of every page. `--out` also writes it to FILE.
      `--instructions` adds the callgrind metrics (three valgrind jobs, one after the other;
      about 3 minutes). `--ir DIR` adds the static counts over the generated C of the render
      modules (`labs/demos/foafnaut/.build/web-render/ir` after a build; 61 C files).
  frame-budget.py gate --lib LIB [the same options] [--require-all] [--measured FILE]
      Measure (or read FILE, a `measure` output), then compare with the budgets
      (`tools/frame-budget/budgets.json`). One line for each check:
          PASS|FAIL|XFAIL|STALE|NOT RUN  page  metric  value  (max N, target M)  [issue URL]
      Exit 0 only when no line is FAIL or STALE. A check that needs valgrind or the IR directory
      and was not run is NOT RUN; with `--require-all` a NOT RUN line makes the exit code 1.
      A page that could not run because a build product is missing (the plan olean of a
      `scroll.keep` page) gives FAIL for each of its budgets, with the command that builds it
      (`lake build L4Factoidal.FrameCost.ScrollPlan` in formal/lean4).
      Nothing prints PASS for a check that did not run.
        PASS     value at or below `max`, and no `xfail`
        FAIL     value above `max` (a regression, or a budget not met)
        XFAIL    `xfail` is set and the value is above `target` (a known shortfall: the issue
                 is open, and the value did not get worse than `max`)
        STALE    `xfail` is set and the value is at or below `target`: the shortfall is gone.
                 The person who fixed it removes `xfail` and lowers `max` (`ratchet` does both).
                 This is the rule of skills/test-suites/SKILL.md, "Expected failures".
        NOT RUN  no value (no `--instructions`, no `--ir`, no valgrind, no sample frame)
  frame-budget.py compare A.json B.json
      Two `measure` outputs, one line for each metric with both values and the ratio B/A. Exit 1
      when a gated metric of B is more than 5% above A (3% for instruction counts: callgrind
      counts repeat within about 1%). `hotShare` values are shown and not gated (a share rises
      when the total falls). Times are reported and never gated.
  frame-budget.py ratchet --lib LIB [the same options] [--budgets FILE] [--write]
      Print a budgets file in which `max` is the measured value plus 5% (rounded up) for each
      metric whose value is now below its `max`, and `xfail` is null where the value is at or
      below `target`. It writes nothing unless `--write` is given. Run it after a fix lands.

Files:
  tools/frame-budget/pages.json    the pages: name, html, points (`402x778`: the view in points),
                                   scale, frames, step (ms of animation time for each frame),
                                   sampleFrames (frames whose scene is decoded), profileFrames
                                   (the frames of the callgrind window; null: no callgrind job),
                                   animatesOnly; optional `start` (fields added to the session
                                   start), `actions` (`{atMs, actions}` input calls, as touches)
                                   and `quietFrom` (ms: where `quietPresentationLayouts` starts),
                                   `layoutWindows` (`{metric: [from ms, to ms]}`: the layout
                                   render calls of each window), `scroll` (`{step, layers}`: frame
                                   k scrolls to k x step CSS px with the desktop host's fields;
                                   `layers` adds `layers:true`).
                                   A page with `compositeHost` ("layers" or "plain"; Particle
                                   Rex, issue 1561) is measured by whole frames only: its `html` is
                                   loaded with the files of its folder at `url`, as the iOS and
                                   Android view hosts load the offline page, and `canvasFrames`
                                   [first, last) is the callgrind window (see the metric below).
  tools/frame-budget/budgets.json  for each page and metric `{max, target, xfail, finding}`;
                                   `engine` holds the static counts; `hotWatch` the watch list.
                                   `finding` is the section of the design record above.

Metrics, and the finding that each one catches. All are lower-is-better.
  dataBytesMax, tileBytesMax, packetBytesMax, rowsMax (rows = data bytes / 16)
                    the sizes of the data section, the tile section and the whole packet over all
                    frames. Finding 4.1: four invisible ellipses were 2,159,840 data bytes of the
                    worst frame (target 100,000).
  invisibleRowsMax  over `sampleFrames`: rows of the primitives that paint nothing (record
                    opacity 0: opacity 0, singular transform, or not visible). Finding 4.1:
                    131,116 rows of 134,363 in four ellipses at frame 210.
  offCanvasRowsMax  over `sampleFrames`: rows of the primitives whose box does not meet the
                    canvas [0,width] x [0,height] in device pixels. Finding 4.1 (they are still
                    flattened and listed in the edge tiles). The space of the record box: row 0
                    of a record is the primitive's bounds in ITS OWN space, before its transform
                    (rect: x y w h; circle: cx cy r; ellipse: cx cy rx ry; line: endpoints; polygon
                    and path: the box of the points). The record holds the inverse transform; the
                    tool inverts it, then maps to pixels with the mapping of the first 8 floats
                    (`(world - min) * s + t`), as `Primitive.screenBox` does in
                    labs/demos/foafnaut/SVG.lean (see `device_box` in tools/frame_budget_lib.py).
                    A stroked primitive's box is widened by 5 stroke widths plus 1 (the miter limit
                    is not in the record), so a primitive is counted only when it is surely outside.
  tileItemsMax, tileItemsP90
                    over `sampleFrames` (the worst frame): the most items listed in one 32 px
                    tile and the 90th percentile over all tiles. Finding 4.4 (the shader tests
                    every listed item for every sample).
  presentationTurns, turnsPerFrame
                    script turns that the loop made in `frames` frames. Finding 3 and plan item 3
                    (section 7): the phone ran one turn in each frame, 70 to 89 ms each. A page
                    that animates only transform and opacity needs none after the first frame.
  quietPresentationLayouts, quietPresentationTurns
                    (pages with `quietFrom`) the layouts that the presentation turns made from
                    `quietFrom` to the first input, and how many turns that was. A turn that
                    changes nothing must cost no layout. Finding of 2026-12-03 (record
                    docs/designissues/2026-12-03-css-compositor.md, "A turn that changes
                    nothing"): with a real-time AudioContext running, the page has a turn every
                    25 ms, and each presentation turn made a layout (33 to 72 ms on the iPhone,
                    docs/designissues/2026-12-03-bubblepopview-frame-path.md section 9.12).
                    Budget: 0.
  layoutsPerInputMax, layoutsPerInputFrameMax, inputInstructionsMax
                    (pages with `actions`) the most layouts of one input call, the most of one
                    frame with input (its input calls and its presentation turn: what one touch
                    costs on the phone), and the most script instructions of one input call. The
                    same record: the ident page's `gaze()` reads the box of each of 8 eyes and
                    writes its inline transform, and each read after a write made a layout (8 for
                    each pointer move, 1.6 to 2.0 s on the iPhone). Target: 1 for a frame.
                    `inputInstructionsMax` is gated on page `ident-sound-input` (no
                    `dangerouslyPermitAudio`: the same count in each run). On `ident-sound` it
                    is in the page's `reportOnly` list: printed under the times as "not gated",
                    because an input call there also runs the queued audio event tasks, whose
                    number follows the wall clock (the budget's `finding` has the runs).
  layoutRenderCallsStart, layoutRenderCallsStory (the names of `layoutWindows`)
                    (pages with `layoutWindows`) the render calls in the window whose work was a
                    layout (`"stats": true`: the answer's `frameClass`). On the phone a layout
                    render call is 0.6 to 1 s of CPU against about 30 ms for a paint (record
                    docs/designissues/2026-12-03-css-compositor.md, "Reasons of the layouts"). The
                    measure result has the reason of each (`layoutWhy` of the render answer, a
                    closed list: `WebDocument.renderWhy`) and of each turn layout in the window
                    (`Page.Host.layoutWhy`), printed by `gate` under the times. Target: 0.
  With `--instructions` (callgrind, `--instr-atstart=no`, 3 warm-up calls, then `callgrind_control
  -i on`, the calls, `-d`; the method of tools/ios/perf/callgrind-render.sh):
  instructionsPerRenderCall
                    8 render calls over `profileFrames`, total / 8. Finding 3: 350 M.
  instructionsPerRepeatedCall
                    the SAME request (frame `profileFrames[0]`) 8 times after the warm-up, total
                    / 8. Finding 4.3: the plain path that the iOS host uses keeps nothing, so it
                    costs the same as a changed frame. Target: under 5% of the changed frame.
  layersAskedPercent
                    (pages with `"layersAsked": true`) the repeated request of
                    instructionsPerRepeatedCall again with the composite fields of BubblePopView
                    (`compositeLayers: 1`), as a percentage of it. A page with no layer must cost
                    the same with layers asked: until f563c9f2a the fallback field copied the
                    whole answer head in each frame, 316% on status.html (layers record section
                    11.6). Budget 110%.
  instructionsPerPresentationTurn
                    8 presentation turns, total / 8 (null when the page needs no turn). Finding
                    3: 716 M (keyframe values matched again in each turn, section 3).
  hotShare.PATTERN  the inclusive share, in percent, of the render-call profile of the largest
                    function whose name contains PATTERN (nothing is summed). Findings 4.2 and 3:
                    `lean_cstr_to_nat` (25.3%) and `lean::mpz::` are the 2^53 literal that Lean
                    core reads from text at every Nat to Float conversion; `l_Float_ofScientific`
                    is the same code; `WebPaint_slotKey` (9.9%) and `toTextPrecise` (3.9%) parse
                    and write each animated transform as text; `lean_byte_array_push` (11.8%) is
                    one call for each byte of the data section. The watch list is `hotWatch` in
                    the budgets file.
  With `--instructions`, pages with `compositeHost` (driver tools/frame-budget/callgrind-canvas-frames.py,
  valgrind `--separate-threads=yes`, the driver's thread only: the sound render thread is not counted):
  instructionsPerCanvasFrame
                    one whole frame of the host's engine thread: the input calls that are due, the
                    presentation turn and the render call, total over `canvasFrames` / frames.
                    "layers": the render request of the phone apps with layers on (`compositeLayers`
                    1, `compositeCanvas`, `gpuCanvas`, the rasters and images the host holds), so the
                    canvas draws go to the host's GPU as ops; "plain": `compositeLayers` 0, the canvas
                    rastered on the CPU and sent as an image. Issue 1561, Particle Rex at 360 x 800
                    points, scale 2 (moto g06): "layers" about 72 M instructions a frame and "plain"
                    about 430 M before the repairs of 2026-12-09. The game uses Math.random, so the
                    count moves between runs: set `max` from three runs (rule of `ratchet`).
  canvasAnswerBytesMax
                    the largest render answer in the window, in bytes.
  With `--instructions`, pages with `layoutRender` ({"fromMs": N}; a page may also give `append`, text
  put after its document, such as a script that changes one class at 600 ms):
  instructionsLayoutRender
                    the engine call of the first render call with a new layout (`frameClass`) at or
                    after N ms, on the calling thread only (valgrind `--collect-atstart=no
                    --toggle-collect=web_document_compile*`, driver
                    tools/frame-budget/callgrind-layout-render.py; no sound thread, no tile listing
                    tasks). Its time and reason are printed under `reported.layoutRenderAt`. Issue
                    1395, section 9.21 of the frame path record: on the page of the app a layout
                    render was 2,678 M, of which `importantOverAnimation` made `ElemKeys.of` 120
                    times (2,438 M).
  calls.NAME        the calls of each function of `callsWatch` in the budgets file (default
                    `lean_nat_big_mod`, `lean_float_to_string`) in that same call, from the `calls=`
                    lines of the dump. 908,710 `lean_nat_big_mod` came from a 64-bit hash kept as a
                    `Nat` (`ancBit`); 360,545 `lean_float_to_string` from the layout written as
                    decimal text on long-text.html (the iOS request asks `layoutSections` since then).
  With `--instructions`, pages with `"firstTurn": true`:
  instructionsFirstTurn
                    the presentation turn of the first recorded request (script start and the first
                    style of every element) on the calling thread only
                    (tools/ios/perf/callgrind-gates.sh). Issue 1398: 8,864 M on the page of the app
                    (build 13), 1 frame in the first second on the phone.
  firstTurnCalls.NAME
                    the calls of each function of `firstTurnCallsWatch` in that turn (default
                    `lean_int_big_mod`: a script `%` on big integers until jsModFast; and
                    `CssValues_expandF`: shorthand expansion, kept with each rule since ExpandMemo).
  With `--ir DIR` (tools/lean-literal-parse-audit.py, run three times with `--count`):
  literalParseSites     `lean_cstr_to_nat("N")` in the body of a function. Finding 4.2.
  coreConversions       calls of `Float.ofNat` or `Float.ofInt` outside init code. Finding 4.2.
  floatLiteralsParse    Float literals that read 2^53 from text (the "parse" case). Finding 4.2.
  floatLiteralsSlowCase Float literals with an exponent above 22 or a mantissa of 2^53 or more
                        (big number arithmetic at each call). Finding 4.2.
  Reported and never gated (they depend on the machine): renderMsMedian, renderMsP95,
  renderMsMax, turnMsMedian, and how many frames have an engine time (turn plus render) above
  16.7 ms, 11.1 ms and 8.3 ms (60, 90 and 120 Hz). The 1-minute load average is printed beside
  them, with a warning when it is above 1.0: read the times only when it is not.

Key pages (`"keys": {...}` in pages.json; issue 1518, https://github.com/danbri/factoidal-core/issues/1518):
no frames. The page is the Settings page that the engine makes (`desktopSettingsPage` with the
fields of `keys.settings`), a session at `keys.surface` pixels and `keys.zoomUnit`, a touch tap on
the control `#keys.field`, then one `key` request for each code point of `keys.text`, as the phone
hosts send typed text (`frame_loop.rs` `page_key`; driver `frame_budget_lib.key_session`).
  keyWholeStyles        key turns that styled the whole document (`wholeStyles` of each answer,
                        summed). Until 2026-12-08 each typed character did: the value write (node
                        query op 169) forgot the kept styles, and the key's check that the
                        control is rendered (`PageEvents.rendered`) made a cascade of every
                        element and a layout, about 70 ms of engine time for each key on the
                        moto g06. A value write is neutral for the styles when no rule reads a
                        state that the value decides (`CSS.readsValueState`). Budget 0.
  keyLayoutsMax         the most layouts of one key turn. Budget 1.
  keyCommandsGrowth     `commandCount` of the answer of the last key less that of the third key:
                        the script commands that every frame replays on the source document.
                        Until 2026-12-08 each key added one `setValue` that no later key replaced
                        (it was a reading command, `Command.reads`): 4 commands after key 3, 34
                        after key 33, and each frame's replay grew with the text. Budget 0.
  instructionsPerKeyTurn (with `--instructions`) callgrind over the key turns after 3 warm-up
                        keys, total / keys (tools/frame-budget/callgrind-keys.py).
  Reported, not gated: keyMsMedian, keyMsMax (wall time of each key request), keyWholeWhy.

Sound pages (`"sound": true` in pages.json; issue 1387, https://github.com/danbri/factoidal-core/issues/1387):
no scene metrics. The page runs two times, each in a child process, `frames` presentation turns and
render calls of `step` ms, with the null audio sink (FOAFNAUT_AUDIO_SINK=null): once with
`dangerouslyPermitAudio` (sound from load) and once without (no sound). Linux only.
  audioSampleBytesSent  the bytes of buffer samples that the page sent to the sound engine through
                        ops 184 and 197 (op `audioRuns`, field sampleBytes, summed over the runs).
  audioAnonMb           the most anonymous resident memory (RssAnon of /proc/self/status, read
                        after each frame) of the run with sound, less that of the run with no
                        sound, in MB.
  Reported, not gated: firstSoundMs (task start to the first sample that is not zero), batchMaxMs,
  underruns of the null sink, byIdMsgs (starts that named a buffer by id).
  With `"audioHoldS": S` (issue 1384, https://github.com/danbri/factoidal-core/issues/1384), the run
  with sound waits after its frames (wall time, at most S + 90 s) until the sound engine has counted
  S seconds of context time, then reads the counts by second of op `audioRuns` (`counts.bySecond`):
  audioKernelsQuantumAtRest  kernels computed in the second from S - 1 to S s of context time,
                        divided by its quanta, rounded up. On the page of the app the score ends at about 25 s: 322 a
                        quantum before the rules of issue 1384, 0 with them.
  audioKernelsSecondMax the most kernels computed in one second of context time.
  Counts by context time: they do not depend on the load.
  Their budgets are in pages.json (`audioBudgets`: {metric: {max}}); `gate` checks them.

Method limits. The scene metrics describe the data section that the engine writes, not the
GPU. A frame that the GPU cannot draw in time is outside this tool: measure it on the device
(docs/designissues/2026-12-03-bubblepopview-frame-path.md, section 7, plan item 4). The first 3
frames are left out of the times. Instruction counts repeat within about 1% on one machine.

Exit status: 0 all checks hold; 1 a check is FAIL or STALE (or NOT RUN with `--require-all`), or
`compare` found a regression; 2 a usage or input error.
"""
import argparse
import hashlib
import json
import math
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import frame_budget_lib as fb  # noqa: E402

DEFAULT_PAGES = fb.REPO / "tools/frame-budget/pages.json"
DEFAULT_BUDGETS = fb.REPO / "tools/frame-budget/budgets.json"
DEFAULT_WATCH = ["lean_cstr_to_nat", "lean::mpz::", "l_Float_ofScientific", "toTextPrecise",
                 "WebPaint_slotKey", "lean_byte_array_push"]


AUDIO_METRICS = ("audioSampleBytesSent", "audioAnonMb")
KERNEL_METRICS = ("audioKernelsQuantumAtRest", "audioKernelsSecondMax")


def rss_anon_kb():
    try:
        for line in Path("/proc/self/status").read_text().splitlines():
            if line.startswith("RssAnon:"):
                return int(line.split()[1])
    except OSError:
        return None
    return None


def audio_start_request(page, width, height, zoom, sound):
    """The session start of one run of a sound page: the page's `start` fields, with
    `dangerouslyPermitAudio` set by the run (sound from load) or removed (no sound)."""
    start = {"op": "scriptSession", "action": "start", "engine": "bubblepop", "url": "about:blank",
             "width": width, "height": height, "zoomUnit": zoom, "instructionsPerMs": 7000}
    start.update(page.get("start", {}))
    start.pop("dangerouslyPermitAudio", None)
    if sound:
        start["dangerouslyPermitAudio"] = True
    return start


def audio_child(lib_path, page_json, sound):
    """One run of a sound page in this process; prints one JSON line."""
    page = json.loads(page_json)
    replay = fb.replay_module()
    lib = replay.load(lib_path)
    document = (fb.REPO / page["html"]).read_bytes()
    pw, ph = (int(x) for x in page["points"].split("x"))
    scale = page.get("scale", 1)
    # the picture size and zoom of fb.run_page (the iOS host's request contract)
    width, height = int(-(-pw * scale // 1)), int(-(-ph * scale // 1))
    zoom = int(round(scale * 100))
    step = page["step"]
    session = lib.web_session_new()
    start = audio_start_request(page, width, height, zoom, sound)
    answer, _ = replay.query(lib, session, document, start, width, height)
    answer = answer or {}
    script, commands, clock = answer.get("session"), answer.get("commands"), answer.get("clock", 0) or 0
    peak = rss_anon_kb() or 0
    for index in range(page["frames"]):
        if script is not None:
            turn, _ = replay.query(lib, session, b"", {
                "op": "scriptSession", "action": "presentation", "session": script,
                "ms": step if index else 0, "full": index == 0, "zoomUnit": zoom, "compositor": True},
                width, height)
            turn = turn or {}
            if isinstance(turn.get("commands"), list):
                commands = turn["commands"]
        request = {"cpu": False, "nativeAnimation": True, "animationTime": index * step, "checks": False,
                   "zoomUnit": zoom, "timelineMs": index * step + clock}
        if commands is not None:
            request["commands"] = commands
        replay.render(lib, session, document, request, width, height)
        peak = max(peak, rss_anon_kb() or 0)
    runs, _ = replay.query(lib, session, b"", {"op": "audioRuns"}, width, height)
    items = (runs or {}).get("items", [])
    hold = page.get("audioHoldS")
    by_second = None
    if sound and hold:
        # issue 1384: wait (wall time; the null sink is paced at the sample rate) until a run has
        # counted `hold` seconds of context time, at most hold + 90 s from here
        import time
        deadline = time.monotonic() + hold + 90
        while True:
            seconds = [((i.get("counts") or {}).get("bySecond") or []) for i in items]
            by_second = max(seconds, key=len) if seconds else []
            if len(by_second) >= hold or time.monotonic() > deadline:
                break
            time.sleep(1.0)
            runs, _ = replay.query(lib, session, b"", {"op": "audioRuns"}, width, height)
            items = (runs or {}).get("items", [])
    total = lambda key: sum(int(i.get(key, 0) or 0) for i in items)
    # an engine from before issue 1387 has no `sampleBytes` field: no value, not 0
    counted = any("sampleBytes" in i for i in items)
    out = {"rssAnonPeakKb": peak, "runs": len(items), "sampleBytes": total("sampleBytes") if counted else None,
           "byIdMsgs": total("byIdMsgs"), "underruns": total("underruns"),
           "firstSoundNs": min([int(i.get("firstSoundNs", 0) or 0) for i in items] or [0]),
           "batchMaxNs": max([int(i.get("batchMaxNs", 0) or 0) for i in items] or [0]),
           "holdS": hold, "bySecond": by_second}
    replay.query(lib, session, b"", {"op": "audioEnd"}, width, height)
    print(json.dumps(out), flush=True)


def audio_metrics(lib_path, page):
    """The metrics of a sound page: two child processes (sound, no sound)."""
    import os
    import subprocess
    env = dict(os.environ)
    env["FOAFNAUT_AUDIO_SINK"] = "null"
    runs = {}
    for mode in ("sound", "nosound"):
        cmd = [sys.executable, str(Path(__file__).resolve()), "audio-child", "--lib", str(lib_path),
               "--page", json.dumps(page)] + (["--sound"] if mode == "sound" else [])
        try:
            proc = subprocess.run(cmd, capture_output=True, text=True, env=env, timeout=1800)
        except subprocess.TimeoutExpired:
            return {}, {}, {m: "the %s run took more than 1,800 s" % mode for m in AUDIO_METRICS}
        lines = [l for l in proc.stdout.splitlines() if l.startswith("{")]
        if proc.returncode != 0 or not lines:
            return {}, {}, {m: "the %s run failed (exit %s)" % (mode, proc.returncode) for m in AUDIO_METRICS}
        runs[mode] = json.loads(lines[-1])
    return audio_from_runs(runs["sound"], runs["nosound"])


def audio_from_runs(sound, quiet):
    """(metrics, reported, notRun) from the child results of the run with sound and the run with
    no sound."""
    metrics = {"audioSampleBytesSent": sound["sampleBytes"],
               "audioAnonMb": round((sound["rssAnonPeakKb"] - quiet["rssAnonPeakKb"]) / 1024.0, 1)}
    notrun = {}
    if sound["sampleBytes"] is None:
        del metrics["audioSampleBytesSent"]
        notrun["audioSampleBytesSent"] = "the engine's op audioRuns has no sampleBytes field (before issue 1387)"
    reported = {"firstSoundMs": round(sound["firstSoundNs"] / 1e6, 1), "batchMaxMs": round(sound["batchMaxNs"] / 1e6, 1),
                "underruns": sound["underruns"], "byIdMsgs": sound["byIdMsgs"], "audioRuns": sound["runs"],
                "rssAnonSoundMb": round(sound["rssAnonPeakKb"] / 1024.0, 1),
                "rssAnonQuietMb": round(quiet["rssAnonPeakKb"] / 1024.0, 1)}
    if not sound["runs"]:
        # no value to gate: a run with no sound engine would pass every budget with 0
        return {}, reported, {m: "no audio run in the run with sound"
                                for m in AUDIO_METRICS + (KERNEL_METRICS if sound.get("holdS") else ())}
    if sound.get("holdS"):
        kernels, kernel_reported, kernel_notrun = kernel_metrics(sound.get("bySecond"), sound["holdS"])
        metrics.update(kernels)
        reported.update(kernel_reported)
        notrun.update(kernel_notrun)
    return metrics, reported, notrun


def kernel_metrics(by_second, hold):
    """`audioKernelsQuantumAtRest` and `audioKernelsSecondMax` (issue 1384) from the counts of op
    `audioRuns` by second of context time (rows [quanta, skipped, computed, ...]). Returns
    (metrics, reported, notRun). Counts by context time: they do not depend on the load."""
    rows = by_second or []
    if len(rows) < hold:
        return {}, {}, {m: "the run counted %d of %d seconds of context time (an engine from before issue "
                           "1384 has no counts)" % (len(rows), hold) for m in KERNEL_METRICS}
    quanta, _, computed = rows[hold - 1][:3]
    metrics = {"audioKernelsQuantumAtRest": -(-int(computed) // max(1, int(quanta))),
               "audioKernelsSecondMax": max(int(r[2]) for r in rows)}
    reported = {"audioKernelsSecondMaxAt": max(range(len(rows)), key=lambda i: int(rows[i][2])),
                "audioSkippedQuantaAtRest": int(rows[hold - 1][1])}
    return metrics, reported, {}


def audio_gate(result, pages):
    """Lines for the `audioBudgets` of the sound pages, and the exit code (1 on a FAIL)."""
    lines, code = [], 0
    for page in pages:
        for metric, budget in (page.get("audioBudgets") or {}).items():
            got = result["pages"].get(page["name"], {})
            value = got.get("metrics", {}).get(metric)
            if value is None:
                lines.append("NOT RUN  %s  %s  (%s)" % (page["name"], metric, got.get("notRun", {}).get(metric, "no value")))
                continue
            ok = value <= budget["max"]
            if not ok:
                code = 1
            lines.append("%s  %s  %s  %s  (max %s)  %s" % ("PASS" if ok else "FAIL", page["name"], metric, value,
                                                           budget["max"], budget.get("issue", "")))
    return lines, code


def read_json(path):
    try:
        return json.loads(Path(path).read_text())
    except (OSError, ValueError) as e:
        sys.exit("cannot read %s: %s" % (path, e))


def not_run_page(page, budgets, reason):
    """The `measure` entry of a page that could not run: each budget of the page is NOT RUN with
    `reason`, so the gate prints NOT RUN lines for it, not PASS and not a traceback."""
    names = set((budgets.get("pages") or {}).get(page["name"], {})) or {"page"}
    return {"metrics": {}, "reported": {}, "notRun": {name: reason for name in sorted(names)},
            "frames": page["frames"], "notRunReason": reason}


def report_only(page, metrics, reported):
    """Move the metrics named in the page's `reportOnly` from `metrics` to `reported["notGated"]`:
    `gate` prints them under the times and checks no budget on them."""
    for name in page.get("reportOnly", []):
        if name in metrics:
            reported.setdefault("notGated", {})[name] = metrics.pop(name)


def measure(args):
    """The `measure` result: {lib, loadAverage1m, pages: {name: {metrics, reported, notRun}}, engine}."""
    pages = read_json(args.pages)
    budgets = read_json(args.budgets) if Path(args.budgets).exists() else {}
    watch = budgets.get("hotWatch", DEFAULT_WATCH)
    calls_watch = budgets.get("callsWatch", fb.DEFAULT_CALLS_WATCH)
    replay = fb.replay_module()
    lib = replay.load(args.lib)
    result = {"schema": 1, "lib": str(args.lib),
              "libSha256": hashlib.sha256(Path(args.lib).read_bytes()).hexdigest(),
              "pagesSha256": hashlib.sha256(Path(args.pages).read_bytes()).hexdigest(),
              "loadAverage1m": fb.load_average(), "pages": {},
              "instructions": bool(args.instructions)}
    for page in pages:
        if page.get("keys"):
            print("page %s: %d key turns in #%s" % (page["name"], len(page["keys"]["text"]), page["keys"]["field"]),
                  file=sys.stderr)
            metrics, reported, notrun = fb.key_metrics(lib, page)
            if args.instructions:
                print("page %s: callgrind, the key turns" % page["name"], file=sys.stderr)
                with tempfile.TemporaryDirectory(prefix="frame-budget-keys-") as work:
                    extra, extra_notrun = fb.key_instruction_metrics(args.lib, page, work)
                metrics.update(extra)
                notrun.update(extra_notrun)
            else:
                notrun["instructionsPerKeyTurn"] = "run with --instructions"
            result["pages"][page["name"]] = {"metrics": metrics, "reported": reported, "notRun": notrun,
                                             "frames": len(page["keys"]["text"]), "keys": True}
            continue
        print("page %s: %d frames of %d ms" % (page["name"], page["frames"], page["step"]), file=sys.stderr)
        if page.get("compositeHost"):
            if args.instructions:
                print("page %s: callgrind, whole frames %s with the %s request of the phone hosts"
                      % (page["name"], page["canvasFrames"], page["compositeHost"]), file=sys.stderr)
                with tempfile.TemporaryDirectory(prefix="frame-budget-canvas-") as work:
                    metrics, notrun = fb.canvas_frame_metrics(args.lib, page, work)
            else:
                metrics, notrun = {}, {k: "run with --instructions"
                                       for k in ("instructionsPerCanvasFrame", "canvasAnswerBytesMax")}
            result["pages"][page["name"]] = {"metrics": metrics, "reported": {}, "notRun": notrun,
                                             "frames": page["frames"]}
            continue
        if page.get("sound"):
            metrics, reported, notrun = audio_metrics(args.lib, page)
            result["pages"][page["name"]] = {"metrics": metrics, "reported": reported, "notRun": notrun,
                                             "frames": page["frames"], "sound": True}
            continue
        missing = fb.plan_missing(page)
        if missing:
            print("page %s: not run: %s" % (page["name"], missing), file=sys.stderr)
            result["pages"][page["name"]] = not_run_page(page, budgets, missing)
            continue
        metrics, reported, notrun, recording, info = fb.run_page(lib, page)
        if page.get("layoutRender") and args.instructions:
            print("page %s: callgrind, the first render call with a new layout from %d ms"
                  % (page["name"], page["layoutRender"]["fromMs"]), file=sys.stderr)
            with tempfile.TemporaryDirectory(prefix="frame-budget-layout-") as work:
                extra, extra_notrun, detail = fb.layout_render_metrics(args.lib, recording, page, calls_watch, work)
            metrics.update(extra)
            notrun.update(extra_notrun)
            reported["layoutRenderAt"] = detail
        elif page.get("layoutRender"):
            for name in ["instructionsLayoutRender"] + ["calls." + c for c in calls_watch]:
                notrun[name] = "run with --instructions"
        first_watch = budgets.get("firstTurnCallsWatch", fb.DEFAULT_FIRST_TURN_CALLS_WATCH)
        if page.get("firstTurn") and args.instructions:
            print("page %s: callgrind, the first presentation turn" % page["name"], file=sys.stderr)
            with tempfile.TemporaryDirectory(prefix="frame-budget-first-turn-") as work:
                extra, extra_notrun = fb.first_turn_metrics(args.lib, recording, first_watch, work)
            metrics.update(extra)
            notrun.update(extra_notrun)
        elif page.get("firstTurn"):
            for name in ["instructionsFirstTurn"] + ["firstTurnCalls." + c for c in first_watch]:
                notrun[name] = "run with --instructions"
        if args.instructions and not page.get("profileFrames"):
            print("page %s: no profile window (profileFrames), no callgrind job" % page["name"], file=sys.stderr)
        elif args.instructions:
            print("page %s: callgrind, three jobs" % page["name"], file=sys.stderr)
            with tempfile.TemporaryDirectory(prefix="frame-budget-") as work:
                extra, extra_notrun = fb.instruction_metrics(args.lib, recording, page, info, watch, work)
            metrics.update(extra)
            notrun.update(extra_notrun)
        else:
            for name in ("instructionsPerRenderCall", "instructionsPerRepeatedCall",
                         "instructionsPerPresentationTurn"):
                notrun[name] = "run with --instructions"
            for pattern in watch:
                notrun["hotShare." + pattern] = "run with --instructions"
        report_only(page, metrics, reported)
        result["pages"][page["name"]] = {"metrics": metrics, "reported": reported, "notRun": notrun,
                                         "animatesOnly": page.get("animatesOnly"), "frames": page["frames"]}
        if info.get("layoutReasons"):
            result["pages"][page["name"]]["layoutReasons"] = info["layoutReasons"]
    metrics, notrun = fb.static_counts(args.ir)
    result["engine"] = {"metrics": metrics, "notRun": notrun}
    load = result["loadAverage1m"]
    if load is not None and load > 1.0:
        print("warning: load average (1 minute) is %.2f, above 1.0: read the times with care" % load,
              file=sys.stderr)
    if args.out:
        Path(args.out).write_text(json.dumps(result, indent=1) + "\n")
    return result


def print_reported(result):
    load = result.get("loadAverage1m")
    print()
    print("reported, not gated (machine dependent); load average (1 minute): %s" %
          ("%.2f" % load if load is not None else "unknown"))
    if load is not None and load > 1.0:
        print("warning: load average is above 1.0, so these times include other work")
    for name, page in result["pages"].items():
        parts = []
        for key, value in page["reported"].items():
            if key == "notGated":
                parts.append("not gated: " + ", ".join("%s %s" % kv for kv in value.items()))
                continue
            if page.get("sound") or page.get("keys"):
                parts.append("%s %s" % (key, value) if not key.startswith("keyMs") else "%s %s ms" % (key, value))
                continue
            parts.append("%s %s ms" % (key, value) if key.startswith(("render", "turn")) else
                         "%s %s of %s frames" % (key, value, page.get("frames", "?")))
        print("  " + name + ": " + ", ".join(parts))
        for metric, why in (page.get("layoutReasons") or {}).items():
            lo, hi = why["window"]
            print("    %s (%d to %d ms): %d layout render calls (%s); %d turn layouts (%s)" % (
                metric, lo, hi, why["renderLayoutCalls"],
                ", ".join("%s %d" % kv for kv in why["render"].items()) or "none",
                why["turnLayouts"], ", ".join("%s %d" % kv for kv in why["turn"].items()) or "none"))


def fail_pages_not_run(result, lines):
    """Gate: each budget of a page that could not run (`notRunReason`: a build product that the
    page needs is missing, such as the plan olean of a `scroll.keep` page) is FAIL, with the
    reason, which gives the command that makes the page run. Other NOT RUN lines (no
    `--instructions`, no sample frame) stay NOT RUN and fail only with `--require-all`. Cost of
    the NOT RUN status for a missing olean: on 2026-12-04 11 budgets of the two `long-text-scroll-kept`
    pages were NOT RUN in gate runs with exit 0, and nobody saw it for a day."""
    out = []
    for line in lines:
        status, group, metric, value, reason, budget = line
        page = result.get("pages", {}).get(group) or {}
        if status == "NOT RUN" and page.get("notRunReason"):
            line = ("FAIL", group, metric, value, "not run: " + page["notRunReason"], budget)
        out.append(line)
    return out


def format_gate_line(line):
    if line[0] == "FAIL" and line[3] is None:
        return "%-7s  %s  %s  (%s)" % (line[0], line[1], line[2], line[4])
    return fb.format_line(line)


def gate(args):
    result = read_json(args.measured) if args.measured else measure(args)
    budgets = read_json(args.budgets)
    scene = dict(result, pages={k: v for k, v in result["pages"].items() if not v.get("sound")})
    lines, code = fb.evaluate(scene, budgets, args.require_all)
    lines = fail_pages_not_run(scene, lines)
    if any(l[0] == "FAIL" for l in lines):
        code = 1
    for line in lines:
        print(format_gate_line(line))
    audio_lines, audio_code = audio_gate(result, read_json(args.pages))
    for line in audio_lines:
        print(line)
    if audio_code or (args.require_all and any(l.startswith("NOT RUN") for l in audio_lines)):
        code = 1
    counts = {}
    for line in lines:
        counts[line[0]] = counts.get(line[0], 0) + 1
    print("checks: %d total, %s" % (len(lines), ", ".join(
        "%d %s" % (counts.get(s, 0), s.lower()) for s in ("PASS", "FAIL", "XFAIL", "STALE", "NOT RUN"))))
    print_reported(result)
    return code


def compare(args):
    a, b = read_json(args.a), read_json(args.b)
    errors = []
    page_inputs = getattr(args, "pages", None)
    required = {p["name"]: p for p in read_json(page_inputs)} if page_inputs else None
    if page_inputs and not required:
        errors.append("required page population is empty")
    for side, result in (("A", a), ("B", b)):
        pages = result.get("pages", {})
        if not pages:
            errors.append(f"{side}: no frame pages measured")
        if required is not None and set(pages) != set(required):
            errors.append(f"{side}: page population differs from required inputs "
                          f"(missing {sorted(set(required) - set(pages))}; unexpected {sorted(set(pages) - set(required))})")
        if page_inputs and result.get("pagesSha256") != hashlib.sha256(Path(page_inputs).read_bytes()).hexdigest():
            errors.append(f"{side}: page-input SHA-256 differs or is absent")
        for name, page in pages.items():
            if page.get("notRunReason"):
                errors.append(f"{side} {name}: not run: {page['notRunReason']}")
            if required is None or name not in required:
                continue
            definition = required[name]
            report_only = set()
            if definition.get("compositeHost"):
                # The producer also returns NOT RUN when callgrind is unavailable,
                # even with --instructions. These remain optional measurements.
                metrics = ()
            elif definition.get("keys"):
                metrics = fb.KEY_METRICS
            elif definition.get("sound"):
                # sampleBytes and kernel counters are optional on older native ABIs.
                metrics = ("audioAnonMb",)
            else:
                # These six values are unconditional in run_page; instruction, sample-frame
                # and IR metrics keep their existing optional NOT RUN behaviour.
                metrics = ["dataBytesMax", "tileBytesMax", "packetBytesMax", "rowsMax",
                           "presentationTurns", "turnsPerFrame"]
                if definition.get("quietFrom") is not None:
                    metrics += ["quietPresentationLayouts", "quietPresentationTurns"]
                metrics += list((definition.get("layoutWindows") or {}).keys())
                if (definition.get("scroll") or {}).get("keep"):
                    metrics += ["keptEngineCalls", "keptWaitFrames", "keptRenderFrames", "keptBandBytesMax"]
                last_ms = (definition.get("frames", 0) - 1) * definition.get("step", 0)
                if any(a["atMs"] <= last_ms for a in definition.get("actions", [])):
                    metrics += ["layoutsPerInputMax", "layoutsPerInputFrameMax", "inputInstructionsMax"]
                report_only = set(definition.get("reportOnly", []))
            for metric in metrics:
                values = (page.get("reported", {}).get("notGated", {}) if metric in report_only
                          else page.get("metrics", {}))
                value = values.get(metric)
                if isinstance(value, bool) or not isinstance(value, (int, float)) or not math.isfinite(value):
                    errors.append(f"{side} {name}: required metric {metric} is absent or not finite")
    if set(a.get("pages", {})) != set(b.get("pages", {})):
        errors.append("A and B measured different page populations")
    lines, regressions = fb.compare_measures(a, b)
    for error in errors:
        print("FAIL coverage: " + error)
    for line in lines:
        print(line)
    print("regressions: %d" % len(regressions))
    if errors:
        print("coverage failures: %d" % len(errors))
    return 1 if regressions or errors else 0


def ratchet(args):
    result = read_json(args.measured) if args.measured else measure(args)
    new, changes = fb.ratchet(result, read_json(args.budgets))
    text = json.dumps(new, indent=2) + "\n"
    if args.write:
        Path(args.budgets).write_text(text)
        print("wrote %s: %d change(s)" % (args.budgets, len(changes)), file=sys.stderr)
    else:
        print(text, end="")
        print("%d change(s); nothing written (use --write)" % len(changes), file=sys.stderr)
    for change in changes:
        print("  " + change, file=sys.stderr)
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)

    def common(sp):
        sp.add_argument("--lib", help="engine library (libweb-render.so)")
        sp.add_argument("--pages", default=str(DEFAULT_PAGES))
        sp.add_argument("--instructions", action="store_true", help="also run the callgrind jobs")
        sp.add_argument("--ir", help="directory of the generated C of the render modules")
        sp.add_argument("--budgets", default=str(DEFAULT_BUDGETS))
        sp.add_argument("--measured", help="read a `measure` output instead of measuring")
        sp.add_argument("--out", help="write the measure result to this file")

    for name in ("measure", "gate", "ratchet"):
        sp = sub.add_parser(name)
        common(sp)
        if name == "gate":
            sp.add_argument("--require-all", action="store_true", help="a NOT RUN check fails the gate")
        if name == "ratchet":
            sp.add_argument("--write", action="store_true")
    sp = sub.add_parser("audio-child")
    sp.add_argument("--lib", required=True)
    sp.add_argument("--page", required=True)
    sp.add_argument("--sound", action="store_true")
    sp = sub.add_parser("compare")
    sp.add_argument("a")
    sp.add_argument("b")
    sp.add_argument("--pages", help="require exactly these page inputs (used by the A/B gate)")
    args = ap.parse_args(argv)
    if args.cmd in ("measure", "gate", "ratchet") and not args.lib and not getattr(args, "measured", None):
        ap.error("--lib is required")
    if args.cmd == "audio-child":
        audio_child(args.lib, args.page, args.sound)
        sys.stdout.flush()
        import os
        os._exit(0)
    if args.cmd == "measure":
        print(json.dumps(measure(args), indent=1))
        return 0
    return {"gate": gate, "compare": compare, "ratchet": ratchet}[args.cmd](args)


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""Summarise the frame record of BubblePopView (tools/ios/BubblePopView.m) from a console log.

Usage:

    python3 tools/ios/frame-record.py FILE [--compare OTHER] [--min-frames 3] [--json]

FILE is the standard error of the app (for example the output of
`tools/ios/build-device.sh console SECONDS`). A line may have a prefix before its `{`.

The tool keeps the `bubblepopFrames` records with `animated` > 0 and `bubblepopFrames` >=
`--min-frames`, and prints the filter. For each numeric field it prints median, minimum,
maximum and count over the kept records; for `thermal`, `lowPower` and `shaderTest` the count
of each value.
It lists the `bubblepopIdle` and `bubblepopIdleEnded` lines. It reads the record before
2026-12-03 (ten fields) and each later form of the record.

gpuPassMs. The host gives the value of the last valid GPU pass sample in every record, so the
same sample can be in many records. The tool uses gpuPassMs only from the records where
gpuPassSamples went up since the record before (the first record: gpuPassSamples > 0).
- When gpuPassSamples went up in one record only, and records follow it, the tool prints
  "gpuPassMs: one sample only, not valid as a series". This is a data defect: exit status 1.
  Cost of not having this rule: on 2026-12-03 an iPhone run gave gpuPassMs 107.743 in all 84
  records; it was one sample, read once and repeated.
- When the records have gpuPassMs and no gpuPassSamples (the host of commit d5747adae), the
  tool leaves gpuPassMs out and says why.

Limit verdict. From the medians of the kept records that start after the first 3 seconds of
the log:
- acquireMsMean > 2 ms: "limit: GPU or display (wait for the drawable N ms)". Reason: the
  surface has frameLatency + 1 drawables (wgpu `desired_maximum_frame_latency`). The CPU waits
  in `get_current_texture` when all drawables are in use; one is free again only when the
  picture before it is on the display. So a long wait shows that the GPU work, or the display,
  sets the frame rate, and less CPU work does not make more frames. With frameLatency 1 (two
  drawables) the engine call and this wait are in sequence on the main thread: a frame whose
  engine call and wait add to more than one display interval takes two (iPhone, 2026-12-03:
  frameMsMedian 33.2 ms, engine 17.8 ms, wait 16.6 ms at scale 3).
- else cpuShare >= 0.9: "limit: CPU (main thread)".
- else: "limit: not clear".

gpuPassRejectZero, gpuPassRejectMax, gpuPassRejectOrder split gpuPassRejects by reason: a
word 0, a word with all bits set (Metal's MTLCounterErrorValue), end before begin.

shaderTest. A record with a shaderTest other than "none" comes from the test shader change
(launch argument BubblePopShaderTest). The tool prints the note "shaderTest: NAME: test shader
change; not a frame rate of the product".

gpuLoop. A record with gpuLoop true comes from the GPU loop (launch argument BubblePopGpuLoop):
the view draws one kept scene again on every display tick, with no script turn and no engine
call. When a log has such records, the tool keeps only them (the records before the loop are
the warm-up) and says so in the filter. It prints the note "gpuLoop: frames are redraws of one
scene; frame time = GPU pass or display interval; not a frame rate of the product", and the
frame interval 1000 / fps. The limit verdict of a loop run is never "CPU": the loop has almost
no CPU work. It is, from the same medians:
- fps >= 0.9 * displayHz: "limit (GPU loop): display (N fps on a Z Hz display)": the GPU pass is
  shorter than the display interval.
- else acquireMsMean > 2 ms: "limit (GPU loop): GPU pass (frame interval N ms; wait for the
  drawable A ms)".
- else: "limit (GPU loop): not clear".
gpuPassOrderMs is begin minus end (ms) of the last timer sample rejected for end before begin.

frameLatency. `desired_maximum_frame_latency` of the surface (launch argument
BubblePopFrameLatency, default 2 from 2026-12-03). A record without the field comes from a
host that used 1. It is summarised as a number.

Fields after frameLatency that a record has only in some runs (BubblePopView.m, flushRecordAt:):
`frameClass` (launch argument BubblePopFrameStats 1), an object of counts by class; the summary's
`frameClasses` adds them over the kept records, and the text output prints them. `audioState`
(the state of the page's first real-time audio context) is counted like `thermal`; the other sound
fields (audioContexts, audioFramesPlayed, audioUnderruns, sinkRuns, sinkFramesRead, sinkUnderruns,
sinkSilent) are numbers. A record of a page with no audio context has none of them.
`footprintMb` (phys_footprint), `footprintPeakMb` (ledger_phys_footprint_peak, when the SDK has it)
and `threads`: the summary's `memory` gives for each the first, last and largest value over all
records of the file, and the growth for each minute (`perMinute`; none with less than 1 s between
the first and the last record that has the field).
Compositor layer fields (launch argument BubblePopLayers 1; section 9.8 of
docs/designissues/2026-12-03-gpu-compositor-layers.md): the numbers are summarised as the others,
and the summary's `layers` gives the totals over all records of the file of the counts
(compositeFrames, compositeSameFrames, fallbackFrames, rastersMade, rasterPx, compositeErrors), the
largest textureBytesPeak and compositeOpsMax, and `fallbackReasons` added by reason. A
compositeSame render call is not in bubblepopFrames or the frame times.

Display rate. `preferredHz` is the preferred rate that the display link asks for (launch argument
BubblePopDisplayHz: 60, 80, 90 or 120; default 60; a record without the field comes from a host that
asked for 60). `ticks` is the number of display link callbacks in the record. The display can give
fewer ticks than preferredHz (Low Power Mode, heat, a screen with no ProMotion), so the tool never
assumes 60 ticks: the summary's `rate` gives, over the kept records, ticks for each second, served
frames for each second (bubblepopFrames plus compositeSameFrames: a compositeSame tick shows the last
picture again, so it is served) and served for each tick (1: each tick the display gave was served).
The text output prints it on the line `rate:`.

Frame time. `frameTime` is the rule of the animation time of a frame (launch argument
BubblePopFrameTime: `target`, the display link's targetTimestamp, the default; `callback`, the time
when the callback runs). `timeStepMsMin` and `timeStepMsMax` are the smallest and largest step of the
animation time between two consecutive frames that the engine made in the record (`timeSteps` steps;
0 steps: both 0), `callbackLateMsMax` the largest delay of a callback after its tick's timestamp, and
`tickIntervalMs` the display interval of the last tick. The summary's `steps` gives, over the kept
records with at least two steps, the number of seconds whose (max - min) step is above 2 ms
(UNEVEN_STEP_MS), its share, and the largest (max - min); the text output prints it on the line
`steps:`. A record without these fields is not counted.

Start line. The app prints one `bubblepopStart` line (BubblePopStartup.h): the time from the
process start (kernel) to the first frame on the display, by phase, and the stages of the first
render call. The summary's `start` is that object (None without the line); the text output prints
it on the lines `start:`.

`--compare OTHER` prints, for each numeric field, the median in FILE, the median in OTHER and
the ratio OTHER / FILE, and a warning when the records have more than one `scale` (the
render scale test option, BubblePopRenderScale), more than one `shaderTest`, more than one
`gpuLoop` value (a record without the field counts as false), more than one `frameLatency`
(a record without the field counts as 1), or more than one `preferredHz` (a record without the
field counts as 60). `--json` prints
the same as one JSON object.

Exit status: 1 when FILE (or OTHER) has no `bubblepopFrames` record, or has a data defect
(above); 2 on a usage error; else 0. Python standard library only.
"""
import argparse
import json
import statistics
import sys

# The fields of the record, in the order of the format string in BubblePopView.m
# (tools/ios/test_frame_record.py checks that the two agree).
FRAME_FIELDS = (
    "bubblepopFrames", "seconds", "fps", "frameMsMedian", "frameMsMax", "presentationMsMean",
    "renderMsMean", "animated", "width", "height", "ticks", "renders", "turns", "skipped",
    "engineMsMean", "decodeMsMean", "planMsMean", "uploadMsMean", "acquireMsMean",
    "encodeMsMean", "submitMsMean", "presentMsMean", "dataBytes", "tileBytes", "gpuPassMs",
    "gpuPassChosen", "gpuPassSamples", "gpuPassRejects", "gpuPassMapFailures",
    "gpuPassRejectZero", "gpuPassRejectMax", "gpuPassRejectOrder",
    "tickMsMedian", "displayHz", "preferredHz",
    "tickIntervalMs", "callbackLateMsMax", "timeStepMsMin", "timeStepMsMax", "timeSteps", "frameTime",
    "cpuMs", "cpuShare", "thermal", "lowPower", "scale",
    "shaderTest", "gpuLoop", "gpuPassOrderMs", "frameLatency",
)
# Fields whose values are counted, not summarised as numbers.
STATE_FIELDS = ("thermal", "lowPower", "shaderTest", "gpuLoop", "audioState", "frameTime")
# A field whose value is an object of counts: the kept records' counts are added
# (summary "frameClasses").
FRAME_CLASS = "frameClass"
# Memory and thread fields (read once for each record): the summary's "memory" gives, over all
# records of the file in log order, the first, last and largest value and the growth for each
# minute (last minus first, divided by the minutes between them, from the records' seconds).
MEMORY_FIELDS = ("footprintMb", "footprintPeakMb", "threads")
# Compositor layer counts of a record period: the summary's "layers" adds them over all records.
LAYER_COUNTS = ("compositeFrames", "compositeSameFrames", "fallbackFrames", "rastersMade",
                "rasterPx", "compositeErrors")
# Layer fields whose largest value over all records goes in the summary's "layers".
LAYER_PEAKS = ("textureBytesPeak", "compositeOpsMax")
# An object of counts by fallback reason; the summary's "layers" adds them.
FALLBACK_REASONS = "fallbackReasons"
IDLE_KEYS = ("bubblepopIdle", "bubblepopIdleEnded")
# The start line of the app (BubblePopStartup.h): phases from process start to the first frame.
START_KEY = "bubblepopStart"
START_PHASES = ("beforeMain", "mainToPageRead", "pageReadToView", "audioSession", "engineStart",
                "toFirstDraw", "sessionStart", "firstTurn", "toRenderCall", "renderCall", "toPresented")
# The limit verdict uses the records that start after this many seconds of the log.
SETTLE_SECONDS = 3.0
# A median wait for the drawable above this (ms) means that the GPU or the display sets the rate.
ACQUIRE_LIMIT_MS = 2.0
# A median CPU share at or above this means that the CPU sets the rate.
CPU_LIMIT_SHARE = 0.9
ONE_SAMPLE = "gpuPassMs: one sample only, not valid as a series"
NO_SAMPLE_COUNT = "gpuPassMs: the record has no gpuPassSamples, so gpuPassMs is left out"
NO_SAMPLE = "gpuPassMs: no sample"
GPU_LOOP = ("gpuLoop: frames are redraws of one scene; frame time = GPU pass or display interval; "
            "not a frame rate of the product")
# In the GPU loop, a median fps at or above this share of displayHz means that the display sets
# the rate.
DISPLAY_SHARE = 0.9
# The frame latency of a record without the frameLatency field (hosts before 2026-12-03).
OLD_FRAME_LATENCY = 1
# The preferred display rate of a record without the preferredHz field (hosts before 2026-12-04:
# kDisplayPreferredHz 60).
OLD_PREFERRED_HZ = 60
# A record second is uneven when its largest step of the animation time minus its smallest is
# above this (ms): on the app page a drop moves about 54 px for each frame, so 1 ms is about 3 px.
UNEVEN_STEP_MS = 2.0


def json_lines(text):
    """Every JSON object in `text` that starts at the first `{` of a line."""
    decoder = json.JSONDecoder()
    for line in text.splitlines():
        start = line.find("{")
        if start < 0:
            continue
        try:
            value, _ = decoder.raw_decode(line[start:])
        except ValueError:
            continue
        if isinstance(value, dict):
            yield value


def is_number(value):
    return isinstance(value, (int, float)) and not isinstance(value, bool)


def is_kept(record, min_frames):
    return (is_number(record.get("animated")) and record["animated"] > 0
            and is_number(record.get("bubblepopFrames")) and record["bubblepopFrames"] >= min_frames)


def is_loop(record):
    return record.get("gpuLoop") is True


def read_log(text, min_frames):
    """The records of one log: all frame records, the kept ones, and the idle lines. When the log
    has gpuLoop records, only they are kept."""
    frames, idle = [], []
    for value in json_lines(text):
        if "bubblepopFrames" in value:
            frames.append(value)
        elif any(key in value for key in IDLE_KEYS) or START_KEY in value:
            idle.append(value)
    loop = any(is_loop(r) for r in frames)
    kept = [r for r in frames if is_kept(r, min_frames) and (is_loop(r) or not loop)]
    return frames, kept, idle


def field_order(records):
    """FRAME_FIELDS first, then any other field in the order in which it first appears."""
    order = list(FRAME_FIELDS)
    for record in records:
        for key in record:
            if key not in order:
                order.append(key)
    return order


def new_samples(frames):
    """The ids of the frame records in which gpuPassSamples went up, in log order."""
    rose, before = [], 0
    for record in frames:
        count = record.get("gpuPassSamples")
        if not is_number(count):
            continue
        if count > before:
            rose.append(id(record))
        before = max(before, count)
    return rose


def gpu_pass_check(frames):
    """(ids of the records whose gpuPassMs is a new sample, notes, defects)."""
    if not any("gpuPassMs" in r for r in frames):
        return None, [], []
    if not any("gpuPassSamples" in r for r in frames):
        return set(), [NO_SAMPLE_COUNT], []
    rose = new_samples(frames)
    if not rose:
        return set(), [NO_SAMPLE], []
    if len(rose) == 1 and id(frames[-1]) != rose[0]:
        return set(rose), [], [ONE_SAMPLE]
    return set(rose), [], []


def after_settle(frames, kept):
    """The kept records that start after SETTLE_SECONDS of the log (sum of `seconds`)."""
    kept_ids = {id(r) for r in kept}
    out, start = [], 0.0
    for record in frames:
        if start >= SETTLE_SECONDS and id(record) in kept_ids:
            out.append(record)
        seconds = record.get("seconds")
        start += seconds if is_number(seconds) else 0.0
    return out


def median_of(records, key):
    values = [r[key] for r in records if is_number(r.get(key))]
    return statistics.median(values) if values else None


def loop_verdict(records):
    """The limit line of GPU loop records: display, GPU pass or not clear; never CPU."""
    fps, hz, acquire = (median_of(records, k) for k in ("fps", "displayHz", "acquireMsMean"))
    if fps and hz and fps >= DISPLAY_SHARE * hz:
        return "limit (GPU loop): display (%s fps on a %s Hz display)" % (number_text(fps), number_text(hz))
    if fps and acquire is not None and acquire > ACQUIRE_LIMIT_MS:
        return "limit (GPU loop): GPU pass (frame interval %s ms; wait for the drawable %s ms)" % (
            number_text(1000.0 / fps), number_text(acquire))
    return "limit (GPU loop): not clear"


def limit_verdict(records):
    """The limit line, from the medians of `records` (see the module doc string)."""
    if records and all(is_loop(r) for r in records):
        return loop_verdict(records)
    acquire = [r["acquireMsMean"] for r in records if is_number(r.get("acquireMsMean"))]
    share = [r["cpuShare"] for r in records if is_number(r.get("cpuShare"))]
    if acquire and statistics.median(acquire) > ACQUIRE_LIMIT_MS:
        return "limit: GPU or display (wait for the drawable %s ms)" % number_text(statistics.median(acquire))
    if share and statistics.median(share) >= CPU_LIMIT_SHARE:
        return "limit: CPU (main thread)"
    return "limit: not clear"


def summarise(frames, kept, idle, min_frames):
    numbers, states = {}, {}
    new_gpu, notes, defects = gpu_pass_check(frames)
    for key in field_order(kept):
        if key == "gpuPassMs" and new_gpu is not None:
            values = [r[key] for r in kept if key in r and id(r) in new_gpu]
        else:
            values = [r[key] for r in kept if key in r]
        if key in STATE_FIELDS:
            counts = {}
            for v in values:
                name = json.dumps(v) if not isinstance(v, str) else v
                counts[name] = counts.get(name, 0) + 1
            if counts:
                states[key] = counts
            continue
        values = [v for v in values if is_number(v)]
        if values:
            numbers[key] = {"median": statistics.median(values), "min": min(values),
                            "max": max(values), "count": len(values)}
    settled = after_settle(frames, kept)
    scales = sorted({r["scale"] for r in kept if is_number(r.get("scale"))})
    shader_tests = sorted({r["shaderTest"] for r in kept if isinstance(r.get("shaderTest"), str)})
    for name in shader_tests:
        if name != "none":
            notes.append("shaderTest: %s: test shader change; not a frame rate of the product" % name)
    gpu_loops = sorted({is_loop(r) for r in kept})
    latencies = sorted({frame_latency(r) for r in kept})
    classes = {}
    for r in kept:
        value = r.get(FRAME_CLASS)
        if isinstance(value, dict):
            for name, count in value.items():
                if is_number(count):
                    classes[name] = classes.get(name, 0) + count
    loop = any(is_loop(r) for r in frames)
    if loop:
        notes.append(GPU_LOOP)
        fps = median_of(kept, "fps")
        if fps:
            notes.append("gpuLoop: frame interval %s ms (1000 / median fps)" % number_text(1000.0 / fps))
    return {
        "filter": "animated > 0 and bubblepopFrames >= %d%s" % (
            min_frames, " and gpuLoop true (the log has GPU loop records)" if loop else ""),
        "records": len(frames),
        "kept": len(kept),
        "fields": numbers,
        "states": states,
        "idle": [line for line in idle if START_KEY not in line],
        "start": next((line[START_KEY] for line in idle if isinstance(line.get(START_KEY), dict)), None),
        "limit": limit_verdict(settled),
        "limitRecords": len(settled),
        "scales": scales,
        "shaderTests": shader_tests,
        "gpuLoops": gpu_loops,
        "frameLatencies": latencies,
        "preferredHzs": sorted({preferred_hz(r) for r in kept}),
        "rate": rate_summary(kept),
        "steps": step_summary(kept),
        "frameClasses": dict(sorted(classes.items())),
        "memory": memory_summary(frames),
        "layers": layer_summary(frames),
        "notes": notes,
        "defects": defects,
    }


def memory_summary(frames):
    """For each field of MEMORY_FIELDS that a record of `frames` has: first, last, max, perMinute."""
    out = {}
    for key in MEMORY_FIELDS:
        points, clock = [], 0.0
        for r in frames:
            if is_number(r.get("seconds")):
                clock += r["seconds"]
            if is_number(r.get(key)):
                points.append((clock, r[key]))
        if not points:
            continue
        span = points[-1][0] - points[0][0]
        growth = (points[-1][1] - points[0][1]) * 60.0 / span if span >= 1.0 else None
        out[key] = {"first": points[0][1], "last": points[-1][1],
                    "max": max(v for _, v in points), "perMinute": growth}
    return out


def layer_summary(frames):
    """Totals of LAYER_COUNTS, the largest LAYER_PEAKS and the fallback reason counts over all
    records of `frames`; an empty object when no record has a layer field."""
    out, reasons = {}, {}
    for r in frames:
        for key in LAYER_COUNTS:
            if is_number(r.get(key)):
                out[key] = out.get(key, 0) + r[key]
        for key in LAYER_PEAKS:
            if is_number(r.get(key)):
                out[key] = max(out.get(key, r[key]), r[key])
        value = r.get(FALLBACK_REASONS)
        if isinstance(value, dict):
            for name, count in value.items():
                if is_number(count):
                    reasons[name] = reasons.get(name, 0) + count
    if reasons:
        out[FALLBACK_REASONS] = dict(sorted(reasons.items()))
    return out


def preferred_hz(record):
    value = record.get("preferredHz", OLD_PREFERRED_HZ)
    return value if is_number(value) else OLD_PREFERRED_HZ


def rate_summary(kept):
    """Over `kept`: ticks for each second, served frames for each second and served for each tick
    (served = bubblepopFrames + compositeSameFrames). Values are None when a sum is 0."""
    seconds = sum(r["seconds"] for r in kept if is_number(r.get("seconds")))
    ticks = sum(r["ticks"] for r in kept if is_number(r.get("ticks")))
    served = sum((r.get("bubblepopFrames") if is_number(r.get("bubblepopFrames")) else 0) +
                 (r.get("compositeSameFrames") if is_number(r.get("compositeSameFrames")) else 0)
                 for r in kept)
    return {"seconds": seconds, "ticks": ticks, "served": served,
            "ticksPerSecond": ticks / seconds if seconds else None,
            "servedPerSecond": served / seconds if seconds else None,
            "servedPerTick": served / ticks if ticks else None}


def step_summary(kept):
    """Over the kept records with timeSteps >= 2: seconds whose (timeStepMsMax - timeStepMsMin) is
    above UNEVEN_STEP_MS, their share, the largest spread, and the largest callbackLateMsMax."""
    sel = [r for r in kept if is_number(r.get("timeSteps")) and r["timeSteps"] >= 2
           and is_number(r.get("timeStepMsMin")) and is_number(r.get("timeStepMsMax"))]
    spreads = [r["timeStepMsMax"] - r["timeStepMsMin"] for r in sel]
    uneven = sum(1 for s in spreads if s > UNEVEN_STEP_MS)
    late = [r["callbackLateMsMax"] for r in kept if is_number(r.get("callbackLateMsMax"))]
    return {"seconds": len(sel), "uneven": uneven,
            "share": uneven / len(sel) if sel else None,
            "spreadMax": max(spreads) if spreads else None,
            "callbackLateMsMax": max(late) if late else None}


def frame_latency(record):
    value = record.get("frameLatency", OLD_FRAME_LATENCY)
    return value if is_number(value) else OLD_FRAME_LATENCY


def number_text(value):
    if isinstance(value, int):
        return str(value)
    return ("%.3f" % value).rstrip("0").rstrip(".")


def print_summary(name, summary):
    print("%s: %d records, %d kept (filter: %s)" % (name, summary["records"], summary["kept"],
                                                     summary["filter"]))
    if summary["fields"]:
        print("%-20s %12s %12s %12s %6s" % ("field", "median", "min", "max", "count"))
        for key, s in summary["fields"].items():
            print("%-20s %12s %12s %12s %6d" % (key, number_text(s["median"]), number_text(s["min"]),
                                               number_text(s["max"]), s["count"]))
    for key, counts in summary["states"].items():
        print("%s: %s" % (key, ", ".join("%s %d" % (v, n) for v, n in sorted(counts.items()))))
    for key, m in summary.get("memory", {}).items():
        print("%s: first %s, last %s, max %s, per minute %s" % (
            key, number_text(m["first"]), number_text(m["last"]), number_text(m["max"]),
            "none" if m["perMinute"] is None else number_text(m["perMinute"])))
    layers = summary.get("layers") or {}
    if layers:
        print("layers: %s" % ", ".join("%s %s" % (k, number_text(v))
                                       for k, v in layers.items() if k != FALLBACK_REASONS))
        if layers.get(FALLBACK_REASONS):
            print("fallbackReasons: %s" % ", ".join("%s %s" % (k, number_text(v))
                                                    for k, v in layers[FALLBACK_REASONS].items()))
    rate = summary.get("rate") or {}
    if rate.get("seconds"):
        cell = lambda v: "-" if v is None else number_text(round(v, 3))
        print("rate: preferredHz %s, ticks/s %s, served/s %s, served/tick %s (kept records, %s s)" % (
            "/".join(number_text(v) for v in summary.get("preferredHzs", [])) or "-",
            cell(rate["ticksPerSecond"]), cell(rate["servedPerSecond"]), cell(rate["servedPerTick"]),
            number_text(round(rate["seconds"], 3))))
    steps = summary.get("steps") or {}
    if steps.get("seconds"):
        print("steps: %d of %d seconds with (max - min) step above %s ms (share %s); largest (max - min)"
              " %s ms; callbackLateMsMax %s ms" % (
                  steps["uneven"], steps["seconds"], number_text(UNEVEN_STEP_MS),
                  number_text(round(steps["share"], 3)), number_text(steps["spreadMax"]),
                  "-" if steps["callbackLateMsMax"] is None else number_text(steps["callbackLateMsMax"])))
    if summary.get("frameClasses"):
        print("frameClass: %s" % ", ".join("%s %s" % (k, number_text(v))
                                           for k, v in summary["frameClasses"].items()))
    for line in summary["notes"] + summary["defects"]:
        print(line)
    print("%s (medians of %d records after the first %s s)" % (
        summary["limit"], summary["limitRecords"], number_text(SETTLE_SECONDS)))
    start = summary.get("start")
    if start:
        parts = ", ".join("%s %s" % (k, "-" if start.get(k) is None else number_text(start[k]))
                          for k in START_PHASES if k in start)
        print("start: %s; total %s ms from %s%s" % (
            parts, "-" if start.get("totalMs") is None else number_text(start["totalMs"]),
            start.get("totalFrom", "-"),
            "; missing %s" % ", ".join(start["missing"]) if start.get("missing") else ""))
        render = start.get("firstRender")
        if isinstance(render, dict):
            print("start: first render %s" % ", ".join("%s %s" % (k, number_text(v))
                                                       for k, v in render.items() if is_number(v)))
    for line in summary["idle"]:
        print(json.dumps(line, separators=(",", ":")))


def compare(a, b):
    """For each numeric field of either summary: median of a, median of b, and b / a."""
    rows = {}
    keys = list(a["fields"]) + [k for k in b["fields"] if k not in a["fields"]]
    for key in keys:
        ma = a["fields"].get(key, {}).get("median")
        mb = b["fields"].get(key, {}).get("median")
        ratio = mb / ma if is_number(ma) and is_number(mb) and ma != 0 else None
        rows[key] = {"median": ma, "otherMedian": mb, "ratio": ratio}
    return rows


def scale_warning(a, b):
    """A warning when the kept records of the two files have more than one scale, more than one
    shaderTest, more than one gpuLoop value, more than one frameLatency or more than one
    preferredHz, else None."""
    lines = []
    if len(set(a["scales"]) | set(b["scales"])) > 1:
        lines.append("warning: the records differ in scale: %s against %s" % (
            "/".join(number_text(x) for x in a["scales"]) or "none",
            "/".join(number_text(x) for x in b["scales"]) or "none"))
    tests_a, tests_b = a.get("shaderTests", []), b.get("shaderTests", [])
    if len(set(tests_a) | set(tests_b)) > 1:
        lines.append("warning: the records differ in shaderTest: %s against %s" % (
            "/".join(tests_a) or "-", "/".join(tests_b) or "-"))
    loops_a, loops_b = a.get("gpuLoops", []), b.get("gpuLoops", [])
    if len(set(loops_a) | set(loops_b)) > 1:
        text = lambda values: "/".join("true" if v else "false" for v in values) or "-"
        lines.append("warning: the records differ in gpuLoop: %s against %s; a GPU loop run is "
                     "not a frame rate of the product" % (text(loops_a), text(loops_b)))
    lat_a = a.get("frameLatencies", [OLD_FRAME_LATENCY])
    lat_b = b.get("frameLatencies", [OLD_FRAME_LATENCY])
    if len(set(lat_a) | set(lat_b)) > 1:
        text = lambda values: "/".join(number_text(v) for v in values) or "-"
        lines.append("warning: the records differ in frameLatency: %s against %s" % (
            text(lat_a), text(lat_b)))
    hz_a = a.get("preferredHzs", [OLD_PREFERRED_HZ])
    hz_b = b.get("preferredHzs", [OLD_PREFERRED_HZ])
    if len(set(hz_a) | set(hz_b)) > 1:
        text = lambda values: "/".join(number_text(v) for v in values) or "-"
        lines.append("warning: the records differ in preferredHz: %s against %s; compare served/tick,"
                     " not fps" % (text(hz_a), text(hz_b)))
    return "\n".join(lines) or None


def print_compare(rows):
    print("%-20s %12s %12s %8s" % ("field", "median", "other", "ratio"))
    for key, r in rows.items():
        cell = lambda v: "-" if v is None else number_text(v)
        ratio = "-" if r["ratio"] is None else "%.3f" % r["ratio"]
        print("%-20s %12s %12s %8s" % (key, cell(r["median"]), cell(r["otherMedian"]), ratio))


def load(path, min_frames):
    try:
        with open(path, encoding="utf-8", errors="replace") as handle:
            text = handle.read()
    except OSError as error:
        print("frame-record: %s" % error, file=sys.stderr)
        sys.exit(2)
    frames, kept, idle = read_log(text, min_frames)
    if not frames:
        print("frame-record: %s has no bubblepopFrames record" % path, file=sys.stderr)
        sys.exit(1)
    return summarise(frames, kept, idle, min_frames)


def main(argv=None):
    parser = argparse.ArgumentParser(description="Summarise the BubblePopView frame record.")
    parser.add_argument("file")
    parser.add_argument("--compare", metavar="OTHER")
    parser.add_argument("--min-frames", type=int, default=3)
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args(argv)
    summary = load(args.file, args.min_frames)
    other = load(args.compare, args.min_frames) if args.compare else None
    defects = summary["defects"] + (other["defects"] if other else [])
    warning = scale_warning(summary, other) if other else None
    if args.json:
        out = {"file": args.file, "summary": summary}
        if other is not None:
            out["other"] = {"file": args.compare, "summary": other}
            out["compare"] = compare(summary, other)
            out["warning"] = warning
        print(json.dumps(out, indent=1))
    else:
        print_summary(args.file, summary)
        if other is not None:
            print()
            print_summary(args.compare, other)
            print()
            if warning:
                print(warning)
            print_compare(compare(summary, other))
    for line in defects:
        print("frame-record: data defect: %s" % line, file=sys.stderr)
    return 1 if defects else 0


if __name__ == "__main__":
    sys.exit(main())

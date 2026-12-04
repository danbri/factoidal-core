#!/usr/bin/env python3
"""Linux test of `tools/ios/replay-frame-loop.py --layer-count` (engine op `layerCount`, stage 0 of
docs/designissues/2026-12-03-gpu-compositor-layers.md; https://github.com/danbri/factoidal-core/issues/1383).

No Xcode, no GPU. Part 1 checks the summary function on hand-made frame lines. Part 2 runs the
replay with the phone host rule on `tools/ios/fixtures/css-finite-animation.html` against the
engine library and checks the counts that the fixture fixes: three layers in every frame (the
`rect` and the `g` whose `transform` animates, the `circle` whose CSS `opacity` animates, and no
other element), no new layout after the first frame except at a change of zoom unit (the host's
scale rule, `--animation-scale` 2, draws the motion at zoom unit 200 and the rest at 300), no
pass-through, no isolation group, no clip that is not axis-aligned, the `circle`'s
`opacity` as a paint slot (an SVG element: `WebPaint.fadeTag`), and no fallback for a value that is
not a slot. Until 2026-12-04 that `opacity` was in the layout key, and the frames of its fade fell
back with "non-slot value changed".

Usage: python3 tools/ios/test_layer_count.py [--lib LIB]
LIB defaults to labs/demos/foafnaut/.build/web-render/engines/libweb-render.so. Without the library,
part 2 is NOT RUN and the exit code is 2. Prints "N pass, M fail (out of T)"; exit 1 on a failure.

The check "no new layout after the first frame except at a change of zoom unit" was an expected
failure of https://github.com/danbri/factoidal-core/issues/1391 ("no new layout after the first
frame") until 2026-12-04. Its 2 new layouts were the two changes of zoom unit of the scale rule, on
every library; the check now allows those, and the mark is removed.
"""
import argparse
import importlib.util
import json
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
REPLAY = os.path.join(HERE, "replay-frame-loop.py")
FIXTURE = os.path.join(HERE, "fixtures", "css-finite-animation.html")
DEFAULT_LIB = os.path.join(ROOT, "labs", "demos", "foafnaut", ".build", "web-render", "engines", "libweb-render.so")
RESULTS = []


def check(name, ok, detail=""):
    ok = bool(ok)
    RESULTS.append(ok)
    print(("PASS " if ok else "FAIL ") + name + ("" if ok else "  " + str(detail)))


def load_replay():
    spec = importlib.util.spec_from_file_location("replay_frame_loop", REPLAY)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def line(frame, time, fallback=(), new=0, ops=3, nbytes=1000, layers=2):
    scale = {"bytes": nbytes, "rootBytes": 10, "largestDimension": 40, "aboveCap": 0, "new": new,
             "newPixels": new * 100}
    return {"frame": frame, "animationTime": time, "layerCountMs": 1.0, "serial": 1, "newLayout": False,
            "layers": layers, "passThroughs": 0, "slices": 3, "maxDepth": 1, "isolations": 0,
            "clipsAxisAligned": 1, "clipsGeneral": 0, "topLayers": 2, "topLayersUnderClip": 2,
            "notSlots": 0, "notSlotsByProperty": {}, "animatedOpacityLayers": 0, "ops": ops,
            "fallback": list(fallback), "scale3": dict(scale), "scale2": dict(scale, bytes=nbytes // 2)}


def part1():
    replay = load_replay()
    lines = [line(0, 0, new=3), line(1, 16), line(2, 32, fallback=["non-slot value changed"], ops=5),
             line(3, 48, fallback=["non-slot value changed", "isolation group needed"], nbytes=3000),
             line(4, 1000, ops=1)]
    s = replay.layer_summary(lines)
    check("summary frames", s["frames"] == 5, s)
    check("summary frames with new rasters", s["framesCompositeWithNewRasters"] == 1, s)
    check("summary frames with no new raster", s["framesCompositeNoNewRaster"] == 2, s)
    check("summary fallback frames", s["fallbackFrames"] == 2, s)
    check("summary fallback by reason",
          s["fallbackFramesByReason"] == {"non-slot value changed": 2, "isolation group needed": 1}, s)
    check("summary peak bytes", s["peakTextureBytes"] == {"3": 3000, "2": 1500}, s)
    check("summary ops", s["compositeOps"] == {"min": 1, "median": 3, "max": 5}, s)
    check("summary pixels each second", s["rasterPixelsPerSecond"]["3"] == 300, s)
    check("empty summary", replay.layer_summary([]) == {})


def part2(lib):
    with tempfile.TemporaryDirectory() as tmp:
        summary_path = os.path.join(tmp, "summary.json")
        proc = subprocess.run(
            [sys.executable, REPLAY, "--lib", lib, "--html", FIXTURE, "--frames", "150", "--step", "16",
             "--points", "402x778", "--host-rule", "phone", "--layer-count", "--layer-summary", summary_path],
            capture_output=True, text=True, timeout=600)
        check("replay exit code 0", proc.returncode == 0, proc.stderr[-2000:])
        counts = [json.loads(x)["layerCount"] for x in proc.stdout.splitlines() if x.startswith('{"layerCount"')]
        check("one count for each render call", len(counts) > 10, len(counts))
        if not counts or not os.path.exists(summary_path):
            return
        s = json.load(open(summary_path))
        # three layers from the first frame: the circle's fade runs from 0 ms, and its `opacity` is a
        # paint slot in a frame whose values come from the request too (`WebDocument.requestSlots`).
        # Until 2026-12-04 the first frame kept that `opacity` as text, had two layers, and the frame
        # at 16 ms laid the page out again with the third.
        check("layers: the slide rect, the late g and the fading circle, and no other element",
              s["layers"] == {"min": 3, "max": 3}, s["layers"])
        # the zoom unit of each render call, from the frame line with the count's `frame`
        zoom_of = {}
        for x in proc.stdout.splitlines():
            if x.startswith('{"frame"'):
                f = json.loads(x)
                zoom_of[f.get("frame")] = f.get("zoomUnit")
        zooms = [zoom_of.get(c.get("frame")) for c in counts]
        new_layouts = [i for i, c in enumerate(counts) if i > 0 and c.get("newLayout")]
        zoom_changes = [i for i in range(1, len(zooms)) if zooms[i] != zooms[i - 1]]
        check("no new layout after the first frame except at a change of zoom unit",
              None not in zooms and new_layouts == zoom_changes,
              {"newLayouts": new_layouts, "zoomChanges": zoom_changes, "framesWithNewLayout": s["framesWithNewLayout"]})
        check("no pass-through", s["passThroughs"]["max"] == 0, s["passThroughs"])
        check("no isolation group", s["isolationsMax"] == 0, s)
        check("no clip that is not axis-aligned", s["clipsGeneralMax"] == 0, s)
        # the circle's CSS `opacity` is a paint slot (`WebPaint.fadeTag`; until the opacity slot,
        # 2026-12-04, it was in the layout key and each frame of the fade fell back)
        check("the opacity animation is a slot", s["notSlotsByPropertyLast"].get("opacity", 0) == 0, s)
        check("one layer with an animated opacity (the circle)", s["animatedOpacityLayersMax"] == 1, s)
        reasons = s["fallbackFramesByReason"]
        check("no fallback for a value that is not a slot", reasons.get("non-slot value changed", 0) == 0, reasons)
        # the root raster at scale 3 is above the 16 MB cap in some frames: section 6, decision 4 of
        # docs/designissues/2026-12-03-gpu-compositor-layers.md (stage 1)
        check("fallback only for a raster above the cap", set(reasons) <= {"raster above the cap"}, reasons)
        check("fallback frames at most the frames above the cap at scale 3",
              s["fallbackFrames"] <= s["framesAboveCap"]["3"], (s["fallbackFrames"], s["framesAboveCap"]))
        check("frames that composite after the fade", s["framesCompositeNoNewRaster"] > 0, s)
        check("texture bytes at scale 3 below 64 MB", 0 < s["peakTextureBytes"]["3"] < 64 * 1024 * 1024, s)
        check("scale 2 bytes below scale 3 bytes", s["peakTextureBytes"]["2"] < s["peakTextureBytes"]["3"], s)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lib", default=DEFAULT_LIB)
    args = ap.parse_args()
    part1()
    ran = os.path.exists(args.lib)
    if ran:
        part2(args.lib)
    else:
        print(f"NOT RUN part 2: no engine library at {args.lib} (build-web-render.sh --native)")
    fails = RESULTS.count(False)
    print(f"{RESULTS.count(True)} pass, {fails} fail (out of {len(RESULTS)})")
    if fails:
        return 1
    return 0 if ran else 2


if __name__ == "__main__":
    sys.exit(main())

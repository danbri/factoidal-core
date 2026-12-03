#!/usr/bin/env python3
"""Unit tests of tools/ios/layer-rules.py on a small hand-made layer dump. No engine is needed.

The dump: a 100 x 100 px frame; the root (layer 0, identity, bounds 0..100); a layer that slides
right by 10 px each frame (bounds 0..20, translation x = 10 f); a layer that is far outside the
viewport (no op); 4 frames."""
import importlib.util
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("layer_rules", os.path.join(HERE, "layer-rules.py"))
rules = importlib.util.module_from_spec(spec)
spec.loader.exec_module(rules)

RESULTS = []


def check(name, ok, detail=""):
    RESULTS.append(bool(ok))
    print(("PASS " if ok else "FAIL ") + name + ("" if ok else f"  {detail}"))


def frame(f, serial=1, hash_="h"):
    layers = [{"name": "root"}, {"name": "slide"}, {"name": "far"}]
    ops = [
        {"layer": 0, "start": 0, "count": 1, "matrix": [1, 0, 0, 1, 0, 0], "bounds": [0, 0, 100, 100],
         "clip": [0, 0, 100, 100]},
        {"layer": 1, "start": 1, "count": 1, "matrix": [1, 0, 0, 1, 10 * f, 0], "bounds": [0, 0, 20, 20],
         "clip": [0, 0, 100, 100]},
        {"layer": 2, "start": 2, "count": 1, "matrix": [1, 0, 0, 1, 500, 0], "bounds": [0, 0, 20, 20],
         "clip": [0, 0, 100, 100]},
    ]
    return {"frame": f, "width": 100, "height": 100, "serial": serial, "notSlotHash": hash_,
            "layers": layers, "ops": ops}


def main():
    frames = [frame(f) for f in range(4)]
    s = rules.simulate(frames, "R1+R2", margin=64, ratio=2, window=(0, 3), device=1.0)
    check("R1+R2: the root raster is the viewport at scale 1; the slide's grid region is cut to its bounds",
          s["peakFrameBytes"] == 100 * 100 * 4 + 20 * 20 * 4, s)
    check("R1+R2: the far layer gives no raster", s["keysAboveCap"] == 0 and s["largestDimension"] == 100, s)
    check("R1+R2 margin 64: new rasters only in frame 0 (2)", s["newWhy"] == {"none held": 2}, s)
    check("R1+R2: no fallback", s["fallbackFrames"] == 0, s)

    s0 = rules.simulate(frames, "R1+R2", margin=0, ratio=2, window=(0, 3), device=1.0)
    check("R1+R2 margin 0: the slide still fits its 64 px grid region", s0["newWhy"] == {"none held": 2}, s0)

    # a strip 400 px wide that slides left by 40 px each frame: needed window [40 f, 100 + 40 f]
    big = [dict(frame(f), ops=[dict(frame(f)["ops"][1], bounds=[0, 0, 400, 20],
                                    matrix=[1, 0, 0, 1, -40 * f, 0])]) for f in range(4)]
    sb = rules.simulate(big, "R1+R2", margin=0, ratio=2, window=(0, 3), device=1.0)
    check("R1+R2 margin 0 on a sliding strip: region misses at frames 1 and 3",
          sb["newWhy"] == {"none held": 1, "region": 2}, sb)
    sm = rules.simulate(big, "R1+R2", margin=64, ratio=2, window=(0, 3), device=1.0)
    check("R1+R2 margin 64 on a sliding strip: one region miss (frame 3)",
          sm["newWhy"] == {"none held": 1, "region": 1}, sm)

    changed = [frame(0, 1, "a"), frame(1, 2, "b"), frame(2, 3, "c"), frame(3, 4, "d")]
    sc = rules.simulate(changed, "R1+R2", margin=64, ratio=2, window=(0, 3), device=1.0)
    check("a new serial each frame: new rasters for both keys", sc["newWhy"].get("new serial") == 6, sc)
    check("non-slot change: fallback in frames 1 to 3", sc["fallbackFrames"] == 3, sc)
    s3 = rules.simulate(changed, "R1+R2+R3", margin=64, ratio=2, window=(0, 3), device=1.0)
    check("R3: unchanged bounds keep the rasters", s3["newWhy"] == {"none held": 2}, s3)
    check("R3: no fallback for the opacity values", s3["fallbackFrames"] == 0, s3)

    sbase = rules.simulate(frames, "base", ratio=2, window=(0, 3), device=3.0)
    check("base: the root at scale step 1.5 (smallest 3 x 2^k at or above 1)",
          sbase["largestDimension"] == 150, sbase)

    zoom = [dict(frame(f), ops=[dict(frame(f)["ops"][1], matrix=[1 + f, 0, 0, 1 + f, 0, 0])]) for f in range(4)]
    sz = rules.simulate(zoom, "R1+R2", margin=0, ratio=2, window=(0, 3), device=1.0)
    check("zoom 1 to 4 with steps of 2: the scale band gives new rasters at 3 (step 4)",
          sz["newWhy"].get("scale", 0) >= 1, sz)
    check("rules parse", rules.parse_rules("R1+R3") == {"R1": True, "R2": False, "R3": True})

    fails = RESULTS.count(False)
    print(f"{RESULTS.count(True)} pass, {fails} fail (out of {len(RESULTS)})")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""Linux test of raster reuse across a new layout serial (stage 1 of
docs/designissues/2026-12-03-gpu-compositor-layers.md, section 8.2;
https://github.com/danbri/factoidal-core/issues/1383).

Runs `replay-frame-loop.py --composite` on `fixtures/layers-content-key.html` against the engine
library. The circle's opacity changes from 1 to 0.99 at about 1.2 s; that changes the root layer's
sub-scene and the layout serial. Checks:
- no fallback frame (a new layout is a composite frame);
- in the first frames after the change, at least one raster is made (the root's sub-scene bytes
  differ, so its raster is not used again), and fewer rasters than ops (the sliding layer's
  raster is used again);
- the composed picture agrees with the plain picture before and after the change (CPU reference,
  tolerance of record section 4: no channel difference above 64, at most 1% above 8).

Usage: python3 tools/ios/test_layers_content_key.py [--lib LIB]
Without the library the test is NOT RUN and the exit code is 2. Prints "N pass, M fail (out of T)".
"""
import argparse
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
REPLAY = os.path.join(HERE, "replay-frame-loop.py")
FIXTURE = os.path.join(HERE, "fixtures", "layers-content-key.html")
DEFAULT_LIB = os.path.join(ROOT, "labs", "demos", "foafnaut", ".build", "web-render", "engines", "libweb-render.so")
RESULTS = []


def check(name, ok, detail=""):
    ok = bool(ok)
    RESULTS.append(ok)
    print(("PASS " if ok else "FAIL ") + name + ("" if ok else "  " + str(detail)))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lib", default=DEFAULT_LIB)
    args = ap.parse_args()
    if not os.path.exists(args.lib):
        print(f"NOT RUN: no engine library at {args.lib}")
        return 2
    cmd = [sys.executable, REPLAY, "--lib", args.lib, "--html", FIXTURE, "--points", "400x300", "--scale", "2",
           "--step", "16", "--frames", "120", "--compositor", "yes", "--composite",
           "--composite-check-at", "600", "1300", "1600"]
    run = subprocess.run(cmd, capture_output=True, text=True, timeout=1200)
    check("replay exit code 0", run.returncode == 0, run.stderr[-400:])
    frames = [json.loads(x)["composite"] for x in run.stdout.splitlines() if x.startswith('{"composite"')]
    check("frames", len(frames) == 120, len(frames))
    fallback = [f for f in frames if f["kind"] == "fallback"]
    check("no fallback frame", not fallback, fallback[:3])
    after = [f for f in frames if 1150 <= f["animationTime"] <= 1300 and f.get("rasters", 0) > 0]
    check("a raster is made after the content change", after, [(f["animationTime"], f.get("rasters")) for f in frames if 1100 <= f["animationTime"] <= 1350])
    check("the sliding layer's raster is used again", after and all(f["rasters"] < f["ops"] for f in after),
          [(f["animationTime"], f.get("rasters"), f.get("ops")) for f in after])
    summary = None
    for x in run.stderr.splitlines():
        if x.startswith("composite: "):
            summary = json.loads(x[len("composite: "):])
    checks = (summary or {}).get("checks") or []
    check("three picture checks", len(checks) == 3, checks)
    for c in checks:
        # tolerance of record section 4: no channel above 64/255, at most 1% above 8/255 (here
        # of all pixels, not of edge pixels only)
        check(f"picture at {c.get('animationTime')} ms: inside the tolerance",
              c.get("above64", 1) == 0 and c.get("fractionAbove8", 1) <= 0.01 and not c.get("missingRasters"), c)
    passed = sum(RESULTS)
    print(f"{passed} pass, {len(RESULTS) - passed} fail (out of {len(RESULTS)})")
    return 0 if passed == len(RESULTS) else 1


if __name__ == "__main__":
    sys.exit(main())

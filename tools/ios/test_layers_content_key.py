#!/usr/bin/env python3
"""Linux test of raster reuse across a new layout serial (stage 1 of
docs/designissues/2026-12-03-gpu-compositor-layers.md, section 8.2;
https://github.com/danbri/factoidal-core/issues/1383).

Runs `replay-frame-loop.py --composite` on `fixtures/layers-content-key.html` against the engine
library (in a child process of this file, `--child`, which also prints each composite answer's op
opacities, op word 8). The first circle's fill (not a paint slot) changes from #7a4fc2 to #7a4fc3
at about 1.2 s; that changes the root layer's sub-scene and the layout serial. The second circle's
opacity is animated, a slot (e1958773b): its layer starts at 1.4 s and its value changes from 1 to
0.99 at about 1.8 s. Checks:
- no fallback frame (a new layout is a composite frame);
- in the first frames after the fill change, at least one raster is made (the root's sub-scene
  bytes differ, so its raster is not used again), and fewer rasters than ops (the sliding layer's
  raster is used again);
- the opacity change makes no raster, and op word 8 of one op changes from 1 to 0.99
  (https://github.com/danbri/factoidal-core/issues/1405: until 2026-12-04 the fixture changed an
  animated opacity and asked for a raster, which the opacity slot of e1958773b no longer makes);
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


def child(lib):
    """The replay, with `render_raw` wrapped: one `{"opacities": [...]}` line (op word 8 of each op)
    before the `{"composite": ...}` line of each composite answer."""
    import importlib.util
    import struct
    spec = importlib.util.spec_from_file_location("replay_frame_loop", REPLAY)
    m = importlib.util.module_from_spec(spec)
    sys.argv = [REPLAY]
    spec.loader.exec_module(m)
    orig = m.render_raw

    def wrapped(lib_, session, html, request, w, h):
        header, sections, ms = orig(lib_, session, html, request, w, h)
        if request.get("compositeLayers") and not request.get("cpu"):
            if header.get("compositeAbi") == "lean-composite-v1":
                sec = sections[header["compositeSection"]]
                ops = [round(struct.unpack_from("<f", sec, 64 * i + 32)[0], 6) for i in range(header["compositeOps"])]
            else:
                ops = []
            print(json.dumps({"opacities": ops}), flush=True)
        return header, sections, ms

    m.render_raw = wrapped
    sys.argv = [REPLAY, "--lib", lib, "--html", FIXTURE, "--points", "400x300", "--scale", "2",
                "--step", "16", "--frames", "120", "--compositor", "yes", "--composite",
                "--composite-check-at", "600", "1300", "1600"]
    return m.main()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lib", default=DEFAULT_LIB)
    ap.add_argument("--child", action="store_true", help=argparse.SUPPRESS)
    args = ap.parse_args()
    if args.child:
        return child(args.lib)
    if not os.path.exists(args.lib):
        print(f"NOT RUN: no engine library at {args.lib}")
        return 2
    cmd = [sys.executable, os.path.abspath(__file__), "--child", "--lib", args.lib]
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
    opac = [json.loads(x)["opacities"] for x in run.stdout.splitlines() if x.startswith('{"opacities"')]
    pairs = list(zip(opac, frames))
    turned = [i for i in range(1, len(pairs))
              if len(pairs[i][0]) == len(pairs[i - 1][0]) and 1750 <= pairs[i][1]["animationTime"] <= 1904
              and any(a == 1.0 and abs(b - 0.99) < 1e-6 for a, b in zip(pairs[i - 1][0], pairs[i][0]))]
    check("the opacity change is in op word 8", turned,
          [(f["animationTime"], o) for o, f in pairs if 1750 <= f["animationTime"] <= 1904][:6])
    check("the opacity change makes no raster", turned and all(pairs[i][1].get("rasters", 1) == 0 for i in turned),
          [(pairs[i][1]["animationTime"], pairs[i][1].get("rasters")) for i in turned])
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

#!/usr/bin/env python3
"""Linux test: the engine releases the rasters of a layer whose effective opacity is 0 (item 1 of
section 13.7 and section 13.8 of docs/designissues/2026-12-03-gpu-compositor-layers.md;
https://github.com/danbri/factoidal-core/issues/1383).

Fixture `fixtures/layers-hidden-release.html`: one layer under the root, the group `.fade`, at
opacity 1, then 0 from 0.6 s to 1.4 s, then 1. Checks:
- the host cache model of `perf/raster-seconds.py` (which follows `release`) holds a raster of the
  group at 0.5 s, and holds none from 0.7 s to 1.35 s (fails with record section 10 rule 4, which
  kept it);
- held bytes in the hidden window are below held bytes at 0.5 s;
- after 1.4 s a raster of the group is made again;
- the composed picture agrees with the plain picture at 0.4 s, 1.0 s and 1.7 s
  (`replay-frame-loop.py --composite-check-at`; tolerance of record section 4: no channel
  difference above 64, at most 1% of pixels above 8).

Usage: python3 tools/ios/test_layers_hidden_release.py [--lib LIB]
Without the library the test is NOT RUN and the exit code is 2. Prints "N pass, M fail (out of T)".
"""
import argparse
import json
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
REPLAY = os.path.join(HERE, "replay-frame-loop.py")
SECONDS = os.path.join(HERE, "perf", "raster-seconds.py")
FIXTURE = os.path.join(HERE, "fixtures", "layers-hidden-release.html")
DEFAULT_LIB = os.path.join(ROOT, "labs", "demos", "foafnaut", ".build", "web-render", "engines", "libweb-render.so")
RESULTS = []


def check(name, ok, detail=""):
    ok = bool(ok)
    RESULTS.append(ok)
    print(("PASS " if ok else "FAIL ") + name + ("" if ok else "  " + str(detail)))


def held_at(lines, ms):
    """The last frame line at or before `ms` (raster-seconds writes a line only when a frame
    makes or drops a raster, so the held set stays the same until the next line)."""
    last = None
    for x in lines:
        if x["ms"] <= ms:
            last = x
    return last


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lib", default=DEFAULT_LIB)
    args = ap.parse_args()
    if not os.path.exists(args.lib):
        print(f"NOT RUN: no engine library at {args.lib}")
        return 2
    with tempfile.TemporaryDirectory() as tmp:
        frames_path = os.path.join(tmp, "frames.jsonl")
        run = subprocess.run([sys.executable, SECONDS, "--lib", args.lib, "--html", FIXTURE, "--points", "400x300",
                              "--scale", "2", "--seconds", "2", "--names", "--in-flight", "1",
                              "--frames-out", frames_path], capture_output=True, text=True, timeout=1200)
        check("raster-seconds exit code 0", run.returncode == 0, run.stderr[-400:])
        lines = [json.loads(x) for x in open(frames_path)] if os.path.exists(frames_path) else []
    layer_of, bytes_of = {}, {}
    for x in lines:
        for r in x["rasters"]:
            layer_of[r["id"]] = r.get("layer", "?").lstrip("\x01")
            bytes_of[r["id"]] = r["px"] * 4
    group = lambda ids: [i for i in ids if layer_of.get(i, "?") not in ("", "?")]
    before = held_at(lines, 500)
    check("a raster of the group is held at 0.5 s", before and group(before["heldIds"]), before)
    hidden = [held_at(lines, t) for t in range(700, 1351, 50)]
    check("no raster of the group is held from 0.7 s to 1.35 s",
          all(h and not group(h["heldIds"]) for h in hidden),
          [(h["ms"], group(h["heldIds"])) for h in hidden if h])
    check("held bytes while hidden are below held bytes at 0.5 s",
          before and all(h and h["heldBytes"] < before["heldBytes"] for h in hidden),
          [(h["ms"], h["heldBytes"]) for h in hidden if h] + [before and before["heldBytes"]])
    again = [x for x in lines if 1400 <= x["ms"] <= 1600 and group([r["id"] for r in x["rasters"]])]
    check("a raster of the group is made again after 1.4 s", again,
          [(x["ms"], [(r["id"], layer_of.get(r["id"])) for r in x["rasters"]]) for x in lines if x["ms"] >= 1300])
    cmd = [sys.executable, REPLAY, "--lib", args.lib, "--html", FIXTURE, "--points", "400x300", "--scale", "2",
           "--step", "16", "--frames", "120", "--compositor", "yes", "--composite",
           "--composite-check-at", "400", "1000", "1700"]
    run = subprocess.run(cmd, capture_output=True, text=True, timeout=1200)
    check("replay exit code 0", run.returncode == 0, run.stderr[-400:])
    summary = None
    for x in run.stderr.splitlines():
        if x.startswith("composite: "):
            summary = json.loads(x[len("composite: "):])
    checks = (summary or {}).get("checks") or []
    check("three picture checks", len(checks) == 3, checks)
    for c in checks:
        check(f"picture at {c.get('animationTime')} ms: inside the tolerance",
              c.get("above64", 1) == 0 and c.get("fractionAbove8", 1) <= 0.01 and not c.get("missingRasters"), c)
    passed = sum(RESULTS)
    print(f"{passed} pass, {len(RESULTS) - passed} fail (out of {len(RESULTS)})")
    return 0 if passed == len(RESULTS) else 1


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""Instructions of each frame of a scroll replay whose host keeps page bands
(`tools/ios/replay-frame-loop.py --keep-bands`, the plan of `L4Factoidal.FrameCost.ScrollPlan`).

callgrind counts each engine render call (`web_document_compile_bin`, one dump per call); a frame
that shows a held band makes no engine call and counts 0 engine instructions. Prints one JSON line:
engine calls, instructions of each call with its frame and kind (render, ask ahead, urgent), the
frames with no call, wait frames, and the largest instructions of a frame that makes no band.
Run one at a time (each run writes its own callgrind directory, but two valgrind runs share the
machine and the counts do not depend on the load).

usage: keep-bands-cost.py --lib LIB --out DIR --html PAGE --plan-lean-path PATH
                          [--scale 3] [--frames 60] (--scroll-step PX | --scroll-deltas PX,...)
                          [--points 402x778] [--band-frames 2] [--band-budget-mb 64]
Record: section 12 of docs/designissues/2026-12-03-gpu-compositor-layers.md (issue 1393)."""
import argparse
import glob
import json
import os
import subprocess
import sys

ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
ap.add_argument("--lib", required=True)
ap.add_argument("--out", required=True)
ap.add_argument("--html", required=True)
ap.add_argument("--plan-lean-path", required=True)
ap.add_argument("--scale", default="3")
ap.add_argument("--frames", default="60")
ap.add_argument("--points", default="402x778")
ap.add_argument("--scroll-step")
ap.add_argument("--scroll-deltas")
ap.add_argument("--band-frames", default="2")
ap.add_argument("--band-budget-mb", default="64")
args = ap.parse_args()
if (args.scroll_step is None) == (args.scroll_deltas is None):
    ap.error("give one of --scroll-step and --scroll-deltas")
root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
out = os.path.abspath(args.out)
os.makedirs(out, exist_ok=True)
for f in glob.glob(out + "/callgrind.out*"):
    os.remove(f)
cmd = ["python3", os.path.join(root, "tools/ios/replay-frame-loop.py"), "--lib", os.path.abspath(args.lib),
       "--html", os.path.abspath(args.html), "--points", args.points, "--scale", args.scale, "--step", "16",
       "--frames", args.frames, "--layers-band", "--keep-bands", "--plan-lean-path", args.plan_lean_path,
       "--band-frames", args.band_frames, "--band-budget-mb", args.band_budget_mb]
cmd += ["--scroll-step", args.scroll_step] if args.scroll_step else ["--scroll-deltas", args.scroll_deltas]
vg = ["valgrind", "--tool=callgrind", "--collect-atstart=no", "--toggle-collect=web_document_compile_bin",
      "--dump-after=web_document_compile_bin", "--callgrind-out-file=" + out + "/callgrind.out"]
with open(out + "/run.jsonl", "w") as o, open(out + "/run.err", "w") as e:
    rc = subprocess.run(vg + cmd, stdout=o, stderr=e, cwd=out).returncode
counts = []
k = 1
while os.path.exists(f"{out}/callgrind.out.{k}"):
    for line in open(f"{out}/callgrind.out.{k}"):
        if line.startswith("summary:"):
            counts.append(int(line.split()[1]))
            break
    k += 1
frames = [json.loads(line) for line in open(out + "/run.jsonl") if line.startswith('{"frame"')]
calls = [f for f in frames if f["engineCall"]]
if rc != 0 or len(calls) != len(counts):
    print(json.dumps({"rc": rc, "engineCalls": len(calls), "dumps": len(counts),
                      "error": "the dumps do not match the engine calls"}))
    sys.exit(1)
per = []
for f, n in zip(calls, counts):
    kind = "render" if f["display"] == "render" else ("urgent" if f.get("urgent") else "ahead")
    per.append({"frame": f["frame"], "kind": kind, "askScroll": f.get("askScroll"), "instructions": n})
print(json.dumps({"page": os.path.basename(args.html), "scale": args.scale,
                  "scroll": args.scroll_step or "deltas", "frames": len(frames), "engineCalls": len(calls),
                  "framesWithNoCall": len(frames) - len(calls),
                  "waitFrames": sum(1 for f in frames if f["display"] == "wait"),
                  "mostRowsBehind": max((f["behind"] for f in frames), default=0),
                  "peakBandBytes": max((f["heldBytes"] for f in frames), default=0),
                  "calls": per}))

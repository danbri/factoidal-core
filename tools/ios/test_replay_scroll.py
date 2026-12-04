#!/usr/bin/env python3
"""Linux test of `tools/ios/replay-frame-loop.py --scroll-step` against the native engine library.
No Xcode.

Usage (after `labs/demos/foafnaut/build-web-render.sh --native`):

    python3 tools/ios/test_replay_scroll.py --lib labs/demos/foafnaut/.build/web-render/engines/libweb-render.so

1. `--scroll-step 8` at scale 2 on `tools/ios/fixtures/long-text.html`, 6 frames, a render in each
   tick: frame k sends `shell.scroll` k x 8 x 2 rows with `nativeScroll`, and the answer's
   `scrollPosition` is that value for k from 1 (the page is taller than the scroll). Only the first
   frame lays out (`--stats`); every frame has `answerBytes` above 0.
2. The same with `--layers-band` (`layers:true`): exit 0, no frame lays out after the first, and
   every frame has `answerBytes` above 0.
3. With `--plan-lean-path` (the LEAN_PATH of a `lean -o` of `L4Factoidal.FrameCost.ScrollPlan`):
   `--keep-bands` at scale 3, scroll step 40, 30 frames: the host follows `ScrollPlan.plan`; frame 0
   is a render, no frame waits, and fewer than a third of the frames make an engine call.
4. Expected failure, https://github.com/danbri/factoidal-core/issues/1394 (position: fixed boxes
   scroll with the page): on `fixtures/long-text-fixed.html` the plain CPU frame at scroll 3000
   still shows the fixed red bar. The suite fails when the case passes, so the flip is not lost.
Prints "N pass, M fail (out of T)" and exits 1 on a failure.
"""
import argparse
import importlib.util
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPLAY = os.path.join(HERE, "replay-frame-loop.py")
PAGE = os.path.join(HERE, "fixtures", "long-text.html")
FIXED_PAGE = os.path.join(HERE, "fixtures", "long-text-fixed.html")
RESULTS = []


def check(name, ok, detail=""):
    ok = bool(ok)
    RESULTS.append(ok)
    print(("PASS " if ok else "FAIL ") + name + ("" if ok else "  " + detail))


def run(lib, *extra):
    r = subprocess.run([sys.executable, REPLAY, "--lib", lib, "--html", PAGE, "--points", "402x778",
                        "--scale", "2", "--frames", "6", "--step", "16", "--host-rule", "every",
                        "--scroll-step", "8", "--stats"] + list(extra), capture_output=True, text=True)
    lines = [json.loads(line) for line in r.stdout.splitlines() if line.startswith('{"frame"')]
    return r.returncode, lines, r.stderr


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lib", required=True)
    ap.add_argument("--plan-lean-path", help="LEAN_PATH with the olean of L4Factoidal.FrameCost.ScrollPlan "
                    "(case 3 runs only with it)")
    args = ap.parse_args()
    rc, frames, err = run(args.lib)
    check("plain: replay exits 0", rc == 0, err[-600:])
    check("plain: 6 frames", len(frames) == 6, str(len(frames)))
    check("plain: scrollPosition is k x 8 x 2 from frame 1",
          [f.get("scrollPosition") for f in frames[1:]] == [k * 16 for k in range(1, 6)],
          str([f.get("scrollPosition") for f in frames]))
    check("plain: only the first frame lays out",
          [bool((f.get("frameClass") or {}).get("layout")) for f in frames] == [True] + [False] * 5,
          str([f.get("frameClass") for f in frames]))
    check("plain: answerBytes above 0", frames and all((f.get("answerBytes") or 0) > 0 for f in frames))
    rc, frames, err = run(args.lib, "--layers-band")
    check("layers band: replay exits 0", rc == 0, err[-600:])
    check("layers band: no layout after the first frame",
          frames and not any((f.get("frameClass") or {}).get("layout") for f in frames[1:]),
          str([f.get("frameClass") for f in frames]))
    check("layers band: answerBytes above 0", frames and all((f.get("answerBytes") or 0) > 0 for f in frames))
    if args.plan_lean_path:
        r = subprocess.run([sys.executable, REPLAY, "--lib", args.lib, "--html", PAGE, "--points", "402x778",
                            "--scale", "3", "--frames", "30", "--step", "16", "--scroll-step", "40",
                            "--layers-band", "--keep-bands", "--plan-lean-path", args.plan_lean_path],
                           capture_output=True, text=True)
        frames = [json.loads(line) for line in r.stdout.splitlines() if line.startswith('{"frame"')]
        check("keep bands: replay exits 0, 30 frames", r.returncode == 0 and len(frames) == 30, r.stderr[-600:])
        check("keep bands: frame 0 renders, no frame waits",
              frames and frames[0]["display"] == "render" and not any(f["display"] == "wait" for f in frames),
              str([f["display"] for f in frames]))
        calls = sum(1 for f in frames if f["engineCall"])
        check("keep bands: fewer than a third of the frames call the engine", calls * 3 < len(frames), str(calls))
    else:
        print("NOT RUN keep bands (no --plan-lean-path)")
    # Expected failure: issue 1394. The case "passes" when the fixed bar is still in the frame at scroll 3000.
    spec = importlib.util.spec_from_file_location("replay", REPLAY)
    replay = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(replay)
    lib = replay.load(args.lib)
    session = lib.web_session_new()
    document = open(FIXED_PAGE, "rb").read()
    red_rows = []
    for scroll in (0, 3000):
        head, raw, _ = replay.render_raw(lib, session, document, {
            "cpu": True, "nativeAnimation": True, "animationTime": 0, "checks": False, "zoomUnit": 300,
            "shell": {"scroll": scroll}, "nativeScroll": True}, 1206, 2334)
        px = raw[head["pixelsSection"]]
        width = head.get("width", 1206)
        rows = 0
        for y in range(len(px) // (4 * width)):
            row = px[y * 4 * width:(y + 1) * 4 * width]
            red = sum(1 for x in range(0, width, 8)
                      if max(row[4 * x], row[4 * x + 2]) > 180 and row[4 * x + 1] < 80 and min(row[4 * x], row[4 * x + 2]) < 80)
            rows += red * 8 > width // 2
        red_rows.append(rows)
    lib.web_session_free(session)
    check("fixed bar shown at scroll 0", red_rows[0] > 0, str(red_rows))
    held = red_rows[1] > 0
    RESULTS.append(not held)
    print(("XFAIL " if not held else "XPASS (now a failure: flip it, close the issue) ") +
          "fixed bar held at the viewport at scroll 3000, https://github.com/danbri/factoidal-core/issues/1394 "
          + str(red_rows))
    fails = RESULTS.count(False)
    print("%d pass, %d fail (out of %d)" % (len(RESULTS) - fails, fails, len(RESULTS)))
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())

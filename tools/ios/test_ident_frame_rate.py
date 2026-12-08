#!/usr/bin/env python3
"""New pictures for each 60 display ticks on the ident page, through the iPhone host's rule (Linux).

Issue: https://github.com/danbri/factoidal-core/issues/1511 (ident page frame rate on the phone).
Phone report of 2026-12-08 (build 65ed4aabbd, iPhone 17 Pro, `foafnaut-ident-sound-noconv.html`,
layers on, 60 Hz): 17 new pictures in most seconds (ticks 60, renders 17, turns 30, skipped 0);
phone build 13 (af8dd79c8) served 58 to 60. A render call that answers 2 (`compositeSame`: the
composed picture is the one on screen, no submit) is not a new picture.

The run is `replay-frame-loop.py --host-rule phone --composite` (the engine calls of
`BubblePopView.m`, with compositor layers and `timelineMs`) with display ticks 16 ms apart
(`--step 16`), as the phone's display link gives them. Checks, with and without the app's sound
start fields (`instructionsPerMs` 7000, `dangerouslyPermitAudio`):

1. In ticks 60 to 239 (seconds 1 to 4 of the intro, where the camera and the figures move in
   every tick) at least 55 of each 60 ticks give a new picture.
2. A `compositeSame` answer is a picture that did not change: for the first two such ticks after
   tick 60 whose compositor values differ from those of the last drawn frame (the ticks most at
   risk), the CPU pictures of that tick and of the last drawn frame differ in at most 4 pixels by
   at most 16 levels. Measured 2026-12-08: tick 257 (a `step-end` rotation of a figure that is
   not on screen): 0 pixels; tick 767: 1 pixel by 12 levels.

Until 2026-12-08 this test ran with no `--step`: each tick took the wall clock, and a skipped tick
took about 1 ms, so the next tick asked for a picture 1 ms later and the engine rightly answered
`compositeSame`. The sound case gave 143 of 177 on one run and passed on another (machine load):
the count measured the replay's pace, not the engine. With 16 ms ticks the engine answers
`compositeSame` only for a picture that does not change (check 2). On Linux, after the intro (from
about 20 s), the page gives about 17 new pictures for each 60 ticks: few parts move then (step-end
animations whose steps are 240 ms apart). Whether the phone's 17 are from those seconds is for
the phone records to say (`compositeSameFrames` and `compositeSame` of each second).

Usage: python3 tools/ios/test_ident_frame_rate.py --lib PATH/libweb-render.so
"""
import argparse
import json
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
PAGE = os.path.join(HERE, "pages", "foafnaut-ident-sound-noconv.html")
TICKS = 300
FIRST, LAST = 60, 240
MIN_PER_60 = 55
SOUND = '{"instructionsPerMs":7000,"dangerouslyPermitAudio":true}'
results = []


def check(what, ok, detail=""):
    results.append(bool(ok))
    print(("PASS " if ok else "FAIL ") + what + (f" ({detail})" if detail else ""), flush=True)


def replay(lib, extra, tmp, name, pixels_at=None):
    record = os.path.join(tmp, name + ".record.json")
    args = [sys.executable, os.path.join(HERE, "replay-frame-loop.py"), "--lib", lib, "--html", PAGE,
            "--frames", str(TICKS), "--step", "16", "--host-rule", "phone", "--composite",
            "--record", record] + extra
    if pixels_at:
        args += ["--pixels", os.path.join(tmp, name + ".px"), "--pixels-at"] + [str(i) for i in pixels_at]
    env = dict(os.environ, FOAFNAUT_AUDIO_SINK="null")
    run = subprocess.run(args, capture_output=True, text=True, env=env, timeout=3600)
    if run.returncode != 0:
        return None, None, run.stderr[-400:]
    kinds = {}
    for line in run.stdout.splitlines():
        try:
            row = json.loads(line)
        except ValueError:
            continue
        frame = row.get("composite")
        if isinstance(frame, dict):
            kinds[frame["frame"]] = frame.get("kind")
        elif row.get("tick") == "skipped":
            kinds[row["frame"]] = "skipped"
    requests = json.load(open(record))["requests"]
    return kinds, requests, ""


def pixels(tmp, name, index):
    path = os.path.join(tmp, name + ".px", f"{index:04d}.json")
    head = json.load(open(path))
    return head["width"], open(os.path.join(tmp, name + ".px", f"{index:04d}.{head['pixelsSection']}.bin"),
                                 "rb").read()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lib", required=True)
    args = parser.parse_args()
    lib = os.path.abspath(args.lib)
    with tempfile.TemporaryDirectory() as tmp:
        for name, extra in (("no sound", []), ("with sound", ["--start-extra", SOUND])):
            key = name.replace(" ", "-")
            kinds, requests, detail = replay(lib, extra, tmp, key)
            if kinds is None:
                check(f"{name}: the replay runs", False, detail)
                continue
            shown = sum(1 for i in range(FIRST, LAST) if kinds.get(i) not in (None, "same", "skipped"))
            need = MIN_PER_60 * (LAST - FIRST) // 60
            check(f"{name}: at least {MIN_PER_60} new pictures for each 60 ticks in ticks {FIRST} to {LAST - 1}",
                  shown >= need, f"{shown} of {LAST - FIRST} ticks")
            # check 2: the `compositeSame` ticks most at risk
            drawn, at_risk, same = None, [], []
            for i, entry in enumerate(requests):
                values = (entry.get("composited") or {}).get("animated")
                kind = kinds.get(i)
                if kind == "same" and i >= FIRST and drawn is not None:
                    same.append((drawn[0], i))
                    if values != drawn[1]:
                        at_risk.append((drawn[0], i))
                if kind in ("composite", "fallback"):
                    drawn = (i, values)
            pairs = (at_risk or same)[:2]
            if not pairs:
                print(f"note {name}: no compositeSame tick after tick {FIRST}")
                continue
            frames = sorted({i for pair in pairs for i in pair})
            again, _, detail = replay(lib, extra, tmp, key + "-px", frames)
            if again is None:
                check(f"{name}: the pixel replay runs", False, detail)
                continue
            same_run = all(again.get(i) == kinds.get(i) for pair in pairs for i in pair)
            check(f"{name}: the pixel replay answers as the first run at ticks {frames}", same_run)
            for last, index in pairs:
                width, a = pixels(tmp, key + "-px", last)
                _, b = pixels(tmp, key + "-px", index)
                changed, largest = set(), 0
                for k in range(min(len(a), len(b))):
                    if a[k] != b[k]:
                        changed.add(k // 4)
                        largest = max(largest, abs(a[k] - b[k]))
                check(f"{name}: compositeSame at tick {index} is the picture of tick {last}"
                      f"{' (compositor values differ)' if (last, index) in at_risk else ''}",
                      len(a) == len(b) and len(changed) <= 4 and largest <= 16,
                      f"{len(changed)} pixels differ, largest {largest} levels")
    print(f"{sum(results)} pass, {len(results) - sum(results)} fail (out of {len(results)})")
    return 0 if results and all(results) else 1


if __name__ == "__main__":
    sys.exit(main())

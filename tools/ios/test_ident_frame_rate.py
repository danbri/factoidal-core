#!/usr/bin/env python3
"""Frames for each 60 display ticks on the ident page, through the iPhone host's rule (Linux).

Phone report of 2026-12-08 (build 65ed4aabbd, iPhone 17 Pro, `foafnaut-ident-sound-noconv.html`,
layers on, 60 Hz): 17 frames in most seconds (ticks 60, renders 17, turns 30, skipped 0); phone
build 13 (af8dd79c8) served 58 to 60. This test runs `replay-frame-loop.py --host-rule phone
--composite` (the same engine calls as `BubblePopView.m`, with compositor layers) for 180 ticks and
counts the ticks that give a new picture: render calls whose answer is not `compositeSame`. It must
be at least 55 for each 60 ticks after the first 3.

With the start fields of the app (`instructionsPerMs` 7000, `dangerouslyPermitAudio`), measured
2026-12-08: 143 new pictures in 177 ticks (about 48 for each 60), under the 55 of the phone build 13
(https://github.com/danbri/factoidal-core/issues/1511, ident page frame rate on the phone). Expected
failure below; the run turns red when it passes.

Usage: python3 tools/ios/test_ident_frame_rate.py --lib PATH/libweb-render.so
"""
import argparse
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PAGE = os.path.join(HERE, "pages", "foafnaut-ident-sound-noconv.html")
TICKS = 180
MIN_PER_60 = 55
results = []


def check(what, ok, detail=""):
    results.append(bool(ok))
    print(("PASS " if ok else "FAIL ") + what + (f" ({detail})" if detail else ""), flush=True)


def new_pictures(lib, extra):
    args = [sys.executable, os.path.join(HERE, "replay-frame-loop.py"), "--lib", lib, "--html", PAGE,
            "--frames", str(TICKS), "--host-rule", "phone", "--composite"] + extra
    env = dict(os.environ, FOAFNAUT_AUDIO_SINK="null")
    run = subprocess.run(args, capture_output=True, text=True, env=env, timeout=1800)
    if run.returncode != 0:
        return None, run.stderr[-400:]
    shown = 0
    for line in run.stdout.splitlines():
        try:
            row = json.loads(line)
        except ValueError:
            continue
        frame = row.get("composite")
        if isinstance(frame, dict) and frame.get("frame", 0) >= 3 and frame.get("kind") != "same":
            shown += 1
    return shown, ""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lib", required=True)
    args = parser.parse_args()
    lib = os.path.abspath(args.lib)
    ticks = TICKS - 3
    shown, detail = new_pictures(lib, [])
    need = MIN_PER_60 * ticks // 60
    check(f"no sound: at least {MIN_PER_60} new pictures for each 60 ticks", shown is not None
          and shown >= need, detail or f"{shown} of {ticks} ticks")
    shown, detail = new_pictures(lib, ["--start-extra",
                                       '{"instructionsPerMs":7000,"dangerouslyPermitAudio":true}'])
    if shown is not None and shown >= need:
        check("XPASS with sound: make it a check and close "
              "https://github.com/danbri/factoidal-core/issues/1511", False)
    else:
        print(f"XFAIL with sound: {shown} of {ticks} ticks give a new picture "
              f"{detail}(https://github.com/danbri/factoidal-core/issues/1511)")
    print(f"{sum(results)} pass, {len(results) - sum(results)} fail (out of {len(results)}), "
          "1 expected failure")
    return 0 if all(results) else 1


if __name__ == "__main__":
    sys.exit(main())

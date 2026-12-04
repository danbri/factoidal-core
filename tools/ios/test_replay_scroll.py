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
Prints "N pass, M fail (out of T)" and exits 1 on a failure.
"""
import argparse
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPLAY = os.path.join(HERE, "replay-frame-loop.py")
PAGE = os.path.join(HERE, "fixtures", "long-text.html")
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
    fails = RESULTS.count(False)
    print("%d pass, %d fail (out of %d)" % (len(RESULTS) - fails, fails, len(RESULTS)))
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())

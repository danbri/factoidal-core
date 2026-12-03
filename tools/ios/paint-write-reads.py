#!/usr/bin/env python3
"""Compare the geometry reads of a page that writes inline transforms between two engine builds.

The page (default tools/ios/fixtures/paint-write-reads.html) reads the box of each element and
then writes its inline `transform` and `opacity`, as the eyes of the Foafnaut ident page do
(`gaze()`), and logs the boxes of every element after each round of writes. A build with the
paint-only reads (`Page.Host.paintKept`) answers some of those reads from the kept layout; its
logs must be the same as those of a build that makes a layout for each read, and its layout
count lower.

  python3 tools/ios/paint-write-reads.py --lib NEW.so --reference OLD.so

Prints the layouts of each start, then the log lines that differ. Exit 0 when the logs are the
same, 1 when they differ, 2 when the engine fails.
"""
import argparse
import importlib.util
import subprocess
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent


def replay_module():
    spec = importlib.util.spec_from_file_location("replay_frame_loop", HERE / "replay-frame-loop.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def start_answer(lib_path, html, width, height):
    """The answer of a script session start of `html` in the engine build `lib_path`."""
    replay = replay_module()
    lib = replay.load(str(lib_path))
    session = lib.web_session_new()
    if not session:
        raise RuntimeError("engine did not start")
    start = {"op": "scriptSession", "action": "start", "engine": "bubblepop", "url": "about:blank",
             "width": width, "height": height, "zoomUnit": 100}
    answer, _ = replay.query(lib, session, Path(html).read_bytes(), start, width, height)
    lib.web_session_free(session)
    return answer or {}


def run(lib_path, html, width, height):
    """`start_answer` in a process of its own: two builds of the engine are not loaded in one."""
    out = subprocess.run([sys.executable, __file__, "--dump", str(lib_path), "--html", str(html),
                          "--size", "%dx%d" % (width, height)], capture_output=True, text=True, timeout=600)
    if out.returncode != 0:
        raise RuntimeError("engine process failed (exit %d): %s" % (out.returncode, out.stderr[-400:]))
    answer = json.loads(out.stdout)
    if answer.get("error"):
        raise RuntimeError("start failed: %s" % answer["error"])
    return answer


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--lib", help="the engine build under test")
    ap.add_argument("--reference", help="an engine build that makes a layout for each read")
    ap.add_argument("--dump", help=argparse.SUPPRESS)
    ap.add_argument("--html", default=str(HERE / "fixtures/paint-write-reads.html"))
    ap.add_argument("--size", default="400x400")
    args = ap.parse_args()
    width, height = (int(x) for x in args.size.split("x"))
    if args.dump:
        answer = start_answer(args.dump, args.html, width, height)
        print(json.dumps({k: answer.get(k) for k in ("layouts", "logs", "errors", "error")}))
        return 0
    if not args.lib or not args.reference:
        ap.error("--lib and --reference are required")
    try:
        new = run(args.lib, Path(args.html), width, height)
        ref = run(args.reference, Path(args.html), width, height)
    except RuntimeError as e:
        print("engine failure: %s" % e)
        return 2
    print("layouts: reference %s, under test %s" % (ref.get("layouts"), new.get("layouts")))
    a, b = ref.get("logs", []), new.get("logs", [])
    print("log lines: reference %d, under test %d" % (len(a), len(b)))
    differ = 0
    for i in range(max(len(a), len(b))):
        x = a[i] if i < len(a) else None
        y = b[i] if i < len(b) else None
        if x != y:
            differ += 1
            print("line %d differs:\n  reference  %s\n  under test %s" % (i, x, y))
    if not a:
        print("the reference logged nothing: the page did not run")
        return 2
    print("%d of %d log lines differ" % (differ, max(len(a), len(b))))
    return 1 if differ else 0


if __name__ == "__main__":
    sys.exit(main())

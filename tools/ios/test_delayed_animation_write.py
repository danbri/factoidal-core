#!/usr/bin/env python3
"""A script write of a property that a CSS animation gives a value starts no transition, on a page
whose animations the render composites (CSS Transitions 1 §3: the before-change and after-change
styles both hold the values of animations).

The page is tools/ios/fixtures/css-delayed-animation-write.html: the animation of `#box` starts
after a delay of 300 ms, and at 700 ms a timer writes the inline transform and logs how many
animations the element has. The engine gets the calls of the phone host
(`tools/ios/BubblePopView.m`, as `tools/ios/replay-frame-loop.py` sends them): a script session
start, then a presentation turn with `"compositor": true` whenever the clock reaches `nextWake`.

Cases:
  composited   the last turn before 700 ms that makes a layout is before 300 ms, when the
               animation gives no value yet (the page is composited, so no frame lays it out
               again; a run where this does not hold tests nothing, and fails)
  one animation  the log line is `ANIMATIONS 1` (a transition started: 2; before 2026-12-03 the
               engine gave 2: `Host.noteNow` in formal/lean4/L4Factoidal/WasmVM/Hosts/Page.lean)

Usage (from the repository root, after `labs/demos/foafnaut/build-web-render.sh --native`):
    python3 tools/ios/test_delayed_animation_write.py --lib labs/demos/foafnaut/.build/web-render/engines/libweb-render.so
Prints one line for each case and "N pass, M fail (out of 2)". Exit code 1 on a fail.
Record: docs/designissues/2026-12-03-css-compositor.md, "A turn that changes nothing".
"""
import argparse
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "tools"))
import frame_budget_lib as fbl  # noqa: E402

PAGE = REPO / "tools/ios/fixtures/css-delayed-animation-write.html"
STEP, END = 34, 1500
WIDTH, HEIGHT, ZOOM = 1206, 2334, 300


def run(lib_path, page=PAGE, end=END):
    """The presentation turns of `page` up to `end` ms: a list of (animation ms, layouts, logs).
    tools/ios/test_held_animation.py uses it too."""
    replay = fbl.replay_module()
    lib = replay.load(lib_path)
    session = lib.web_session_new()
    if not session:
        raise RuntimeError("engine did not start")
    start = {"op": "scriptSession", "action": "start", "engine": "bubblepop", "url": "about:blank",
             "width": WIDTH, "height": HEIGHT, "zoomUnit": ZOOM}
    reply, _ = replay.query(lib, session, page.read_bytes(), start, WIDTH, HEIGHT)
    reply = reply or {}
    if reply.get("error"):
        lib.web_session_free(session)
        raise RuntimeError("engine error at the start: %s" % reply["error"])
    sid = reply["session"]
    clock = reply.get("clock", 0) or 0
    initial, wake, turns = clock, None, []
    for index in range(end // STEP + 1):
        now = index * STEP
        elapsed = now + initial
        if index == 0 or (wake is not None and elapsed >= wake):
            req = {"op": "scriptSession", "action": "presentation", "session": sid,
                   "ms": max(0, elapsed - clock), "full": True, "zoomUnit": ZOOM, "compositor": True}
            turn, _ = replay.query(lib, session, b"", req, WIDTH, HEIGHT)
            turn = turn or {}
            if turn.get("error"):
                lib.web_session_free(session)
                raise RuntimeError("engine error at %d ms: %s" % (now, turn["error"]))
            wake = turn.get("nextWake")
            clock = turn.get("clock", clock)
            turns.append((now, turn.get("layouts") or 0, turn.get("logs") or []))
    lib.web_session_free(session)
    return turns


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--lib", required=True, help="the engine library (libweb-render.so)")
    args = ap.parse_args()
    turns = run(args.lib)
    last = max((now for now, layouts, _ in turns if layouts > 0 and now < 700), default=None)
    logs = [line for _, _, ls in turns for line in ls if line.startswith("ANIMATIONS ")]
    results = [
        ("composited: the last layout before the write is before 300 ms",
         last is not None and last < 300, "last layout at %s ms" % last),
        ("one animation after the write", logs == ["ANIMATIONS 1"], "logs %s" % logs),
    ]
    passed = 0
    for name, ok, detail in results:
        print("%s  %s  (%s)" % ("PASS" if ok else "FAIL", name, detail))
        passed += ok
    print("%d pass, %d fail (out of %d)" % (passed, len(results) - passed, len(results)))
    return 0 if passed == len(results) else 1


if __name__ == "__main__":
    sys.exit(main())

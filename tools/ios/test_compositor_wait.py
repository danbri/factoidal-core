#!/usr/bin/env python3
"""Frames of CSS animations that a script starts after load: the render takes their values from the
compositor snapshot while the animations wait only for their next frame, and from the request while
a script holds one (issue https://github.com/danbri/factoidal-core/issues/1391).

The page is tools/ios/fixtures/css-start-after-load.html: at 100 ms a timer starts two CSS
animations of `transform` (`.a` after a delay of 300 ms with no backwards fill, `.b` at once). The
engine gets the calls of the phone host (`tools/ios/BubblePopView.m`, as
`tools/ios/replay-frame-loop.py` sends them): a script session start, a presentation turn with
`"compositor": true` whenever the clock reaches `nextWake`, and a render call with `timelineMs` and
`stats` every 25 ms. Op `compositorValues` with `anims: true` says, for each frame, whether the
render has a compositor snapshot (`composited`) and the state of each animation.

Cases, without a script that holds the animations:
  waiting        precondition: in the frame after the timer turn an animation waits for its play
                 task (a run where none waits tests nothing, and fails)
  snapshot       that frame takes its values from the kept snapshot (`Page.Host.rendersComposited`;
                 until 2026-12-04 it took them from the request)
  no layout      no render call from the frame after the timer turn to 1,500 ms lays the page out
                 again (until 2026-12-04 the first frame after the play tasks were resolved laid it
                 out: `valueStart:transform`, the rest value of `.a` before its start,
                 `Part.beforeStart`)
Cases, with `HOLD = true` (the timer takes the animation of `.a` from `getAnimations()` and changes
its rate in the same task):
  held           precondition: the page logs `HELD`
  request path   the frame after the timer turn takes its values from the request (no snapshot): a
                 script holds an animation that waits, so the frame must show what the script did

Usage (from the repository root, after `labs/demos/foafnaut/build-web-render.sh --native`):
    python3 tools/ios/test_compositor_wait.py --lib labs/demos/foafnaut/.build/web-render/engines/libweb-render.so
Prints one line for each case and "N pass, M fail (out of 5)". Exit code 1 on a fail.
Record: docs/designissues/2026-12-03-css-compositor.md, "The opacity slot on the ident pages".
"""
import argparse
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "tools"))
import frame_budget_lib as fbl  # noqa: E402

PAGE = REPO / "tools/ios/fixtures/css-start-after-load.html"
STEP, END, TIMER = 25, 1500, 100
WIDTH, HEIGHT, ZOOM = 1206, 2334, 300


def run(lib_path, hold):
    """The frames of the page up to END ms: a list of dicts (ms, turn ran, composited, why, anims,
    layoutWhy of the render call, logs of the turn)."""
    replay = fbl.replay_module()
    lib = replay.load(lib_path)
    html = PAGE.read_bytes()
    if hold:
        html = html.replace(b"var HOLD = false;", b"var HOLD = true;")
    session = lib.web_session_new()
    if not session:
        raise RuntimeError("engine did not start")
    start = {"op": "scriptSession", "action": "start", "engine": "bubblepop", "url": "about:blank",
             "width": WIDTH, "height": HEIGHT, "zoomUnit": ZOOM}
    reply, _ = replay.query(lib, session, html, start, WIDTH, HEIGHT)
    reply = reply or {}
    if reply.get("error"):
        raise RuntimeError("engine error at the start: %s" % reply["error"])
    sid = reply["session"]
    clock = reply.get("clock", 0) or 0
    commands = reply.get("commands")
    initial, wake, animated, frames = clock, None, None, []
    for index in range(END // STEP + 1):
        now = index * STEP
        elapsed = now + initial
        ran, logs = False, []
        if index == 0 or (wake is not None and elapsed >= wake):
            req = {"op": "scriptSession", "action": "presentation", "session": sid,
                   "ms": max(0, elapsed - clock), "full": index == 0, "zoomUnit": ZOOM, "compositor": True}
            turn, _ = replay.query(lib, session, b"", req, WIDTH, HEIGHT)
            turn = turn or {}
            if turn.get("error"):
                raise RuntimeError("engine error at %d ms: %s" % (now, turn["error"]))
            ran = True
            wake = turn.get("nextWake")
            clock = turn.get("clock", clock)
            logs = turn.get("logs") or []
            if isinstance(turn.get("animated"), list):
                animated = turn["animated"]
            if isinstance(turn.get("commands"), list) and (turn.get("changed") is True or index == 0):
                commands = turn["commands"]
        request = {"cpu": False, "nativeAnimation": True, "animationTime": now, "checks": False,
                   "zoomUnit": ZOOM, "timelineMs": elapsed, "stats": True}
        if animated is not None:
            request["animated"] = animated
        if commands is not None:
            request["commands"] = commands
        cv, _ = replay.query(lib, session, b"", dict(request, op="compositorValues", anims=True), WIDTH, HEIGHT)
        cv = cv or {}
        header, _, _ = replay.render(lib, session, html, request, WIDTH, HEIGHT)
        frames.append({"ms": now, "turn": ran, "composited": cv.get("composited"), "why": cv.get("why"),
                       "anims": cv.get("anims"), "layoutWhy": header.get("layoutWhy"), "logs": logs})
    return frames


def after_timer(frames):
    """The index of the frame of the first turn at or after the timer's time."""
    return next((i for i, f in enumerate(frames) if f["turn"] and f["ms"] >= TIMER), None)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--lib", required=True, help="the engine library (libweb-render.so)")
    args = ap.parse_args()
    results = []

    frames = run(args.lib, hold=False)
    i = after_timer(frames)
    f = frames[i] if i is not None else {}
    waiting = [a for a in (f.get("anims") or []) if not a.get("dead") and a.get("pending", "").endswith("play")]
    results.append(("waiting: an animation waits for its play task in the frame after the timer turn",
                    len(waiting) > 0, "frame %s ms, %d waiting" % (f.get("ms"), len(waiting))))
    results.append(("snapshot: that frame takes its values from the compositor snapshot",
                    f.get("composited") is True, "composited %s, why %s" % (f.get("composited"), f.get("why"))))
    later = [(g["ms"], g["layoutWhy"]) for g in frames[i + 1:]] if i is not None else []
    layouts = [(ms, why) for ms, why in later if why]
    results.append(("no layout: no render call after that frame to %d ms lays the page out" % END,
                    i is not None and not layouts, "layouts %s" % layouts[:6]))

    frames = run(args.lib, hold=True)
    i = after_timer(frames)
    logs = [line for g in frames for line in g["logs"] if line.startswith("HELD")]
    results.append(("held: the page logs HELD", len(logs) == 1, "logs %s" % logs))
    f = frames[i] if i is not None else {}
    results.append(("request path: with a held animation the frame after the timer turn has no snapshot",
                    i is not None and f.get("composited") is False,
                    "frame %s ms, composited %s, why %s" % (f.get("ms"), f.get("composited"), f.get("why"))))

    passed = 0
    for name, ok, detail in results:
        print("%s  %s  (%s)" % ("PASS" if ok else "FAIL", name, detail))
        passed += ok
    print("%d pass, %d fail (out of %d)" % (passed, len(results) - passed, len(results)))
    return 0 if passed == len(results) else 1


if __name__ == "__main__":
    sys.exit(main())

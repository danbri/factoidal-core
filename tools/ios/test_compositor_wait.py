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
Cases on tools/ios/fixtures/css-start-no-load-animation.html (no CSS animation at load; at 100 ms
the timer starts two, by a class on the SVG, a class on each rect, or an inline style), for each
of the three changes:
  wrote          precondition: the page logs `WROTE <change>`
  start          op `compositorValues` lists 2 live animations in a frame after the timer turn,
                 and a later frame has a value of `.b` that is not at its start. Until 2026-12-04
                 an expected failure of https://github.com/danbri/factoidal-core/issues/1400 (a
                 style change after load starts no CSS animation on a page with no CSS animation
                 at load): the state had never read the `@keyframes` rules, and the partial style
                 change does not read them (`Animation.updateAnimations` now does)
  no layout      no render call after the frame of the timer turn lays the page out again
Cases on the values of a turn at a clock that is not a multiple of 16 ms (css-start-after-load,
the animation `.c` that runs from load, 200 px in 4 s, linear):
  timing model   the compositor path (op `compositorValues` at `timelineMs`) gives the value of the
                 timing model at that time (control: the model of the test is right)
  no compositor  EXPECTED FAILURE of https://github.com/danbri/factoidal-core/issues/1399 (the
                 animation values of a script turn are up to 15 ms late on the path with no
                 compositor): the `animated` value of the turn without `compositor`, at the same
                 clock, is the value of the timing model (it is the value at the clock rounded down
                 to a multiple of 16 ms, `EventLoop.frameSlot`)

An expected failure prints XFAIL while it fails. When it passes it prints FAIL ("unexpected pass")
and the run fails: then make it a real check and close the issue (skills/test-suites/SKILL.md,
"Expected failures").

Usage (from the repository root, after `labs/demos/foafnaut/build-web-render.sh --native`):
    python3 tools/ios/test_compositor_wait.py --lib labs/demos/foafnaut/.build/web-render/engines/libweb-render.so
Prints one line for each case and "N pass, M fail, K expected failures (out of T)". Exit code 1 on a
fail. Record: docs/designissues/2026-12-03-css-compositor.md, "The opacity slot on the ident pages".
"""
import argparse
import re
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "tools"))
import frame_budget_lib as fbl  # noqa: E402

PAGE = REPO / "tools/ios/fixtures/css-start-after-load.html"
NO_LOAD_PAGE = REPO / "tools/ios/fixtures/css-start-no-load-animation.html"
STEP, END, TIMER = 25, 1500, 100
WIDTH, HEIGHT, ZOOM = 1206, 2334, 300
ISSUE_LATE = "https://github.com/danbri/factoidal-core/issues/1399"
# `.c` of css-start-after-load.html: `slide 4s linear infinite`, translate 0 to 200 px
C_PERIOD_MS, C_DISTANCE_PX, TOLERANCE_PX = 4000.0, 200.0, 0.01


def run(lib_path, html, compositor=True):
    """The frames of the page up to END ms: a list of dicts (ms, elapsed, turn ran, the turn's clock
    and `animated`, composited, why, anims, the snapshot's `animated`, layoutWhy of the render call,
    logs of the turn). Without `compositor` the turns and render calls are those of a host on the
    path with no compositor (no `compositor` field, no `timelineMs` in the render request)."""
    replay = fbl.replay_module()
    lib = replay.load(lib_path)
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
        ran, logs, turn_clock, turn_animated = False, [], None, None
        if index == 0 or (wake is not None and elapsed >= wake):
            req = {"op": "scriptSession", "action": "presentation", "session": sid,
                   "ms": max(0, elapsed - clock), "full": index == 0, "zoomUnit": ZOOM}
            if compositor:
                req["compositor"] = True
            turn, _ = replay.query(lib, session, b"", req, WIDTH, HEIGHT)
            turn = turn or {}
            if turn.get("error"):
                raise RuntimeError("engine error at %d ms: %s" % (now, turn["error"]))
            ran = True
            wake = turn.get("nextWake")
            clock = turn.get("clock", clock)
            turn_clock = clock
            logs = turn.get("logs") or []
            if isinstance(turn.get("animated"), list):
                animated = turn["animated"]
                turn_animated = animated
            if isinstance(turn.get("commands"), list) and (turn.get("changed") is True or index == 0):
                commands = turn["commands"]
        request = {"cpu": False, "nativeAnimation": True, "animationTime": now, "checks": False,
                   "zoomUnit": ZOOM, "stats": True}
        if compositor:
            request["timelineMs"] = elapsed
        if animated is not None:
            request["animated"] = animated
        if commands is not None:
            request["commands"] = commands
        cv, _ = replay.query(lib, session, b"", dict(request, op="compositorValues", anims=True, timelineMs=elapsed),
                             WIDTH, HEIGHT)
        cv = cv or {}
        header, _, _ = replay.render(lib, session, html, request, WIDTH, HEIGHT)
        frames.append({"ms": now, "elapsed": elapsed, "turn": ran, "clock": turn_clock,
                       "turnAnimated": turn_animated, "composited": cv.get("composited"), "why": cv.get("why"),
                       "anims": cv.get("anims"), "cvAnimated": cv.get("animated"),
                       "layoutWhy": header.get("layoutWhy"), "logs": logs})
    return frames


def after_timer(frames):
    """The index of the frame of the first turn at or after the timer's time."""
    return next((i for i, f in enumerate(frames) if f["turn"] and f["ms"] >= TIMER), None)


def translate_x(items, node):
    """The x of `translate(Xpx, ...)` of `node` in an `animated` list, or None."""
    for item in items or []:
        if item[0] == node and item[1] == "transform":
            m = re.match(r"translate\((-?[0-9.]+)px", str(item[2]))
            return float(m.group(1)) if m else None
    return None


class Results:
    def __init__(self):
        self.rows = []  # "pass", "fail", "xfail"

    def check(self, name, ok, detail):
        self.rows.append("pass" if ok else "fail")
        print("%s  %s  (%s)" % ("PASS" if ok else "FAIL", name, detail))

    def xfail(self, name, ok, detail, issue):
        """A shortfall of `issue`: XFAIL while it fails; FAIL when it passes."""
        if ok:
            self.rows.append("fail")
            print("FAIL  unexpected pass: %s: make it a real check and close %s  (%s)" % (name, issue, detail))
        else:
            self.rows.append("xfail")
            print("XFAIL  %s  (%s; %s)" % (name, issue, detail))


def start_after_load(lib, results):
    """The cases of the page with an animation at load (the first five of the docstring)."""
    html = PAGE.read_bytes()
    frames = run(lib, html)
    i = after_timer(frames)
    f = frames[i] if i is not None else {}
    waiting = [a for a in (f.get("anims") or []) if not a.get("dead") and a.get("pending", "").endswith("play")]
    results.check("waiting: an animation waits for its play task in the frame after the timer turn",
                  len(waiting) > 0, "frame %s ms, %d waiting" % (f.get("ms"), len(waiting)))
    results.check("snapshot: that frame takes its values from the compositor snapshot",
                  f.get("composited") is True, "composited %s, why %s" % (f.get("composited"), f.get("why")))
    later = [(g["ms"], g["layoutWhy"]) for g in frames[i + 1:]] if i is not None else []
    layouts = [(ms, why) for ms, why in later if why]
    results.check("no layout: no render call after that frame to %d ms lays the page out" % END,
                  i is not None and not layouts, "layouts %s" % layouts[:6])

    frames = run(lib, html.replace(b"var HOLD = false;", b"var HOLD = true;"))
    i = after_timer(frames)
    logs = [line for g in frames for line in g["logs"] if line.startswith("HELD")]
    results.check("held: the page logs HELD", len(logs) == 1, "logs %s" % logs)
    f = frames[i] if i is not None else {}
    results.check("request path: with a held animation the frame after the timer turn has no snapshot",
                  i is not None and f.get("composited") is False,
                  "frame %s ms, composited %s, why %s" % (f.get("ms"), f.get("composited"), f.get("why")))


def start_no_load_animation(lib, results):
    """Issue 1400: the three style changes on the page with no animation at load."""
    for write in ("ancestor", "self", "inline"):
        html = NO_LOAD_PAGE.read_bytes().replace(b"var WRITE = 'ancestor';", b"var WRITE = '%s';" % write.encode())
        frames = run(lib, html)
        logs = [line for g in frames for line in g["logs"] if line.startswith("WROTE")]
        results.check("wrote (%s): the page logs WROTE %s" % (write, write), logs == ["WROTE " + write],
                      "logs %s" % logs)
        i = after_timer(frames)
        later = frames[i:] if i is not None else []
        live = max((len([a for a in (g["anims"] or []) if not a.get("dead")]) for g in later), default=0)
        # the node of `.b` is not known before it animates: any item of a frame after the timer turn
        # with a translation that is not 0 shows that an animation moves
        moved = [g["ms"] for g in later
                 if any(str(it[2]).startswith("translate(") and not str(it[2]).startswith("translate(0px, 0px)")
                        for it in (g["cvAnimated"] or []))]
        results.check("start (%s): the style change at %d ms starts 2 CSS animations, and one moves" % (write, TIMER),
                      live >= 2 and len(moved) > 0,
                      "most live animations in a frame after the timer turn: %d; frames with a moved value: %d"
                      % (live, len(moved)))
        layouts = [(h["ms"], h["layoutWhy"]) for h in later[1:] if h["layoutWhy"]]
        results.check("no layout (%s): no render call after the frame of the timer turn to %d ms lays the page out"
                      % (write, END), i is not None and not layouts, "layouts %s" % layouts[:6])


def late_values(lib, results):
    """Issue 1399: the value of `.c` at a turn whose clock is not a multiple of 16 ms."""
    html = PAGE.read_bytes()
    with_comp = run(lib, html, compositor=True)
    without = run(lib, html, compositor=False)
    node = None
    first = without[0]["turnAnimated"] or []
    if len(first) == 1:
        node = first[0][0]
    # the turn of the run without compositor whose clock is furthest after a multiple of 16 ms
    turns = [(k, g) for k, g in enumerate(without) if g["turn"] and g["clock"] is not None and 500 <= g["clock"] <= END]
    if node is None or not turns:
        results.check("timing model: the run has the animation of `.c` and turns after 500 ms", False,
                      "node %s, turns %d" % (node, len(turns)))
        return
    k, g = max(turns, key=lambda kg: (kg[1]["clock"] % 16, -kg[0]))
    clock = g["clock"]
    starts = [a.get("startTime") for a in (g["anims"] or []) if a.get("startTime") is not None]
    start_ms = min(starts) / 1e9 if starts else None  # startTime is in units of 10^-9 ms
    model = None
    if start_ms is not None:
        model = ((clock - start_ms) % C_PERIOD_MS) * C_DISTANCE_PX / C_PERIOD_MS
    comp = with_comp[k]
    comp_x = translate_x(comp["cvAnimated"], node) if comp["composited"] and comp["elapsed"] == clock else None
    results.check("timing model: the compositor path at %s ms gives %s px for `.c`" % (clock, model),
                  model is not None and comp_x is not None and abs(comp_x - model) <= TOLERANCE_PX,
                  "compositor value %s px, start %s ms, composited %s" % (comp_x, start_ms, comp["composited"]))
    turn_x = translate_x(g["turnAnimated"], node)
    results.xfail("no compositor: the turn value of `.c` at %s ms (clock mod 16 = %d) is the timing model value"
                  % (clock, clock % 16),
                  model is not None and turn_x is not None and abs(turn_x - model) <= TOLERANCE_PX,
                  "turn value %s px, model %s px" % (turn_x, model), ISSUE_LATE)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--lib", required=True, help="the engine library (libweb-render.so)")
    args = ap.parse_args()
    results = Results()
    start_after_load(args.lib, results)
    start_no_load_animation(args.lib, results)
    late_values(args.lib, results)
    rows = results.rows
    print("%d pass, %d fail, %d expected failures (out of %d)"
          % (rows.count("pass"), rows.count("fail"), rows.count("xfail"), len(rows)))
    return 1 if rows.count("fail") else 0


if __name__ == "__main__":
    sys.exit(main())

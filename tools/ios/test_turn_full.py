#!/usr/bin/env python3
"""Linux check of the presentation turns of the iPhone host against the native engine library.

Usage (after `labs/demos/foafnaut/build-web-render.sh --native`):

    python3 tools/ios/test_turn_full.py --lib labs/demos/foafnaut/.build/web-render/engines/libweb-render.so \
        [--html tools/ios/pages/foafnaut-ident-sound-noconv.html] [--ticks 40] [--step 25] [--zoom 100]

It runs the host's frame loop (as `BubblePopView.m`: a `scriptSession` start with
`dangerouslyPermitAudio`, a presentation turn when `nextWake` is due, then a render call) two
times: with `full` on every turn and each answer's commands taken (the host before 2026-12-03), and
with `full` on the first turn only and commands taken only from a turn that says `changed: true`
(the host now). Each render call is sorted by the engine's `frameWork` counts of that call (reset
before and after it): `layout` (a layout was made), `paint`, `same` or `other`. The check: in the
second run, no render call after a turn that changed nothing is of class `layout`. The counts of
both runs are printed. Prints "N pass, M fail (out of T)" and exits 1 on a failure.
"""
import argparse
import importlib.util
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
RESULTS = []


def check(name, ok, detail=""):
    ok = bool(ok)
    RESULTS.append(ok)
    print(("PASS " if ok else "FAIL ") + name + ("" if ok else "  " + detail))


def frame_class(work):
    work = work or {}
    if work.get("layouts", 0) > 0:
        return "layout"
    if work.get("paintOnly", 0) > 0:
        return "paint"
    if work.get("kept", 0) > 0:
        return "same"
    return "other"


def run(replay, lib, document, ticks, step, every_full, zoom, points=(402, 778)):
    width, height = points[0] * zoom // 100, points[1] * zoom // 100
    session = lib.web_session_new()
    start, _ = replay.query(lib, session, document, {
        "op": "scriptSession", "action": "start", "engine": "bubblepop", "url": "about:blank",
        "width": width, "height": height, "zoomUnit": zoom, "instructionsPerMs": 7000,
        "dangerouslyPermitAudio": True}, width, height)
    start = start or {}
    script = start.get("session")
    commands = start.get("commands")
    clock = start.get("clock", 0) or 0
    initial = clock
    wake, animated, full_sent = None, None, False
    rows = []
    for index in range(ticks):
        elapsed = index * step + initial
        turn_changed = None
        if script is not None and (index == 0 or (wake is not None and elapsed >= wake)):
            full = every_full or not full_sent
            turn, _ = replay.query(lib, session, b"", {
                "op": "scriptSession", "action": "presentation", "session": script,
                "ms": max(0, elapsed - clock), "full": full, "zoomUnit": zoom, "compositor": True},
                width, height)
            full_sent = full_sent or turn is not None
            turn = turn or {}
            wake = turn.get("nextWake")
            clock = turn.get("clock", clock)
            turn_changed = turn.get("changed") is True
            if isinstance(turn.get("animated"), list):
                animated = turn["animated"]
            if isinstance(turn.get("commands"), list) and (every_full or turn_changed or full):
                commands = turn["commands"]
        request = {"cpu": False, "nativeAnimation": True, "animationTime": index * step, "checks": False,
                   "zoomUnit": zoom, "timelineMs": elapsed}
        if animated is not None:
            request["animated"] = animated
        if commands is not None:
            request["commands"] = commands
        replay.query(lib, session, b"", {"op": "frameWork", "reset": True}, width, height)
        replay.render(lib, session, document, request, width, height)
        work, _ = replay.query(lib, session, b"", {"op": "frameWork", "reset": True}, width, height)
        rows.append({"tick": index, "turnChanged": turn_changed, "class": frame_class(work)})
    lib.web_session_free(session)
    return rows


def summary(rows):
    out = {}
    for r in rows:
        key = "after unchanged turn" if r["turnChanged"] is False else (
            "after changed turn" if r["turnChanged"] else "no turn")
        out.setdefault(key, {}).setdefault(r["class"], 0)
        out[key][r["class"]] += 1
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lib", required=True)
    ap.add_argument("--html", default=os.path.join(HERE, "pages", "foafnaut-ident-sound-noconv.html"))
    ap.add_argument("--ticks", type=int, default=40)
    ap.add_argument("--zoom", type=int, default=100)
    ap.add_argument("--step", type=int, default=25)
    args = ap.parse_args()
    spec = importlib.util.spec_from_file_location("replay_frame_loop", os.path.join(HERE, "replay-frame-loop.py"))
    replay = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(replay)
    lib = replay.load(args.lib)
    document = open(args.html, "rb").read()
    old = run(replay, lib, document, args.ticks, args.step, True, args.zoom)
    new = run(replay, lib, document, args.ticks, args.step, False, args.zoom)
    print("full on every turn: " + json.dumps(summary(old), sort_keys=True))
    print("full on the first turn: " + json.dumps(summary(new), sort_keys=True))
    unchanged = [r for r in new if r["turnChanged"] is False]
    check("the run has turns that changed nothing", len(unchanged) > 0, str(summary(new)))
    bad = [r["tick"] for r in unchanged if r["class"] == "layout"]
    check("full on the first turn: no render call after a turn that changed nothing is a layout call",
          not bad, "ticks %s" % bad[:20])
    n_fail = RESULTS.count(False)
    print("%d pass, %d fail (out of %d)" % (RESULTS.count(True), n_fail, len(RESULTS)))
    sys.exit(1 if n_fail else 0)


if __name__ == "__main__":
    main()

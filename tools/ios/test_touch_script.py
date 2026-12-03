#!/usr/bin/env python3
"""Tests of the scripted taps and drags of BubblePopView (-BubblePopTaps, tools/ios/touch_script.py).

    python3 tools/ios/test_touch_script.py
    FOAFNAUT_AUDIO_SINK=null python3 tools/ios/test_touch_script.py \
        --lib labs/demos/foafnaut/.build/web-render/engines/libweb-render.so

The parser cases always run. With --lib, the host's frame loop runs on the native engine library
in page time (25 ms steps, no wall clock), on tools/ios/pages/foafnaut-ident-sound-noconv.html,
with the text "60,300>340,480@21000+600;201,389@24000": a drag at 21 s (after the 20 s story: the
eyes follow the pointer) and a tap at 24 s (the picture plays again). Each touch event is the
host's actions turn (`pointer:phase:at:` of BubblePopView.m). The checks: no touch turn answers an
error; a move turn of the drag changes the page; a turn after the tap changes the page.

The drag comes before the tap. The page's `pointermove` listener does nothing until 20 s after
the story starts (`Date.now() - t0 < story`), and a tap starts the story again (`restart` sets
`t0`). Until 2026-12-03 the text was "201,389@22000;60,300>340,480@30000+600": the tap at 22 s
started the story again, so at 30 s the listener returned with no change and the drag check failed
on every library (v9 to build 9: 37 moves, 0 changed). With no tap, or with the drag at 43 s
(after the second story), all 37 moves changed the page: the engine was right and the text was
wrong.
The session is not freed (https://github.com/danbri/factoidal-core/issues/1384: op audioEnd and
web_session_free do not return with a running audio task), so the run ends with os._exit.
Prints "N pass, M fail (out of T)" and exits 1 on a failure.
"""
import argparse
import importlib.util
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import touch_script  # noqa: E402

RESULTS = []
SPEC = "60,300>340,480@21000+600;201,389@24000"


def check(name, ok, detail=""):
    ok = bool(ok)
    RESULTS.append(ok)
    print(("PASS " if ok else "FAIL ") + name + ("" if ok else "  " + detail))


def refused(spec):
    try:
        touch_script.parse(spec)
    except ValueError as e:
        return str(e)
    return None


def parser_cases():
    events, counts = touch_script.parse("10,20@500")
    check("a tap is down at MS and up 80 ms later",
          events == [(500, "down", 10, 20), (580, "up", 10, 20)] and counts == {"taps": 1, "drags": 0},
          repr(events))
    events, counts = touch_script.parse("0,0>100,50@1000+64")
    check("a drag is down, a move each 16 ms below DUR, up at MS+DUR",
          events == [(1000, "down", 0, 0), (1016, "move", 25, 12), (1032, "move", 50, 25),
                     (1048, "move", 75, 37), (1064, "up", 100, 50)]
          and counts == {"taps": 0, "drags": 1}, repr(events))
    events, _ = touch_script.parse("100,50>0,0@0+32")
    check("a drag to smaller coordinates takes the floor", events[1] == (16, "move", 50, 25), repr(events))
    check("a drag of 16 ms or less has no move", touch_script.parse("1,1>9,9@0+16")[0] ==
          [(0, "down", 1, 1), (16, "up", 9, 9)], repr(touch_script.parse("1,1>9,9@0+16")[0]))
    events, counts = touch_script.parse(" 1,2@100 ; 3,4>5,6@50+20 ;7,8@100")
    check("items are sorted by time and equal times keep the text order; spaces are ignored",
          [e[0] for e in events] == [50, 66, 70, 100, 100, 180, 180]
          and events[3] == (100, "down", 1, 2) and events[4] == (100, "down", 7, 8)
          and counts == {"taps": 2, "drags": 1}, repr(events))
    for spec, why in [("", "empty text"), ("1,2@3;", "empty item at the end"), ("1,2", "no @"),
                      ("1,2@3@4", "two @"), ("1@3", "one coordinate"), ("1,2,3@4", "three coordinates"),
                      ("-1,2@3", "a sign"), ("1.5,2@3", "a fraction"), ("1,2@3+4", "a tap with DUR"),
                      ("1,2>3,4@5", "a drag with no DUR"), ("1,2>3,4@5+0", "DUR 0"),
                      ("1,2>3,4>5,6@7+8", "two >"), ("1,2@x", "MS not a number"),
                      ("100001,2@3", "x above the limit"), ("1,2@3600001", "MS above the limit"),
                      ("1,2>3,4@5+60001", "DUR above the limit"), ("1,2@٣", "a digit that is not ASCII"),
                      ("1,2@00000001", "more than 7 digits"),
                      (";".join(["1,1@1"] * 65), "more than 64 items")]:
        message = refused(spec)
        check("refused: " + why, message is not None, "accepted %r" % spec[:40])
    message = refused("1,2@3;4,5")
    check("a refusal names the item", message is not None and message.startswith("item 2 "), str(message))


def frame_loop(lib_path, html, seconds, step):
    spec = importlib.util.spec_from_file_location("replay_frame_loop", os.path.join(HERE, "replay-frame-loop.py"))
    replay = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(replay)
    lib = replay.load(lib_path)
    document = open(html, "rb").read()
    width, height, zoom = 402, 778, 100
    session = lib.web_session_new()
    start, _ = replay.query(lib, session, document, {
        "op": "scriptSession", "action": "start", "engine": "bubblepop", "url": "about:blank",
        "width": width, "height": height, "zoomUnit": zoom, "instructionsPerMs": 7000,
        "dangerouslyPermitAudio": True}, width, height)
    start = start or {}
    script, commands = start.get("session"), start.get("commands")
    clock = initial = start.get("clock", 0) or 0
    events, _ = touch_script.parse(SPEC)
    wake, animated, full_sent, touches = None, None, False, []

    def take(turn, full):
        nonlocal wake, clock, animated, commands
        turn = turn or {}
        wake = turn.get("nextWake")
        clock = turn.get("clock", clock)
        if isinstance(turn.get("animated"), list):
            animated = turn["animated"]
        if isinstance(turn.get("commands"), list) and (turn.get("changed") is True or full):
            commands = turn["commands"]
        return turn

    for index in range(int(seconds * 1000 / step) + 1):
        now = index * step
        elapsed = now + initial
        while events and events[0][0] <= now:
            at, phase, x, y = events.pop(0)
            steps = {"down": [{"type": "pointerDown", "button": 0}], "move": [],
                     "up": [{"type": "pointerUp", "button": 0}]}[phase]
            turn, ms = replay.query(lib, session, b"", {
                "op": "scriptSession", "action": "actions", "session": script, "zoomUnit": zoom,
                "actions": [{"type": "pointer", "id": "touch1", "parameters": {"pointerType": "touch"},
                             "actions": [{"type": "pointerMove", "x": x, "y": y, "origin": "viewport"}] + steps}]},
                width, height)
            turn = take(turn, False)
            touches.append({"at": at, "phase": phase, "x": x, "y": y, "ms": round(ms, 1),
                            "changed": turn.get("changed"),
                            "error": turn.get("error") or turn.get("inputError") or turn.get("errors")})
        if script is not None and (index == 0 or (wake is not None and elapsed >= wake)):
            full = not full_sent
            turn, _ = replay.query(lib, session, b"", {
                "op": "scriptSession", "action": "presentation", "session": script,
                "ms": max(0, elapsed - clock), "full": full, "zoomUnit": zoom, "compositor": True},
                width, height)
            full_sent = full_sent or turn is not None
            turn = take(turn, full)
            if touches and touches[-1].get("after") is None and turn.get("changed") is True:
                touches[-1]["after"] = now
        request = {"cpu": False, "nativeAnimation": True, "animationTime": now, "checks": False,
                   "zoomUnit": zoom, "timelineMs": elapsed}
        if animated is not None:
            request["animated"] = animated
        if commands is not None:
            request["commands"] = commands
        replay.render(lib, session, document, request, width, height)
    return touches


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lib")
    ap.add_argument("--html", default=os.path.join(HERE, "pages", "foafnaut-ident-sound-noconv.html"))
    ap.add_argument("--seconds", type=float, default=25.5)
    ap.add_argument("--step", type=int, default=25)
    args = ap.parse_args()
    parser_cases()
    if args.lib:
        touches = frame_loop(args.lib, args.html, args.seconds, args.step)
        for t in touches:
            if t["phase"] != "move":
                print("touch: " + json.dumps(t, sort_keys=True))
        moves = [t for t in touches if t["phase"] == "move"]
        print("drag moves: %d, changed %d" % (len(moves), sum(1 for t in moves if t["changed"] is True)))
        errors = [t for t in touches if t["error"]]
        check("every scripted touch event was sent (%d events)" % len(touches),
              len(touches) == len(touch_script.parse(SPEC)[0]), str(len(touches)))
        check("no touch turn answers an error", not errors, json.dumps(errors[:3]))
        check("a move of the drag at 21 s changes the page (the eyes follow the pointer)",
              any(t["changed"] is True for t in moves), "no move turn says changed")
        tap = [t for t in touches if t["at"] in (24000, 24080)]
        check("the tap at 24 s changes the page (in its turns or a presentation turn after it)",
              any(t["changed"] is True or t.get("after") is not None for t in tap), json.dumps(tap))
    n_fail = RESULTS.count(False)
    print("%d pass, %d fail (out of %d)" % (RESULTS.count(True), n_fail, len(RESULTS)))
    sys.stdout.flush()
    os._exit(1 if n_fail else 0)


if __name__ == "__main__":
    main()

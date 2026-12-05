#!/usr/bin/env python3
"""Replay the phone's cancellation wire through the existing Lean pointerCancel contract.

    python3 tools/ios/test_touch_cancel.py --lib /path/to/libweb-render.so

Four fresh sessions replay the phone's touch1 action wire at scales 1 and 3,
with and without pointer capture.
A cancelled press must report pointercancel/touchcancel, release capture, and
produce neither pointerup nor click nor form navigation. A later raw pointerUp
must be inert, and a fresh tap must still click and submit the form.

This tests the host request through the real engine. It does not execute UIKit
callbacks, compile Objective-C, draw a GPU frame, or claim a device result.
"""

import argparse
import importlib.util
import json
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
RESULTS = []
PREFIX = "touch-cancel:"
SUBMIT_URL = "https://example.test/touch-cancel-submitted"


def check(name, ok, detail=""):
    RESULTS.append(bool(ok))
    print(("PASS " if ok else "FAIL ") + name + ("" if ok or not detail else ": " + detail))


def page(capture):
    capture_handler = (
        'button.addEventListener("pointerdown", e => button.setPointerCapture(e.pointerId));'
        if capture else ""
    )
    return ("""<!doctype html><meta charset=utf-8>
<style>body{margin:0}button{display:block;width:160px;height:48px;margin:0;padding:0}</style>
<form action=""" + json.dumps(SUBMIT_URL) + """ method=get>
<button id=target type=submit>Submit</button></form>
<script>
const button = document.getElementById('target');
for (const type of ['pointerdown','pointermove','pointerup','pointercancel',
                    'touchstart','touchend','touchcancel','click',
                    'gotpointercapture','lostpointercapture']) {
  button.addEventListener(type, event => console.log('touch-cancel:' + event.type));
}
""" + capture_handler + "</script>").encode()


def request(script, zoom, steps):
    return {
        "op": "scriptSession", "action": "actions", "session": script, "zoomUnit": zoom,
        "actions": [{"type": "pointer", "id": "touch1",
                     "parameters": {"pointerType": "touch"}, "actions": steps}],
    }


def touch_step(kind):
    move = {"type": "pointerMove", "x": 20, "y": 20, "origin": "viewport"}
    if kind == "cancel":
        return [{"type": "pointerCancel"}]
    return [move, {"type": "pointerDown" if kind == "down" else "pointerUp", "button": 0}]


def events(turn):
    return [line[len(PREFIX):] for line in turn.get("logs", [])
            if isinstance(line, str) and line.startswith(PREFIX)]


def engine_cases(path):
    spec = importlib.util.spec_from_file_location("touch_cancel_replay", HERE / "replay-frame-loop.py")
    replay = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(replay)
    lib = replay.load(path)
    for scale in (1, 3):
        for capture in (False, True):
            name = "scale %d, capture %s" % (scale, capture)
            size, zoom = (240 * scale, 160 * scale), 100 * scale
            session = lib.web_session_new()
            if not session:
                raise RuntimeError("could not create engine session")

            def query(html, fields):
                turn, _ = replay.query(lib, session, html, fields, *size)
                if turn is None or turn.get("error") or turn.get("inputError") or turn.get("errors"):
                    raise RuntimeError("%s: engine refused %s: %s" %
                                       (name, fields.get("action"), json.dumps(turn)))
                return turn

            try:
                start = query(page(capture), {
                    "op": "scriptSession", "action": "start", "engine": "bubblepop",
                    "url": "https://example.test/touch-cancel", "width": size[0],
                    "height": size[1], "zoomUnit": zoom, "instructionsPerMs": 7000,
                })
                script = start["session"]
                query(b"", {"op": "scriptSession", "action": "presentation", "session": script,
                            "ms": 0, "full": True, "zoomUnit": zoom, "compositor": True})

                down = query(b"", request(script, zoom, touch_step("down")))
                check(name + ": press reaches the button without navigation",
                      events(down).count("pointerdown") == 1
                      and events(down).count("touchstart") == 1 and not down.get("navigate"),
                      json.dumps(down))

                cancelled = query(b"", request(script, zoom, touch_step("cancel")))
                cancelled_events = events(cancelled)
                check(name + ": cancellation dispatches cancel events without move, release or click",
                      cancelled_events.count("pointercancel") == 1
                      and cancelled_events.count("touchcancel") == 1
                      and not any(event in cancelled_events
                                  for event in ("pointermove", "pointerup", "touchend", "click"))
                      and not cancelled.get("navigate")
                      and not cancelled.get("clickHref") and not cancelled.get("clickDefault"),
                      json.dumps(cancelled))
                check(name + ": cancellation releases an active pointer capture",
                      cancelled_events.count("lostpointercapture") == int(capture),
                      repr(cancelled_events))

                stale_up = query(b"", request(script, zoom, [{"type": "pointerUp", "button": 0}]))
                check(name + ": a later raw release is inert after cancel",
                      not events(stale_up) and not stale_up.get("navigate")
                      and not stale_up.get("clickHref") and not stale_up.get("clickDefault"),
                      json.dumps(stale_up))

                again = query(b"", request(script, zoom, touch_step("down")))
                released = query(b"", request(script, zoom, touch_step("up")))
                navigation = released.get("navigate") or {}
                check(name + ": a fresh tap still releases, clicks and submits",
                      events(again).count("pointerdown") == 1
                      and events(released).count("pointerup") == 1
                      and events(released).count("touchend") == 1
                      and events(released).count("click") == 1
                      and navigation.get("url", "").rstrip("?") == SUBMIT_URL,
                      json.dumps(released))
            finally:
                lib.web_session_free(session)


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--lib", required=True, help="matching native engine library")
    args = parser.parse_args()
    engine_cases(args.lib)
    failed = sum(not result for result in RESULTS)
    print("%d passed, %d failed" % (len(RESULTS) - failed, failed))
    return int(failed != 0)


if __name__ == "__main__":
    sys.exit(main())

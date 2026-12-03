#!/usr/bin/env python3
"""Linux test of the scale rule of the iPhone host (`-BubblePopAnimationScale`), against the
native engine library. No Xcode.

Usage (after `labs/demos/foafnaut/build-web-render.sh --native`):

    python3 tools/ios/test_replay_scale.py --lib labs/demos/foafnaut/.build/web-render/engines/libweb-render.so

1. `tools/ios/replay-frame-loop.py --host-rule phone` on `tools/ios/fixtures/css-finite-animation.html`
   at scale 3 with a fixed step: the first frame is drawn at the screen's zoom unit 300 (no reply
   yet); every reply while an animation runs gives 200; the frames after the first such reply, up
   to the end frame (the first reply that says nothing moves; it shows the end state at 200), are
   at 200; then one frame at 300, and after it no tick makes a render call. The run shows every
   change (exit 0).
2. The same run with `--animation-scale 0`: every frame at 300, and no reply has `nextZoomUnit`.
3. Pixels: a frame drawn at zoom unit 200 by a session that started at 300 with the rule fields
   is the same as the frame of a session of a host of scale 2 at the same time (CPU pixel sections
   and GPU scene sections byte for byte). Only the request's `zoomUnit` changes; no new drawing code.
Prints "N pass, M fail (out of T)" and exits 1 on a failure.
"""
import argparse
import importlib.util
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPLAY = os.path.join(HERE, "replay-frame-loop.py")
PAGE = os.path.join(HERE, "fixtures", "css-finite-animation.html")
RESULTS = []


def check(name, ok, detail=""):
    ok = bool(ok)
    RESULTS.append(ok)
    print(("PASS " if ok else "FAIL ") + name + ("" if ok else "  " + detail))


def run_replay(lib, *extra):
    r = subprocess.run([sys.executable, REPLAY, "--lib", lib, "--html", PAGE, "--points", "402x778",
                        "--scale", "3", "--frames", "80", "--step", "50", "--host-rule", "phone"]
                       + list(extra), capture_output=True, text=True)
    lines = [json.loads(line) for line in r.stdout.splitlines() if line.startswith("{")]
    return r.returncode, [x for x in lines if "frame" in x], r.stderr


def scale_rule(lib):
    rc, ticks, err = run_replay(lib)
    check("scale rule: replay exits 0 (no tick hides a change)", rc == 0, err[-600:])
    drawn = [t for t in ticks if "renderMs" in t]
    check("scale rule: the first frame is at the screen's zoom unit 300",
          drawn and drawn[0]["zoomUnit"] == 300, str(drawn[:1]))
    moving = [i for i, t in enumerate(drawn) if t.get("nativeAnimation") is True]
    check("scale rule: frames with a running animation exist", len(moving) > 5, str(len(moving)))
    if not moving:
        return
    check("scale rule: every reply with a running animation gives nextZoomUnit 200",
          all(drawn[i].get("nextZoomUnit") == 200 for i in moving),
          str([drawn[i].get("nextZoomUnit") for i in moving]))
    # The frame after the first reply that said 200, up to the frame whose reply first says that
    # nothing moves (it shows the end state, still at 200: the reply before it said 200).
    first = next(i for i, t in enumerate(drawn) if t.get("nextZoomUnit") == 200)
    end = next((i for i in range(first, len(drawn)) if drawn[i].get("nativeAnimation") is not True), None)
    check("scale rule: an end frame exists", end is not None)
    if end is None:
        return
    during = drawn[first + 1:end + 1]
    check("scale rule: every frame after the first reply of 200, up to the end frame, is at 200",
          during and all(t["zoomUnit"] == 200 for t in during),
          str(sorted({t["zoomUnit"] for t in during})))
    check("scale rule: the end frame's reply gives nextZoomUnit 300",
          drawn[end].get("nextZoomUnit") == 300, str(drawn[end]))
    after = drawn[end + 1:]
    check("scale rule: exactly one frame after the end frame, at 300, with no animation",
          len(after) == 1 and after[0]["zoomUnit"] == 300 and after[0].get("nextZoomUnit") == 300
          and after[0].get("nativeAnimation") is not True, str(after))
    if after:
        index = ticks.index(after[0])
        rest = ticks[index + 1:]
        check("scale rule: after that frame no tick makes a render call",
              rest and all("tick" in t for t in rest), str(rest[:3]))
    check("scale rule: the summary names the rule", "scale rule animationZoomUnit 200" in err, err[-400:])


def rule_off(lib):
    rc, ticks, err = run_replay(lib, "--animation-scale", "0")
    drawn = [t for t in ticks if "renderMs" in t]
    check("rule off: exit 0, every frame at 300, no nextZoomUnit",
          rc == 0 and drawn and all(t["zoomUnit"] == 300 and t.get("nextZoomUnit") is None for t in drawn),
          str(sorted({(t["zoomUnit"], t.get("nextZoomUnit")) for t in drawn})))


def pixels(lib_path):
    spec = importlib.util.spec_from_file_location("replay_frame_loop", REPLAY)
    replay = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(replay)
    lib = replay.load(lib_path)
    document = open(PAGE, "rb").read()
    pw, ph = 402, 778

    def frame(start_zoom, draw_zoom, rule, at_ms):
        session = lib.web_session_new()
        sw, sh = pw * start_zoom // 100, ph * start_zoom // 100
        start, _ = replay.query(lib, session, document, {
            "op": "scriptSession", "action": "start", "engine": "bubblepop", "url": "about:blank",
            "width": sw, "height": sh, "zoomUnit": start_zoom}, sw, sh)
        clock = (start or {}).get("clock", 0) or 0
        dw, dh = pw * draw_zoom // 100, ph * draw_zoom // 100
        turn, _ = replay.query(lib, session, b"", {
            "op": "scriptSession", "action": "presentation", "session": start["session"], "ms": 0,
            "full": True, "zoomUnit": start_zoom, "compositor": True}, sw, sh)
        request = {"cpu": True, "nativeAnimation": True, "animationTime": at_ms, "checks": False,
                   "zoomUnit": draw_zoom, "timelineMs": clock + at_ms}
        for key in ("animated", "commands"):
            if isinstance((turn or {}).get(key), list):
                request[key] = turn[key]
        if rule:
            request.update({"screenZoomUnit": start_zoom, "animationZoomUnit": draw_zoom})
        header, sections, _ = replay.render_raw(lib, session, document, request, dw, dh)
        lib.web_session_free(session)
        return header, sections

    for at in (700, 1200):
        ha, sa = frame(200, 200, False, at)
        hb, sb = frame(300, 200, True, at)
        same_head = {k: v for k, v in hb.items() if k != "nextZoomUnit"} == ha
        check("pixels at %d ms: the frame at 200 with the rule fields equals a scale-2 host's frame" % at,
              same_head and sa == sb and len(sa) > 0,
              "head %s, sections %s against %s" % (same_head, [len(x) for x in sa], [len(x) for x in sb]))
        check("pixels at %d ms: only the reply to the request with the rule fields has nextZoomUnit" % at,
              "nextZoomUnit" not in ha and isinstance(hb.get("nextZoomUnit"), int), str(hb.get("nextZoomUnit")))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lib", required=True)
    args = parser.parse_args()
    scale_rule(args.lib)
    rule_off(args.lib)
    pixels(args.lib)
    n_fail = RESULTS.count(False)
    print("%d pass, %d fail (out of %d)" % (RESULTS.count(True), n_fail, len(RESULTS)))
    sys.exit(1 if n_fail else 0)


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Linux test of the still windows of stage S1 (section 9.28.6 of
docs/designissues/2026-12-03-bubblepopview-frame-path.md; issue
https://github.com/danbri/factoidal-core/issues/1389, steady frame): the render reply's
`stillUntilMs` and the presentation turn's `stillKept`, against the native engine library. No Xcode.

Each case is a page made from one template: two CSS animations on inline SVG that give windows (a
`step-end` boil of 720 ms with keyframes at 0, 33.3 and 66.6%, and a hold: motion in the first 10%
of each second, then two keyframes with one value), and one more thing that a window must not hide.
`tools/ios/replay-frame-loop.py --host-rule phone --still-until --still-pixels 12` runs it, 3 s at
one tick each 34 ms: a tick in a window makes no render call; the run counts the ticks whose
compositor values differ from those of the last drawn frame (exit 1 when there is one), and at up
to 12 such ticks it renders the CPU picture of the last drawn request and of the tick's request and
compares them byte for byte.

Cases. For each: the replay exits 0, no tick in a window has values that differ, no picture differs.
  base        windows happen: ticks in a window > 0, pictures compared > 0
  raf         a requestAnimationFrame loop writes the DOM in each frame: no tick in a window, no
              turn with stillKept (each turn runs a script; `WebScripts.scriptWake` ends a window
              at the next animation frame)
  timer       a timer at 1 s writes a colour: no reply before the timer has a window past it
              (`scriptWake`), the turn of the timer has no stillKept, and the tick of it is drawn
  transition  a timer at 800 ms starts a CSS transition of 1 s (linear): no reply from 834 to
              1,766 ms has a window
  hover       a pointer moves onto an element with a `:hover` rule at 700 ms: the tick of the
              input makes a render call (an input ends a window)
  caret       a focused text input: windows happen and the pictures in them are the same (the
              engine draws no caret blink)
  media       a `video` with a poster and an `audio` with controls: windows happen and the
              pictures in them are the same (the engine draws the poster only)
  smil        an SVG `animate` that runs: no reply has a window
  iframe      a `srcdoc` child frame: no reply has a window
  scroll      a render request that moves the scroll (`nativeScrollCommand`, `wheelMotion`) has no
              window; the same request without them has one
  late load   the replay's host rule (`still_same_request`): a request with a new `images`,
              `heldImages`, `fontData`, `resources` or `commands` field, or another zoom unit, ends
              the window; a request that differs only in `timelineMs` and `animationTime` does not
  absent      a render request without `stillWindow` has no `stillUntilMs` (the reply of before),
              and a presentation turn without it has no `stillKept`

Usage (after `labs/demos/foafnaut/build-web-render.sh --native`):
    python3 tools/ios/test_still_window.py --lib labs/demos/foafnaut/.build/web-render/engines/libweb-render.so
Prints one line for each check and "N pass, M fail (out of T)". Exit code 1 on a fail.
"""
import argparse
import importlib.util
import json
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
REPLAY = os.path.join(HERE, "replay-frame-loop.py")
RESULTS = []

TEMPLATE = """<!doctype html>
<html><head><meta charset="utf-8"><title>Still windows: %(name)s</title>
<style>
html,body{margin:0;background:#f4efe6;font:16px sans-serif}
svg{display:block;width:402px;height:201px}
.boil{animation:boil 720ms step-end infinite}
@keyframes boil{0%%{transform:translate(0px,0px)}33.3%%{transform:translate(3px,1px)}66.6%%{transform:translate(-2px,3px)}}
.hold{animation:hold 1s linear infinite}
@keyframes hold{0%%{transform:translate(0px,0px)}10%%{transform:translate(40px,0px)}100%%{transform:translate(40px,0px)}}
#hot{width:160px;height:60px;background:#888}
#hot:hover{background:#c33}
</style></head><body>
<svg viewBox="0 0 400 200" xmlns="http://www.w3.org/2000/svg">
<rect class="boil" x="40" y="40" width="80" height="60" rx="8" fill="#3fa35b"/>
<rect class="hold" x="200" y="40" width="80" height="60" fill="#7a4fc2"/>
</svg>
%(extra)s
</body></html>
"""

POSTER = ("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' width='120' height='80'%3E"
          "%3Crect width='120' height='80' fill='%23345'/%3E%3C/svg%3E")

CASES = {
    "base": "",
    "raf": """<div id="n">0</div><script>
var k=0;function f(){document.getElementById('n').textContent=String(++k);requestAnimationFrame(f)}
requestAnimationFrame(f);</script>""",
    "timer": """<div id="t" style="width:60px;height:30px;background:#36c"></div><script>
setTimeout(function(){document.getElementById('t').style.background='#c63'},1000);</script>""",
    "transition": """<div id="tr" style="width:40px;height:40px;background:#393;transition:transform 1s linear"></div>
<script>setTimeout(function(){document.getElementById('tr').style.transform='translate(200px,0px)'},800);</script>""",
    "hover": """<div id="hot"></div>""",
    "caret": """<input id="i" value="abc" style="font-size:20px"><script>document.getElementById('i').focus();</script>""",
    "media": """<video width="120" height="80" poster="%s" src="none.mp4"></video>
<audio src="none.mp3" controls></audio>""" % POSTER,
    "smil": """<svg width="120" height="40" viewBox="0 0 120 40" xmlns="http://www.w3.org/2000/svg">
<rect width="20" height="20" fill="#c33"><animate attributeName="x" from="0" to="100" dur="2s"
repeatCount="indefinite"/></rect></svg>""",
    "iframe": """<iframe srcdoc="<p style='margin:0'>child</p>" width="160" height="40"></iframe>""",
}

HOVER_ACTIONS = [{"atMs": 700, "actions": [{"type": "pointer", "id": "mouse1",
                                             "parameters": {"pointerType": "mouse"},
                                             "actions": [{"type": "pointerMove", "x": 60, "y": 230,
                                                          "origin": "viewport"}]}]}]


def check(name, ok, detail=""):
    ok = bool(ok)
    RESULTS.append(ok)
    print(("PASS " if ok else "FAIL ") + name + ("" if ok else "  " + str(detail)[:800]))


def page(tmp, name):
    path = os.path.join(tmp, "still-%s.html" % name)
    with open(path, "w") as f:
        f.write(TEMPLATE % {"name": name, "extra": CASES[name]})
    return path


def run_replay(lib, html, *extra):
    r = subprocess.run([sys.executable, REPLAY, "--lib", lib, "--html", html, "--points", "402x778",
                        "--scale", "3", "--frames", "90", "--step", "34", "--host-rule", "phone",
                        "--still-until", "--still-pixels", "12"] + list(extra),
                       capture_output=True, text=True, timeout=1200)
    lines = [json.loads(line) for line in r.stdout.splitlines() if line.startswith("{")]
    summary = next((json.loads(line[len("still summary: "):]) for line in r.stderr.splitlines()
                    if line.startswith("still summary: ")), None)
    start = next((x for x in lines if x.get("stage") == "start"), {})
    return r.returncode, [x for x in lines if "frame" in x], summary, start, r.stderr


def common(name, rc, summary, err):
    check("%s: replay exits 0 (no tick hides a change)" % name, rc == 0, err[-800:])
    check("%s: a still summary is printed" % name, summary is not None, err[-800:])
    if summary is None:
        return False
    check("%s: no tick in a window has values that differ" % name, summary["stillDiffer"] == 0, summary)
    check("%s: no picture in a window differs" % name, summary["pixelsDiffer"] == 0, summary)
    return True


def replay_cases(lib, tmp):
    for name in ["base", "raf", "timer", "transition", "hover", "caret", "media", "smil", "iframe"]:
        extra = []
        if name == "hover":
            actions = os.path.join(tmp, "hover-actions.json")
            with open(actions, "w") as f:
                json.dump(HOVER_ACTIONS, f)
            extra = ["--actions", actions]
        rc, ticks, summary, start, err = run_replay(lib, page(tmp, name), *extra)
        if not common(name, rc, summary, err):
            continue
        drawn = [t for t in ticks if "renderMs" in t]
        clock0 = start.get("clock") or 0
        if name in ("base", "caret", "media"):
            # (these pages ask for no turn after the start: no audio, no timer, no frame callback;
            # `stillKept` is checked in case absent)
            check("%s: ticks in a window > 0" % name, summary["stillTicks"] > 0, summary)
            check("%s: pictures compared > 0" % name, summary["pixelChecks"] > 0, summary)
        elif name == "raf":
            check("raf: no tick in a window", summary["stillTicks"] == 0, summary)
            check("raf: no turn with stillKept", summary["stillKept"] == 0, summary)
            # (the next frame slot after the last turn's clock: at most 32 ms after the frame's time,
            # `PageEvents.nextFrame`)
            late = [t for t in drawn if t.get("stillUntilMs") is not None
                    and t["stillUntilMs"] > clock0 + t["animationTime"] + 32]
            check("raf: no window past the next frame slot", not late, late[:3])
        elif name == "timer":
            due = clock0 + 1000
            past = [t for t in drawn if t["animationTime"] + clock0 < due and t.get("stillUntilMs") is not None
                    and t["stillUntilMs"] > due]
            check("timer: no reply before the timer has a window past it", not past, past[:3])
            fired = [t for t in drawn if t.get("turn") and t["turn"].get("changed") is True]
            check("timer: the tick of the timer is drawn, its turn changed the page and has no stillKept",
                  fired and fired[0]["turn"].get("stillKept") is not True, fired[:1])
        elif name == "transition":
            moving = [t for t in drawn if 834 <= t["animationTime"] <= 1766 and t.get("stillUntilMs") is not None]
            check("transition: no reply in the transition has a window", not moving, moving[:3])
            check("transition: the ticks of the transition are drawn",
                  len([t for t in drawn if 834 <= t["animationTime"] <= 1766]) >= 25,
                  [t["animationTime"] for t in drawn])
        elif name == "hover":
            inputs = [t for t in drawn if t.get("inputs")]
            check("hover: the tick of the input makes a render call", len(inputs) == 1, inputs)
        elif name in ("smil", "iframe"):
            # SMIL: `WebDocument.render` gives no field while a SMIL value runs (`animating`);
            # a child frame: `compositedFrame` gives none while the page has one (`leanFrames`)
            with_window = [t for t in drawn if t.get("stillUntilMs") is not None]
            check("%s: no reply has a window" % name, not with_window, with_window[:3])
            check("%s: no tick in a window" % name, summary["stillTicks"] == 0, summary)


def direct_cases(lib_path, tmp):
    spec = importlib.util.spec_from_file_location("replay_frame_loop", REPLAY)
    rp = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(rp)
    lib = rp.load(lib_path)
    session = lib.web_session_new()
    doc = open(page(tmp, "base"), "rb").read()
    w, h = 1206, 2334
    start, _ = rp.query(lib, session, doc, {"op": "scriptSession", "action": "start", "engine": "bubblepop",
                                            "url": "about:blank", "width": w, "height": h, "zoomUnit": 300},
                        w, h)
    sid, clock = start["session"], start.get("clock") or 0
    commands = start.get("commands")

    def turn(ms, still):
        req = {"op": "scriptSession", "action": "presentation", "session": sid, "ms": ms, "zoomUnit": 300,
               "full": False, "compositor": True}
        if still:
            req["stillWindow"] = True
        reply, _ = rp.query(lib, session, b"", req, w, h)
        return reply or {}

    def frame(at, **fields):
        req = {"cpu": False, "nativeAnimation": True, "layoutSections": True, "animationTime": at - clock,
               "checks": False, "zoomUnit": 300, "timelineMs": at}
        if commands is not None:
            req["commands"] = commands
        req.update(fields)
        head, _, _ = rp.render(lib, session, doc, req, w, h)
        return head

    # turns and frames to 600 ms: the hold is then in its second keyframe interval (one value), the
    # boil in a step
    t1 = turn(100, True)
    frame(clock + 100, stillWindow=True)
    turn(200, True)
    frame(clock + 300, stillWindow=True)
    t2 = turn(300, True)
    at = clock + 600
    with_window = frame(at, stillWindow=True)
    check("scroll: a render with stillWindow at rest has stillUntilMs",
          isinstance(with_window.get("stillUntilMs"), int) and with_window["stillUntilMs"] > at, with_window)
    check("scroll: a render that moves the scroll (wheelMotion) has no stillUntilMs",
          "stillUntilMs" not in frame(at, stillWindow=True, nativeScroll=True, wheelMotion=3))
    check("scroll: a render with a scroll command has no stillUntilMs",
          "stillUntilMs" not in frame(at, stillWindow=True, nativeScroll=True, nativeScrollCommand=2))
    check("absent: a render without stillWindow has no stillUntilMs", "stillUntilMs" not in frame(at))
    check("absent: a presentation with stillWindow that changes nothing says stillKept",
          t2.get("stillKept") is True, {k: t2.get(k) for k in ("changed", "instructions", "stillKept")})
    t3 = turn(10, False)
    check("absent: a presentation without stillWindow has no stillKept", "stillKept" not in t3, t3.get("stillKept"))
    check("absent: the first presentation (no compositor snapshot before it) has no stillKept",
          "stillKept" not in t1, t1.get("stillKept"))
    lib.web_session_free(session)
    # the host rule of the replay (`still_same_request`): an image, font or resource that arrives
    # late is a field of the render request, so a request with it does not stay in the window
    drawn = {"cpu": False, "nativeAnimation": True, "zoomUnit": 300, "timelineMs": 1000, "animationTime": 900}
    later = dict(drawn, timelineMs=1016, animationTime=916)
    check("late load: a request that differs only in its times stays in the window",
          rp.still_same_request(later, drawn))
    for field, value in (("images", [{"url": "a.png"}]), ("heldImages", [1]), ("fontData", [{"family": "x"}]),
                         ("resources", [{"url": "s.css"}]), ("commands", []), ("zoomUnit", 200)):
        check("late load: a request with a new %s ends the window" % field,
              not rp.still_same_request(dict(later, **{field: value}), drawn))


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--lib", required=True, help="the engine library (libweb-render.so)")
    args = ap.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        direct_cases(args.lib, tmp)
        replay_cases(args.lib, tmp)
    passed = sum(RESULTS)
    print("%d pass, %d fail (out of %d)" % (passed, len(RESULTS) - passed, len(RESULTS)))
    return 0 if passed == len(RESULTS) else 1


if __name__ == "__main__":
    sys.exit(main())

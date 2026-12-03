#!/usr/bin/env python3
"""BubblePopView frame loop plus touches, as tools/ios/BubblePopView.m (branch wip/ios-audio) sends them.

touchesBegan: one scriptSession 'actions' turn: pointerMove(x,y, viewport) + pointerDown button 0,
touch source 'touch1'. touchesEnded: pointerMove + pointerUp. Each turn's reply goes through takeTurn
(nextWake, clock, animated, commands, logs). Frames: presentation turn when the clock reaches nextWake,
then a binary render. Optional --png FRAME writes a CPU render of that frame.

usage: VW=1206 VH=2334 FOAFNAUT_AUDIO_SINK=wav:out.wav touch-replay.py --lib SO --html PAGE [--tap X,Y@MS ...]
       [--drag X1,Y1>X2,Y2@MS+DUR ...] [--taps "TEXT"] [--seconds S] [--png-at MS --png OUT]

--tap, --drag and --taps take the grammar of the launch argument -BubblePopTaps (tools/ios/touch_script.py):
a tap is down and up 80 ms apart; a drag is down, a pointer move each 16 ms on the line, up at MS+DUR.
"""
import argparse, ctypes, json, struct, sys, time, importlib.util

spec = importlib.util.spec_from_file_location('r', __import__('os').path.join(__import__('os').path.dirname(__file__), 'replay-frame-loop.py'))
r = importlib.util.module_from_spec(spec); spec.loader.exec_module(r)

ap = argparse.ArgumentParser()
ap.add_argument('--lib', required=True); ap.add_argument('--html', required=True)
ap.add_argument('--tap', action='append', default=[], help='X,Y@MS (CSS px, ms after start); down and up 80 ms apart')
ap.add_argument('--drag', action='append', default=[], help='X1,Y1>X2,Y2@MS+DUR; moves each 16 ms, up at MS+DUR')
ap.add_argument('--taps', help='a -BubblePopTaps text: items X,Y@MS or X1,Y1>X2,Y2@MS+DUR with ; between')
ap.add_argument('--seconds', type=float, default=6)
ap.add_argument('--png-at', type=int, action='append', default=[]); ap.add_argument('--png-prefix')
ap.add_argument('--verbose', action='store_true')
a = ap.parse_args()

lib = r.load(a.lib); sess = lib.web_session_new()
doc = open(a.html, "rb").read(); import os; W, H, Z = int(os.environ.get("VW","1206")), int(os.environ.get("VH","2622")), 300
def q(html, req): return r.query(lib, sess, html, req, W, H)

st, ms = q(doc, {"op": "scriptSession", "action": "start", "engine": "bubblepop", "url": "about:blank",
                 "width": W, "height": H, "zoomUnit": Z})
st = st or {}
sid = st.get('session'); commands = st.get('commands'); clock = st.get('clock', 0) or 0; init = clock
print(json.dumps({"stage": "start", "ms": round(ms, 1), "session": sid, "logs": st.get('logs'),
                  "errors": st.get('errors'), "error": st.get('error')}), flush=True)
wake = None; animated = None

def take(turn, label):
    global wake, clock, animated, commands
    if not turn: print(label, 'no reply'); return
    wake = turn.get('nextWake'); clock = turn.get('clock', clock)
    if isinstance(turn.get('animated'), list): animated = turn['animated']
    if isinstance(turn.get('commands'), list): commands = turn['commands']
    extra = {k: turn[k] for k in ("logs","errors","error","changed","nextWake","clock") if k in turn}; extra["animatedLen"]=len(turn.get("animated") or [])
    if extra or a.verbose: print(json.dumps({"turn": label, **extra}), flush=True)

def pointer(steps, x, y, label):
    acts = [{"type": "pointerMove", "x": x, "y": y, "origin": "viewport"}] + steps
    t, ms = q(b"", {"op": "scriptSession", "action": "actions", "session": sid, "zoomUnit": Z,
                    "actions": [{"type": "pointer", "id": "touch1", "parameters": {"pointerType": "touch"}, "actions": acts}]})
    print(json.dumps({"action": label, "x": x, "y": y, "ms": round(ms, 1)}), flush=True)
    take(t, label)

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import touch_script
items = a.tap + a.drag + ([a.taps] if a.taps else [])
try:
    events = [(at, kind, x, y) for at, kind, x, y in touch_script.parse(';'.join(items))[0]] if items else []
except ValueError as e:
    sys.exit('touch-replay: refused: %s' % e)
pngs = sorted(a.png_at)

t0 = time.perf_counter(); index = 0
while True:
    now = int((time.perf_counter() - t0) * 1e3)
    if now > a.seconds * 1000: break
    while events and events[0][0] <= now:
        _, kind, x, y = events.pop(0)
        if kind == 'down': pointer([{"type": "pointerDown", "button": 0}], x, y, 'touchesBegan')
        elif kind == 'move': pointer([], x, y, 'touchesMoved')
        else: pointer([{"type": "pointerUp", "button": 0}], x, y, 'touchesEnded')
    elapsed = now + init
    if index == 0 or (wake is not None and elapsed >= wake):
        t, _ = q(b"", {"op": "scriptSession", "action": "presentation", "session": sid,
                       "ms": max(0, elapsed - clock), "full": True, "zoomUnit": Z})
        take(t, 'presentation')
    req = {"cpu": False, "nativeAnimation": True, "animationTime": now, "checks": False, "zoomUnit": Z}
    if animated is not None: req["animated"] = animated
    if commands is not None: req["commands"] = commands
    if pngs and now >= pngs[0]:
        at = pngs.pop(0)
        header, sections, _ = r.render_raw(lib, sess, doc, dict(req, cpu=True), W, H)
        hd = {k: v for k, v in header.items() if k != 'wgsl'}
        json.dump(hd, open(f"{a.png_prefix}-{at}.json", 'w'))
        for k, d in enumerate(sections): open(f"{a.png_prefix}-{at}.{k}.bin", 'wb').write(d)
        print(json.dumps({"png": at, "header": {k: v for k, v in hd.items() if not isinstance(v, (list, dict))}}), flush=True)
    else:
        r.render(lib, sess, doc, req, W, H)
    index += 1

ar, _ = q(b"", {"op": "audioRuns"})
print(json.dumps({"frames": index, "audioRuns": ar})[:1500], flush=True)
lib.web_session_free(sess)

#!/usr/bin/env python3
"""The audio render keeps ahead of the output when the render is slowed
(https://github.com/danbri/factoidal-core/issues/1528: "a bit crunchy" on the moto g06).

Usage (after `labs/demos/foafnaut/build-web-render.sh --native`; Linux, needs `taskset`):

    python3 tools/ios/test_audio_slow_render.py \
        --lib labs/demos/foafnaut/.build/web-render/engines/libweb-render.so [--busy 3]

A child process plays the ident page with sound (`dangerouslyPermitAudio`) for `--ticks`
presentation turns of `--step` ms on the `null` sink (formal/lean4/ffi/audio_sink.c: a consumer
thread that takes 256 frames each period at the sample rate, and after a late period takes the
missed periods at once, as a device output does after a late callback). The child and `--busy`
processes that spin are pinned to one CPU with `taskset`, so the render task gets about
1 / (busy + 1) of it and its quanta come late. At 1 s, 2 s and at the end the child reads op
`audioRuns`: the ring's under-runs (a read of the output that found fewer frames than it asked
for), the frames kept ahead and the fewest frames ahead.

Check: no ring under-run after the first second (`--warmup`, the time to the first full target).
The AAudio part (device under-runs, the adaptive device buffer, late callbacks) runs only on a
device; on Linux the `deviceXruns`, `lateCallbacks`, `callbacks`, `deviceBuffer` fields are 0.
Exit 0 when the check holds, else 1.
"""
import argparse
import json
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
POINTS = (402, 778)
FIELDS = ("written", "read", "underruns", "silent", "keepAhead", "maxAsk", "deviceXruns",
          "lateCallbacks", "callbacks", "deviceBuffer", "burst", "sinkError")


def say(stage, **fields):
    print(json.dumps(dict(stage=stage, **fields)), flush=True)


def child(lib_path, html, ticks, step):
    import importlib.util
    spec = importlib.util.spec_from_file_location("replay_frame_loop", os.path.join(HERE, "replay-frame-loop.py"))
    replay = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(replay)
    lib = replay.load(lib_path)
    document = open(html, "rb").read()
    width, height = POINTS
    session = lib.web_session_new()
    start, _ = replay.query(lib, session, document, {
        "op": "scriptSession", "action": "start", "engine": "bubblepop", "url": "about:blank",
        "width": width, "height": height, "zoomUnit": 100, "instructionsPerMs": 7000,
        "dangerouslyPermitAudio": True}, width, height)
    start = start or {}
    script, commands = start.get("session"), start.get("commands")
    t0 = time.monotonic()
    marks = {1.0, 2.0}
    index = 0
    # Wall time paces the turns (a page as a host runs it), not the tick count.
    while index < ticks:
        if script is not None:
            turn, _ = replay.query(lib, session, b"", {
                "op": "scriptSession", "action": "presentation", "session": script,
                "ms": step if index else 0, "full": index == 0, "zoomUnit": 100, "compositor": True},
                width, height)
            turn = turn or {}
            if isinstance(turn.get("commands"), list):
                commands = turn["commands"]
        request = {"cpu": False, "nativeAnimation": True, "animationTime": index * step, "checks": False,
                   "zoomUnit": 100, "timelineMs": index * step}
        if commands is not None:
            request["commands"] = commands
        replay.render(lib, session, document, request, width, height)
        index += 1
        wall = time.monotonic() - t0
        for m in sorted(marks):
            if wall >= m:
                marks.discard(m)
                runs, _ = replay.query(lib, session, b"", {"op": "audioRuns"}, width, height)
                say("mark", wall=round(wall, 3), items=[{k: i.get(k) for k in FIELDS} for i in (runs or {}).get("items", [])])
        ahead = index * step / 1000.0 - (time.monotonic() - t0)
        if ahead > 0:
            time.sleep(ahead)
    runs, _ = replay.query(lib, session, b"", {"op": "audioRuns"}, width, height)
    say("end", wall=round(time.monotonic() - t0, 3),
        items=[{k: i.get(k) for k in FIELDS} for i in (runs or {}).get("items", [])],
        windows=[i.get("window") for i in (runs or {}).get("items", [])])
    replay.query(lib, session, b"", {"op": "audioEnd"}, width, height)
    lib.web_session_free(session)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lib", required=True)
    ap.add_argument("--html", default=os.path.join(HERE, "pages", "foafnaut-ident-sound-noconv.html"))
    ap.add_argument("--ticks", type=int, default=400)
    ap.add_argument("--step", type=int, default=25)
    ap.add_argument("--busy", type=int, default=3, help="processes that spin on the same CPU")
    ap.add_argument("--cpu", default="0")
    ap.add_argument("--warmup", type=float, default=1.0)
    ap.add_argument("--limit", type=float, default=600.0)
    ap.add_argument("--child", action="store_true", help=argparse.SUPPRESS)
    args = ap.parse_args()
    if args.child:
        child(args.lib, args.html, args.ticks, args.step)
        sys.stdout.flush()
        os._exit(0)
    env = dict(os.environ)
    env["FOAFNAUT_AUDIO_SINK"] = "null"
    env.pop("FOAFNAUT_SOUND", None)
    spinners = [subprocess.Popen(["taskset", "-c", args.cpu, sys.executable, "-c", "while True: pass"])
                for _ in range(args.busy)]
    try:
        cmd = ["taskset", "-c", args.cpu, sys.executable, os.path.abspath(__file__), "--child", "--lib", args.lib,
               "--html", args.html, "--ticks", str(args.ticks), "--step", str(args.step)]
        proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, env=env, text=True,
                              timeout=args.limit)
    finally:
        for p in spinners:
            p.kill()
    stages = [json.loads(l) for l in proc.stdout.splitlines() if l.startswith("{")]
    for s in stages:
        print(json.dumps(s))
    first = next((s for s in stages if s["stage"] == "mark" and s["wall"] >= args.warmup and s["items"]), None)
    end = next((s for s in stages if s["stage"] == "end"), None)
    if first is None or end is None or not end["items"]:
        print("FAIL no audio run was measured (exit %s)" % proc.returncode)
        print("0 pass, 1 fail (out of 1)")
        return 1
    before = sum(i.get("underruns") or 0 for i in first["items"])
    after = sum(i.get("underruns") or 0 for i in end["items"])
    print("busy %d on CPU %s: ring under-runs %d at %.1f s, %d at the end (%.1f s); new after the warm-up: %d"
          % (args.busy, args.cpu, before, first["wall"], after, end["wall"], after - before))
    ok = after - before == 0
    print(("PASS" if ok else "FAIL") + " no ring under-run after the warm-up with a slowed render")
    print("%d pass, %d fail (out of 1)" % (1 if ok else 0, 0 if ok else 1))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())

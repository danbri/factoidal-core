#!/usr/bin/env python3
"""Op `audioEnd` and `web_session_free` of a session with a running audio task return, and in time
(https://github.com/danbri/factoidal-core/issues/1384, sound in BubblePopView and audio plan cost).

Usage (after `labs/demos/foafnaut/build-web-render.sh --native`):

    FOAFNAUT_AUDIO_SINK=null python3 tools/ios/test_audio_end_hang.py \
        --lib labs/demos/foafnaut/.build/web-render/engines/libweb-render.so [--ticks 1600]

A child process starts a `scriptSession` with `dangerouslyPermitAudio` on the ident page with
sound and runs `--ticks` presentation turns and render calls of `--step` ms of page time (default
1,600 of 25 ms: 40 s of page time). Then it reads op `audioRuns` (the measures of each run: sink
frames written and read, underruns, plans made, plan time median and highest, the most nodes and
connections of the graph), sends op `audioEnd` and calls `web_session_free`, and prints one JSON line
at each stage with the wall time of each call.

Checks (one test):
- an audio run was found;
- `audioEnd` and `web_session_free` return before the parent's `--limit` (default 600 s for the
  whole child);
- `audioEnd` takes at most `--end-ms` (default 2,000 ms).
Exit 0 when all hold, else 1.

History: until the commits of issue 1384 this was an expected failure. With the library built
from sources before cef16762b, `audioEnd` did not return in 30 s or 60 s. Stacks of the stopped
child (gdb, 2026-12-03, Linux, sink null): the engine thread waited in `WebAudioRun.endAll` ->
`endRun` -> `IO.wait` on the run task, and the run task was in `RenderSide.applyBatch` ->
`applyOp` -> `Render.Plan.of` -> `Graph.order` -> `mutedIds` -> `Graph.reach`: the plan was made
again for each graph op, at a cost that grew faster than the node count.

Fix: the audio plan cost commits of branch `wip/1384-audio-plan-cost` (38c07acda: the live edges of
`mutedIds` once for each graph; e1f2e1fcb: the cycle pass once per edge list; 058ab608d:
`inEdgesOf` in one pass), merged for phone build 7 (00c3d3300, 99dfcd7aa). The test was not run on
a library of each commit, so the fix is named from the stacks and the history, not from a bisect.
Results that changed the test to a check: 3 of 3 runs pass on the library of commit 39654b52a
(build 10, 2026-12-04, load 3.4 to 3.6, 9.4 to 9.7 s each, with the earlier 80-tick default).
"""
import argparse
import json
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ISSUE = "https://github.com/danbri/factoidal-core/issues/1384"
POINTS = (402, 778)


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
    script, commands, clock = start.get("session"), start.get("commands"), start.get("clock", 0) or 0
    say("started", session=script is not None)
    t_loop = time.monotonic()
    for index in range(ticks):
        elapsed = index * step + clock
        if script is not None:
            turn, _ = replay.query(lib, session, b"", {
                "op": "scriptSession", "action": "presentation", "session": script,
                "ms": step if index else 0, "full": index == 0, "zoomUnit": 100, "compositor": True},
                width, height)
            turn = turn or {}
            if isinstance(turn.get("commands"), list):
                commands = turn["commands"]
        request = {"cpu": False, "nativeAnimation": True, "animationTime": index * step, "checks": False,
                   "zoomUnit": 100, "timelineMs": elapsed}
        if commands is not None:
            request["commands"] = commands
        replay.render(lib, session, document, request, width, height)
        if (index + 1) * step in (2000, 10000, 30000):
            # op audioRuns resets each run's `window`: the window is from the last read to now
            answer, _ = replay.query(lib, session, b"", {"op": "audioRuns"}, width, height)
            say("window", pageMs=(index + 1) * step, wallSeconds=round(time.monotonic() - t_loop, 3),
                items=(answer or {}).get("items", []))
    loop_s = time.monotonic() - t_loop
    answer, _ = replay.query(lib, session, b"", {"op": "audioRuns"}, width, height)
    items = (answer or {}).get("items", [])
    say("audioRuns", runs=len(items), items=items, loopSeconds=round(loop_s, 3))
    if not items:
        return
    say("audioEnd-call")
    t0 = time.monotonic()
    replay.query(lib, session, b"", {"op": "audioEnd"}, width, height)
    say("audioEnd-returned", ms=round((time.monotonic() - t0) * 1000, 1))
    t0 = time.monotonic()
    lib.web_session_free(session)
    say("free-returned", ms=round((time.monotonic() - t0) * 1000, 1))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lib", required=True)
    ap.add_argument("--html", default=os.path.join(HERE, "pages", "foafnaut-ident-sound-noconv.html"))
    ap.add_argument("--limit", type=float, default=600.0)
    ap.add_argument("--ticks", type=int, default=1600)
    ap.add_argument("--step", type=int, default=25)
    ap.add_argument("--end-ms", type=float, default=2000.0)
    ap.add_argument("--child", action="store_true", help=argparse.SUPPRESS)
    args = ap.parse_args()
    if args.child:
        child(args.lib, args.html, args.ticks, args.step)
        sys.stdout.flush()
        os._exit(0)
    env = dict(os.environ)
    env.setdefault("FOAFNAUT_AUDIO_SINK", "null")
    cmd = [sys.executable, os.path.abspath(__file__), "--child", "--lib", args.lib, "--html", args.html,
           "--ticks", str(args.ticks), "--step", str(args.step)]
    proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, env=env, text=True)
    timed_out = False
    try:
        out, _ = proc.communicate(timeout=args.limit)
    except subprocess.TimeoutExpired:
        timed_out = True
        proc.kill()
        out, _ = proc.communicate()
    stages = []
    for line in out.splitlines():
        try:
            stages.append(json.loads(line))
        except ValueError:
            continue
    by = {s.get("stage"): s for s in stages}
    print("stages: " + " ".join(s.get("stage", "") for s in stages))
    for s in stages:
        if s.get("stage") == "window":
            for item in s.get("items", []):
                print("window at %d ms of page time (%.1f s wall): %s" % (
                    s["pageMs"], s["wallSeconds"], json.dumps({k: item.get(k) for k in (
                        "quanta", "renderNs", "batches", "batchMaxNs", "aheadMin", "looks", "underruns",
                        "maxAsk", "writerQos", "keepAhead", "window")})))
    runs = by.get("audioRuns", {})
    for item in runs.get("items", []):
        keys = ("written", "read", "underruns", "plans", "planMedianNs", "planMaxNs", "maxNodes",
                "maxEdges", "batches", "batchMaxNs", "firstSoundNs")
        print("run: " + json.dumps({k: item.get(k) for k in keys}))
        print("run (all fields): " + json.dumps(item))
    if "loopSeconds" in runs:
        print("replay: %d ticks of %d ms in %.1f s of wall time" % (args.ticks, args.step, runs["loopSeconds"]))
    if not runs.get("runs"):
        print("FAIL no audio run (exit %s, timed out %s)" % (proc.returncode, timed_out))
        print("0 pass, 1 fail (out of 1)")
        return 1
    if "free-returned" not in by:
        where = "audioEnd" if "audioEnd-returned" not in by else "web_session_free"
        print("FAIL %s did not return (timed out %s, limit %.0f s; %s)" % (where, timed_out, args.limit, ISSUE))
        print("0 pass, 1 fail (out of 1)")
        return 1
    end_ms = by["audioEnd-returned"]["ms"]
    print("audioEnd %.1f ms, web_session_free %.1f ms" % (end_ms, by["free-returned"]["ms"]))
    if end_ms > args.end_ms:
        print("FAIL audioEnd took %.1f ms, more than %.0f ms (%s)" % (end_ms, args.end_ms, ISSUE))
        print("0 pass, 1 fail (out of 1)")
        return 1
    print("1 pass, 0 fail (out of 1)")
    return 0


if __name__ == "__main__":
    sys.exit(main())

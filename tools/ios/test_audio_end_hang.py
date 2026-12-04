#!/usr/bin/env python3
"""Check: op `audioEnd` and `web_session_free` of a session with a running audio task return
(https://github.com/danbri/factoidal-core/issues/1384, sound in BubblePopView).

Usage (after `labs/demos/foafnaut/build-web-render.sh --native`):

    FOAFNAUT_AUDIO_SINK=null python3 tools/ios/test_audio_end_hang.py \
        --lib labs/demos/foafnaut/.build/web-render/engines/libweb-render.so [--limit 60]

A child process starts a `scriptSession` with `dangerouslyPermitAudio` on the ident page with
sound, runs presentation turns and render calls until op `audioRuns` answers a run, then sends op
`audioEnd` and calls `web_session_free`. It prints one line at each stage. The parent stops the
child after `--limit` seconds.

- The child ends both: PASS. Exit 0.
- The child stops in `audioEnd` or `web_session_free`: FAIL (the hang of issue 1384 is back).
  Exit 1.
- The child ends with no audio run, or crashes: FAIL. Exit 1.

History. Until 2026-12-04 this was an expected failure. Stacks of the stopped child (gdb,
2026-12-03, Linux, sink null): the engine thread waited in `WebAudioRun.endAll` -> `endRun` ->
`IO.wait` on the run task. The run task did not wait: it was in `RenderSide.applyBatch` ->
`applyOp` -> `Render.Plan.of` -> `Graph.order` -> `mutedIds` -> `Graph.reach`
(L4Factoidal/WebAudio/Graph.lean). The plan was made again for each graph op (codes 176 to 178),
and `mutedIds` called `mutedNodes g` for each node, so the cost grew faster than the node count,
and the run task fell behind the ops that the page sent.

Fix: the audio plan cost commits of branch `wip/1384-audio-plan-cost` (38c07acda: the live edges of
`mutedIds` once for each graph; e1f2e1fcb: the cycle pass once per edge list; 058ab608d:
`inEdgesOf` in one pass), merged for phone build 7 (00c3d3300, 99dfcd7aa). These commits are later
than the commit that added this test (d692fa908) and change the functions that the stacks named.
The test was not run on a library of each commit, so the fix is named from the stacks and the
history, not from a bisect. Results that changed the test to a check: 3 of 3 runs pass on the
library of commit 39654b52a (build 10, 2026-12-04, load 3.4 to 3.6, 9.4 to 9.7 s each); the
build 9 library and the opacity slot library also pass.
"""
import argparse
import json
import os
import subprocess
import sys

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
    runs = 0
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
        answer, _ = replay.query(lib, session, b"", {"op": "audioRuns"}, width, height)
        items = (answer or {}).get("items", [])
        runs = len(items)
    say("audioRuns", runs=runs, items=items)
    if not runs:
        return
    say("audioEnd-call")
    replay.query(lib, session, b"", {"op": "audioEnd"}, width, height)
    say("audioEnd-returned")
    lib.web_session_free(session)
    say("free-returned")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lib", required=True)
    ap.add_argument("--html", default=os.path.join(HERE, "pages", "foafnaut-ident-sound-noconv.html"))
    ap.add_argument("--limit", type=float, default=60.0)
    ap.add_argument("--ticks", type=int, default=80)
    ap.add_argument("--step", type=int, default=25)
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
    names = [s.get("stage") for s in stages]
    runs = next((s.get("runs", 0) for s in stages if s.get("stage") == "audioRuns"), 0)
    print("stages: " + " ".join(n for n in names if n))
    if not runs:
        print("FAIL no audio run before audioEnd (exit %s, timed out %s); the test reproduces nothing"
              % (proc.returncode, timed_out))
        return 1
    if "free-returned" in names:
        print("PASS audioEnd and web_session_free returned (%s)" % ISSUE)
        print("1 pass, 0 fail (out of 1)")
        return 0
    if timed_out:
        where = "audioEnd" if "audioEnd-returned" not in names else "web_session_free"
        print("FAIL %s did not return in %.0f s: the hang of %s is back" % (where, args.limit, ISSUE))
        print("0 pass, 1 fail (out of 1)")
        return 1
    print("FAIL the child ended at stage %s with exit %s" % (names[-1] if names else "none", proc.returncode))
    return 1


if __name__ == "__main__":
    sys.exit(main())

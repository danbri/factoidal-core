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
both runs are printed.

Expected failure: that check fails today on the ident sound page (layout render calls at ticks 4
and 8, reason valueStart:transform), https://github.com/danbri/factoidal-core/issues/1391. It
prints XFAIL while it fails. When it passes, it prints FAIL ("unexpected pass") and the run fails:
then remove the mark (make it a real check) and update the issue.

Prints "N pass, M fail, K expected failures (out of T)" and exits 1 on a failure.
"""
import argparse
import importlib.util
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
RESULTS = []  # "pass", "fail", "xfail"
ISSUE = "https://github.com/danbri/factoidal-core/issues/1391"


def check(name, ok, detail=""):
    ok = bool(ok)
    RESULTS.append("pass" if ok else "fail")
    print(("PASS " if ok else "FAIL ") + name + ("" if ok else "  " + detail))


def xfail(name, ok, detail=""):
    """A shortfall of issue 1391: XFAIL while it fails; FAIL when it passes."""
    if ok:
        RESULTS.append("fail")
        print("FAIL unexpected pass: %s: remove the expected-failure mark and make it a real check (%s)"
              % (name, ISSUE))
    else:
        RESULTS.append("xfail")
        print("XFAIL %s (%s)  %s" % (name, ISSUE, detail))


def frame_class(work):
    work = work or {}
    if work.get("layouts", 0) > 0:
        return "layout"
    if work.get("paintOnly", 0) > 0:
        return "paint"
    if work.get("kept", 0) > 0:
        return "same"
    return "other"


def progress(*parts):
    print("# %.1f s " % (time.perf_counter() - T0) + " ".join(str(p) for p in parts), file=sys.stderr, flush=True)


T0 = time.perf_counter()


def run(replay, lib, document, ticks, step, every_full, zoom, points=(402, 778)):
    width, height = points[0] * zoom // 100, points[1] * zoom // 100
    session = lib.web_session_new()
    start, _ = replay.query(lib, session, document, {
        "op": "scriptSession", "action": "start", "engine": "bubblepop", "url": "about:blank",
        "width": width, "height": height, "zoomUnit": zoom, "instructionsPerMs": 7000,
        "dangerouslyPermitAudio": True}, width, height)
    start = start or {}
    progress("start", sorted(start.keys())[:12])
    script = start.get("session")
    commands = start.get("commands")
    clock = start.get("clock", 0) or 0
    initial = clock
    wake, animated, full_sent, last_audio = None, None, False, None
    taken, answer_bytes = 0, 0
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
            if isinstance(turn.get("audio"), list):
                last_audio = turn["audio"]
            if isinstance(turn.get("animated"), list):
                animated = turn["animated"]
            if isinstance(turn.get("commands"), list):
                answer_bytes += len(json.dumps(turn["commands"]))
            if isinstance(turn.get("commands"), list) and (every_full or turn_changed or full):
                commands = turn["commands"]
                taken += 1
        request = {"cpu": False, "nativeAnimation": True, "animationTime": index * step, "checks": False,
                   "zoomUnit": zoom, "timelineMs": elapsed}
        if animated is not None:
            request["animated"] = animated
        if commands is not None:
            request["commands"] = commands
        replay.query(lib, session, b"", {"op": "frameWork", "reset": True}, width, height)
        replay.render(lib, session, document, request, width, height)
        work, _ = replay.query(lib, session, b"", {"op": "frameWork", "reset": True}, width, height)
        progress("tick", index, frame_class(work), "turn changed", turn_changed)
        rows.append({"tick": index, "turnChanged": turn_changed, "class": frame_class(work)})
    # The sound fields of the host's record: the last turn's `audio`, and op `audioRuns` (the sink
    # counters). The session is not freed: on 2026-12-03 (Linux, FOAFNAUT_AUDIO_SINK=null) op
    # `audioEnd` and web_session_free of a session with a running audio task did not return, so the
    # test leaves its sessions and ends with os._exit.
    runs, _ = replay.query(lib, session, b"", {"op": "audioRuns"}, width, height)
    rows.append({"commandsTaken": taken, "commandBytes": answer_bytes})
    return rows, {"audio": last_audio, "audioRuns": runs}


def summary(rows):
    out = {}
    for r in rows:
        if "commandsTaken" in r:
            out["turn answers"] = {"commands taken": r["commandsTaken"], "commands JSON bytes": r["commandBytes"]}
            continue
        key = "first call" if r["tick"] == 0 else "after unchanged turn" if r["turnChanged"] is False else (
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
    old, _ = run(replay, lib, document, args.ticks, args.step, True, args.zoom)
    new, sound = run(replay, lib, document, args.ticks, args.step, False, args.zoom)
    print("full on every turn: " + json.dumps(summary(old), sort_keys=True))
    print("full on the first turn: " + json.dumps(summary(new), sort_keys=True))
    print("sound: " + json.dumps(sound, sort_keys=True))
    check("op audioRuns answers at least one run with the sink counters read, underruns, silent",
          any(all(k in item for k in ("read", "underruns", "silent"))
              for item in (sound["audioRuns"] or {}).get("items", [])), json.dumps(sound)[:400])
    print("note: the turn answers %s an `audio` field (WebScripts.audioJson is on main from 52d916d9a)"
          % ("have" if isinstance(sound["audio"], list) else "do not have"))
    new = [r for r in new if "tick" in r]
    unchanged = [r for r in new if r["turnChanged"] is False]
    check("the run has turns that changed nothing", len(unchanged) > 0, str(summary(new)))
    # The first render call of a session has no layout to keep: it is a layout call in any case.
    bad = [r["tick"] for r in unchanged if r["class"] == "layout" and r["tick"] > 0]
    xfail("full on the first turn: no render call after a turn that changed nothing (but the first) is a layout call",
          not bad, "ticks %s" % bad[:20])
    n_fail = RESULTS.count("fail")
    print("%d pass, %d fail, %d expected failures (out of %d)"
          % (RESULTS.count("pass"), n_fail, RESULTS.count("xfail"), len(RESULTS)))
    sys.stdout.flush()
    sys.stderr.flush()
    os._exit(1 if n_fail else 0)


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
""""Sound: off" gives no sound at the audio sink; "Sound: on" gives the page's sound
(https://github.com/danbri/factoidal-core/issues/1528, the sound setting on every platform).

Usage (after `labs/demos/foafnaut/build-web-render.sh --native`):

    python3 tools/ios/test_sound_setting.py \
        --lib labs/demos/foafnaut/.build/web-render/engines/libweb-render.so

Each case runs in a child process with the sink `wav:FILE` (formal/lean4/ffi/audio_sink.c: the
frames that the consumer took, silence included, in a binary32 WAV file). The child starts a
`scriptSession` with `dangerouslyPermitAudio` on the ident page with sound, runs `--ticks`
presentation turns of `--step` ms, reads op `audioRuns` (the record: `sound` names the value that
applies and where it came from) and op `sound`, ends the runs (op `audioEnd`) and frees the session,
so the WAV header has its final sizes.

Cases:
1. launch off: FOAFNAUT_SOUND=off. The WAV file has frames and every sample is 0.0; the record says
   `"sound":"off"`, `"from":"launch"`.
2. launch on: FOAFNAUT_SOUND=on. The WAV file has a sample that is not 0.0; the record says
   `"sound":"on"`, `"from":"launch"`.
3. saved off: no launch option; op `{"op":"sound","sound":"off"}` before the start (what a host
   sends from the saved Settings value). Every sample is 0.0; `"from":"saved"`.
4. launch on wins over saved off: FOAFNAUT_SOUND=on and op sound off. A sample is not 0.0.
5. a bad value: op `{"op":"sound","sound":"loud"}` gives an error, not a change.
6. a change while the sound plays: no launch option; op sound off at the middle tick. The first
   half of the WAV file has a sample that is not 0.0; its last quarter is all 0.0 (the setting
   reaches the running task: `WebAudioRun.setSound`).
The theorem for the Lean side is `L4Factoidal.WebAudio.Sound.gate_off_silent`.
Exit 0 when all pass, else 1.
"""
import argparse
import json
import os
import struct
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
POINTS = (402, 778)


def say(stage, **fields):
    print(json.dumps(dict(stage=stage, **fields)), flush=True)


def child(lib_path, html, ticks, step, saved, switch):
    import importlib.util
    spec = importlib.util.spec_from_file_location("replay_frame_loop", os.path.join(HERE, "replay-frame-loop.py"))
    replay = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(replay)
    lib = replay.load(lib_path)
    document = open(html, "rb").read()
    width, height = POINTS
    session = lib.web_session_new()
    if saved:
        answer, _ = replay.query(lib, session, b"", {"op": "sound", "sound": saved}, width, height)
        say("soundSet", answer=answer)
    start, _ = replay.query(lib, session, document, {
        "op": "scriptSession", "action": "start", "engine": "bubblepop", "url": "about:blank",
        "width": width, "height": height, "zoomUnit": 100, "instructionsPerMs": 7000,
        "dangerouslyPermitAudio": True}, width, height)
    start = start or {}
    script, commands = start.get("session"), start.get("commands")
    for index in range(ticks):
        if switch and index == ticks // 2:
            answer, _ = replay.query(lib, session, b"", {"op": "sound", "sound": switch}, width, height)
            say("switched", answer=answer)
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
    runs, _ = replay.query(lib, session, b"", {"op": "audioRuns"}, width, height)
    say("audioRuns", runs=(runs or {}).get("runs"), sound=(runs or {}).get("sound"),
        items=[{k: i.get(k) for k in ("written", "read", "firstSoundNs", "sinkError")} for i in (runs or {}).get("items", [])])
    bad, _ = replay.query(lib, session, b"", {"op": "sound", "sound": "loud"}, width, height)
    after, _ = replay.query(lib, session, b"", {"op": "sound"}, width, height)
    say("badValue", answer=bad, after=after)
    replay.query(lib, session, b"", {"op": "audioEnd"}, width, height)
    lib.web_session_free(session)
    say("done")


def wav_samples(path):
    """The binary32 samples of the data chunk (the 58-byte header of audio_sink.c)."""
    with open(path, "rb") as f:
        data = f.read()
    if len(data) < 58 or data[50:54] != b"data":
        return None
    size = struct.unpack_from("<I", data, 54)[0]
    body = data[58:58 + size]
    return struct.unpack("<%df" % (len(body) // 4), body[:len(body) // 4 * 4])


def run_case(args, name, launch, saved, switch=None):
    work = tempfile.mkdtemp(prefix="sound-setting-")
    wav = os.path.join(work, "out.wav")
    env = dict(os.environ)
    env["FOAFNAUT_AUDIO_SINK"] = "wav:" + wav
    env.pop("FOAFNAUT_SOUND", None)
    if launch:
        env["FOAFNAUT_SOUND"] = launch
    cmd = [sys.executable, os.path.abspath(__file__), "--child", "--lib", args.lib, "--html", args.html,
           "--ticks", str(args.ticks), "--step", str(args.step), "--saved", saved or "",
           "--switch", switch or ""]
    proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, env=env, text=True,
                          timeout=args.limit)
    stages = {}
    for line in proc.stdout.splitlines():
        try:
            s = json.loads(line)
            stages[s.get("stage")] = s
        except ValueError:
            continue
    samples = wav_samples(wav) if os.path.exists(wav) else None
    nonzero = sum(1 for v in samples if v != 0.0) if samples else 0
    record = stages.get("audioRuns", {})
    print("%s: record sound=%s runs=%s items=%s; WAV %s samples, %d not 0.0" % (
        name, json.dumps(record.get("sound")), record.get("runs"), json.dumps(record.get("items")),
        "no" if samples is None else len(samples), nonzero))
    return stages, samples, nonzero


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lib", required=True)
    ap.add_argument("--html", default=os.path.join(HERE, "pages", "foafnaut-ident-sound-noconv.html"))
    ap.add_argument("--limit", type=float, default=300.0)
    ap.add_argument("--ticks", type=int, default=120)
    ap.add_argument("--step", type=int, default=25)
    ap.add_argument("--saved", default="", help=argparse.SUPPRESS)
    ap.add_argument("--switch", default="", help=argparse.SUPPRESS)
    ap.add_argument("--child", action="store_true", help=argparse.SUPPRESS)
    args = ap.parse_args()
    if args.child:
        child(args.lib, args.html, args.ticks, args.step, args.saved, args.switch)
        sys.stdout.flush()
        os._exit(0)
    passed, failed = 0, 0

    def check(ok, what):
        nonlocal passed, failed
        print(("PASS " if ok else "FAIL ") + what)
        if ok:
            passed += 1
        else:
            failed += 1

    def sound_of(stages):
        return (stages.get("audioRuns", {}).get("sound") or {})

    st, samples, nonzero = run_case(args, "launch off", "off", None)
    check(bool(samples) and nonzero == 0, "launch off: the sink took frames and every sample is 0.0")
    check(sound_of(st).get("sound") == "off" and sound_of(st).get("from") == "launch"
          and sound_of(st).get("label") == "Sound: off", "launch off: the record says Sound: off, from the launch option")
    bad = st.get("badValue", {})
    check("sound" not in (bad.get("answer") or {}) and (bad.get("after") or {}).get("sound") == "off",
          "a sound value other than on or off is refused and changes nothing")

    st, samples, nonzero = run_case(args, "launch on", "on", None)
    check(bool(samples) and nonzero > 0, "launch on: the page's sound reaches the sink")
    check(sound_of(st).get("sound") == "on" and sound_of(st).get("from") == "launch",
          "launch on: the record says Sound: on, from the launch option")

    st, samples, nonzero = run_case(args, "saved off", None, "off")
    check(bool(samples) and nonzero == 0, "saved off (op sound): every sample is 0.0")
    check(sound_of(st).get("sound") == "off" and sound_of(st).get("from") == "saved",
          "saved off: the record says Sound: off, from the saved setting")

    st, samples, nonzero = run_case(args, "launch on, saved off", "on", "off")
    check(bool(samples) and nonzero > 0, "the launch option wins over the saved setting")

    st, samples, nonzero = run_case(args, "off while playing", None, None, "off")
    n = len(samples or ())
    first = sum(1 for v in (samples or ())[:n // 2] if v != 0.0)
    last = sum(1 for v in (samples or ())[n * 3 // 4:] if v != 0.0)
    print("off while playing: %d not 0.0 in the first half, %d in the last quarter" % (first, last))
    check(n > 0 and first > 0 and last == 0 and (st.get("switched", {}).get("answer") or {}).get("sound") == "off",
          "a change while the sound plays silences the rest at once")

    print("%d pass, %d fail (out of %d)" % (passed, failed, passed + failed))
    return 0 if failed == 0 else 1


if __name__ == "__main__":
    sys.exit(main())

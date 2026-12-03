#!/usr/bin/env python3
"""The version rule of buffers sent once (https://github.com/danbri/factoidal-core/issues/1387).

Usage (after `labs/demos/foafnaut/build-web-render.sh --native`):

    python3 tools/ios/test_audio_buffer_version.py \
        --lib labs/demos/foafnaut/.build/web-render/engines/libweb-render.so

A page with an OfflineAudioContext of 4 frames starts three AudioBufferSourceNodes from one
AudioBuffer: the first after getChannelData() and a fill with 1; the second after
copyToChannel() with 2 (a write after the first acquired the content); the third after a write of
4 through an array that getChannelData() gave after the second start. The Web Audio "acquire the
content" rule says each node plays what the buffer held at its start(), so the render is
1 + 2 + 4 = 7 in each frame. The write of 100 through the array taken before the first start()
(that array was detached when the content was acquired) does not change the render.

Prints one line for each check and "N pass, M fail (out of T)"; exit 1 on a failure.
"""
import argparse
import importlib.util
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))

PAGE = b"""<!doctype html><meta charset=utf-8><body><script>
const ctx = new OfflineAudioContext(1, 4, 44100);
const buf = new AudioBuffer({ length: 4, sampleRate: 44100 });
const early = buf.getChannelData(0);
early.fill(1);
const a = new AudioBufferSourceNode(ctx, { buffer: buf }); a.connect(ctx.destination); a.start();
early.fill(100);
buf.copyToChannel(new Float32Array([2, 2, 2, 2]), 0);
const b = new AudioBufferSourceNode(ctx); b.buffer = buf; b.connect(ctx.destination); b.start();
buf.getChannelData(0).fill(4);
const c = new AudioBufferSourceNode(ctx); c.buffer = buf; c.connect(ctx.destination); c.start();
ctx.startRendering().then(r => console.log('rendered ' + JSON.stringify(Array.from(r.getChannelData(0)))));
</script>"""

RESULTS = []


def check(name, ok, detail=""):
    RESULTS.append(ok)
    print("%s %s%s" % ("PASS" if ok else "FAIL", name, ("  " + detail) if detail else ""))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lib", required=True)
    args = ap.parse_args()
    spec = importlib.util.spec_from_file_location("replay_frame_loop", os.path.join(HERE, "replay-frame-loop.py"))
    replay = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(replay)
    lib = replay.load(args.lib)
    session = lib.web_session_new()
    start, _ = replay.query(lib, session, PAGE, {
        "op": "scriptSession", "action": "start", "engine": "bubblepop", "url": "file:///version.html",
        "width": 64, "height": 64, "instructionsPerMs": 1000000000, "full": True}, 64, 64)
    start = start or {}
    logs = list(start.get("logs", []))
    errors = list(start.get("errors", []))
    script = start.get("session")
    for _ in range(50):
        if any(l.startswith("rendered") for l in logs) or script is None:
            break
        turn, _ = replay.query(lib, session, b"", {"op": "scriptSession", "action": "advance", "session": script,
                                                   "ms": 10, "full": True}, 64, 64)
        turn = turn or {}
        logs += turn.get("logs", [])
        errors += turn.get("errors", [])
    check("the page ran with no error", not errors, "; ".join(errors)[:300])
    rendered = [l for l in logs if l.startswith("rendered")]
    values = json.loads(rendered[0][len("rendered "):]) if rendered else None
    check("each node plays the content at its start(): 1 + 2 + 4 in each frame", values == [7, 7, 7, 7],
          json.dumps(values))
    n = {True: RESULTS.count(True), False: RESULTS.count(False)}
    print("%d pass, %d fail (out of %d)" % (n[True], n[False], len(RESULTS)))
    return 0 if n[False] == 0 else 1


if __name__ == "__main__":
    sys.exit(main())

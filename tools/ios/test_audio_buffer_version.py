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

Two more pages check the bound of the context's table (64 buffers, 2^24 samples): 65 buffers of 1
sample put in one context, then a node on the first buffer (which the bound removed) starts again; and
one buffer above 2^24 samples, which the table keeps although it is above the bound. Both must render the
right samples.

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

# 65 buffers of 1 sample in one context: buffer 0 holds 1, the others 0. A node on buffer 0 starts first;
# the 65th put removes buffer 0 from the table; a second node on buffer 0 starts. Frame 0 is 1 + 1.
BOUND_ENTRIES = b"""<!doctype html><meta charset=utf-8><body><script>
const ctx = new OfflineAudioContext(1, 4, 44100);
const bufs = Array.from({ length: 65 }, (_, i) => { const b = new AudioBuffer({ length: 1, sampleRate: 44100 }); b.getChannelData(0)[0] = i === 0 ? 1 : 0; return b; });
for (const b of bufs) { const n = new AudioBufferSourceNode(ctx, { buffer: b }); n.connect(ctx.destination); n.start(); }
const again = new AudioBufferSourceNode(ctx, { buffer: bufs[0] }); again.connect(ctx.destination); again.start();
ctx.startRendering().then(r => console.log('rendered ' + JSON.stringify(Array.from(r.getChannelData(0)))));
</script>"""

# One buffer of 2^24 + 1 samples (above the bound of the table); its first 4 samples are 5, 6, 7, 8.
BOUND_SAMPLES = b"""<!doctype html><meta charset=utf-8><body><script>
const ctx = new OfflineAudioContext(1, 4, 44100);
const big = new AudioBuffer({ length: 16777217, sampleRate: 44100 });
big.copyToChannel(new Float32Array([5, 6, 7, 8]), 0);
const n = new AudioBufferSourceNode(ctx, { buffer: big }); n.connect(ctx.destination); n.start();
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

    def run(page):
        session = lib.web_session_new()
        start, _ = replay.query(lib, session, page, {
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
        rendered = [l for l in logs if l.startswith("rendered")]
        return errors, (json.loads(rendered[0][len("rendered "):]) if rendered else None)

    for name, page, want in [
            ("each node plays the content at its start(): 1 + 2 + 4 in each frame", PAGE, [7, 7, 7, 7]),
            ("65 buffers of 1 sample, then the first buffer again: frame 0 is 1 + 1", BOUND_ENTRIES, [2, 0, 0, 0]),
            ("a buffer of 2^24 + 1 samples plays its first samples", BOUND_SAMPLES, [5, 6, 7, 8])]:
        errors, values = run(page)
        check(name + " (no page error)", not errors, "; ".join(errors)[:300])
        check(name, values == want, json.dumps(values))
    n = {True: RESULTS.count(True), False: RESULTS.count(False)}
    print("%d pass, %d fail (out of %d)" % (n[True], n[False], len(RESULTS)))
    return 0 if n[False] == 0 else 1


if __name__ == "__main__":
    sys.exit(main())

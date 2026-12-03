#!/usr/bin/env python3
"""Buffers sent once do not change the sound (https://github.com/danbri/factoidal-core/issues/1387).

Usage (after `labs/demos/foafnaut/build-web-render.sh --native`):

    # two engines: every rendered sample must be equal
    python3 tools/ios/test_audio_buffer_share_output.py --lib NEW.so --reference-lib OLD.so
    # one engine: the rendered samples must equal the stored ones
    python3 tools/ios/test_audio_buffer_share_output.py --lib NEW.so
    # write the stored values (from the reference engine)
    python3 tools/ios/test_audio_buffer_share_output.py --lib OLD.so --write-expected

The pages render with an OfflineAudioContext. Each starts many AudioBufferSourceNodes from one
AudioBuffer, with different start times, offsets, durations, playback rates and loop settings, and
writes to the buffer between the starts (getChannelData, copyToChannel, a node whose buffer is set
before a write and that starts after it). An engine from before issue 1387 sends the samples at each
start(); an engine with the fix sends each (buffer, version) once and starts by id. The Web Audio
"acquire the content" rule says the two must render the same samples. The comparison is exact: the
binary32 bits of every sample of every channel.

Stored values: tools/ios/audio_buffer_share_expected.json (sha256 of the little-endian binary32
samples, channel after channel, and the sample count, for each page).

Prints one line for each check and "N pass, M fail (out of T)"; exit 1 on a failure.
"""
import argparse
import hashlib
import importlib.util
import json
import os
import struct
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
EXPECTED = os.path.join(HERE, "audio_buffer_share_expected.json")

# Shared script part: render, then log each channel as JSON (binary32 values are exact in JSON).
RENDER = b"""
ctx.startRendering().then(r => {
  for (let ch = 0; ch < r.numberOfChannels; ch++) console.log('ch' + ch + ' ' + JSON.stringify(Array.from(r.getChannelData(ch))));
  console.log('rendered ' + r.numberOfChannels + ' ' + r.length);
});
</script>"""

# 24 sources from one stereo buffer of 1,500 frames, in a context of 2 channels and 6,000 frames.
# Each row: when (s), offset (s), duration (s or -1), playbackRate, loop, loopStart, loopEnd, then a
# write to the buffer after the start (0 none, 1 refill, 2 copyToChannel, 3 one sample by
# getChannelData).
MANY = b"""<!doctype html><meta charset=utf-8><body><script>
const ctx = new OfflineAudioContext(2, 6000, 44100);
const buf = new AudioBuffer({ numberOfChannels: 2, length: 1500, sampleRate: 44100 });
function fill(k) {
  for (let ch = 0; ch < 2; ch++) {
    const d = buf.getChannelData(ch);
    for (let i = 0; i < d.length; i++) d[i] = Math.sin((i + 1) * (ch + 1) * 0.013 * k) * 0.125 + ((i * 7 + k) % 11) / 400;
  }
}
fill(1);
const rows = [
  [0, 0, -1, 1, false, 0, 0, 0], [0.001, 0.002, 0.01, 1, false, 0, 0, 1], [0.0123, 0, -1, 0.5, false, 0, 0, 0],
  [0.02, 0.005, 0.02, 2, false, 0, 0, 2], [0.003, 0, 0.1, 1, true, 0.001, 0.004, 0], [0.025, 0.01, 0.03, 1.5, true, 0, 0, 3],
  [0.05, 0, -1, 0.75, false, 0, 0, 1], [0.04, 0.03, -1, 1.25, true, 0.005, 0.02, 0], [0.0001, 0, 0.0005, 1, false, 0, 0, 2],
  [0.07, 0.001, 0.05, 3, true, 0.002, 0.003, 0], [0.09, 0, -1, 0.25, false, 0, 0, 3], [0.011, 0.033, 0.008, 1, false, 0, 0, 0],
  [0.06, 0.0005, 0.04, 1, true, 0.01, 0.03, 1], [0.033, 0, -1, 1.1, false, 0, 0, 0], [0.081, 0.02, 0.02, 0.9, true, 0, 0.01, 2],
  [0.1, 0, -1, 1, false, 0, 0, 0], [0.0, 0.0339, -1, 1, false, 0, 0, 3], [0.015, 0.0, 0.12, 0.6, true, 0.0, 0.034, 0],
  [0.12, 0.01, 0.01, 4, false, 0, 0, 1], [0.005, 0, -1, 1, false, 0, 0, 0], [0.11, 0.002, 0.02, 1.75, true, 0.003, 0.009, 2],
  [0.09, 0, 0.03, 0.33, false, 0, 0, 0], [0.13, 0.001, -1, 1, true, 0.02, 0.025, 3], [0.02, 0, 0.002, 1, false, 0, 0, 0]];
let k = 1;
// a node whose buffer is set now and that starts after two writes: it plays the content at its start()
const late = new AudioBufferSourceNode(ctx, { buffer: buf, playbackRate: 1.3 });
late.connect(ctx.destination);
rows.forEach((r, n) => {
  const s = new AudioBufferSourceNode(ctx, { buffer: buf, playbackRate: r[3], loop: r[4], loopStart: r[5], loopEnd: r[6] });
  s.connect(ctx.destination);
  if (r[2] < 0) s.start(r[0], r[1]); else s.start(r[0], r[1], r[2]);
  if (r[7] === 1) fill(++k);
  else if (r[7] === 2) buf.copyToChannel(new Float32Array([0.5 - n / 100, -0.25, 0.125, n / 50]), n % 2, 37 * n);
  else if (r[7] === 3) buf.getChannelData(1 - n % 2)[11 * n] = (n % 5) / 8 - 0.25;
  if (n === 9) late.start(0.017, 0.001);
});
""" + RENDER

# One mono buffer started 40 times with the same parameters, one write between each two starts:
# the case of the ident page (one noise buffer, many bursts), with the content changed in between.
BURSTS = b"""<!doctype html><meta charset=utf-8><body><script>
const ctx = new OfflineAudioContext(1, 8000, 44100);
const buf = new AudioBuffer({ length: 2000, sampleRate: 44100 });
let seed = 12345;
const d = buf.getChannelData(0);
for (let i = 0; i < d.length; i++) { seed = (seed * 1103515245 + 12345) % 2147483648; d[i] = seed / 2147483648 - 0.5; }
for (let n = 0; n < 40; n++) {
  const s = new AudioBufferSourceNode(ctx, { buffer: buf, playbackRate: 1 + (n % 4) / 8, loop: n % 3 === 0 });
  const g = new GainNode(ctx, { gain: 0.05 });
  s.connect(g).connect(ctx.destination);
  s.start(n * 0.004, (n % 7) * 0.001, 0.01 + (n % 5) * 0.002);
  if (n % 4 === 1) buf.getChannelData(0)[n * 13] = 0.9;
  if (n % 10 === 7) buf.copyToChannel(new Float32Array(64).fill(-0.3), 0, n * 20);
}
""" + RENDER

PAGES = [("many", "24 sources and a late one from one stereo buffer, writes between starts", MANY),
         ("bursts", "40 bursts from one mono buffer, writes between starts", BURSTS)]

RESULTS = []


def check(name, ok, detail=""):
    RESULTS.append(ok)
    print("%s %s%s" % ("PASS" if ok else "FAIL", name, ("  " + detail) if detail else ""))


def load_replay():
    spec = importlib.util.spec_from_file_location("replay_frame_loop", os.path.join(HERE, "replay-frame-loop.py"))
    replay = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(replay)
    return replay


def render(replay, lib, page):
    """(errors, channels or None, stats) of one page: the script turns until 'rendered'."""
    session = lib.web_session_new()
    start, _ = replay.query(lib, session, page, {
        "op": "scriptSession", "action": "start", "engine": "bubblepop", "url": "file:///share.html",
        "width": 64, "height": 64, "instructionsPerMs": 1000000000, "full": True}, 64, 64)
    start = start or {}
    logs = list(start.get("logs", []))
    errors = list(start.get("errors", []))
    script = start.get("session")
    for _ in range(200):
        if any(l.startswith("rendered") for l in logs) or script is None:
            break
        turn, _ = replay.query(lib, session, b"", {"op": "scriptSession", "action": "advance", "session": script,
                                                   "ms": 10, "full": True}, 64, 64)
        turn = turn or {}
        logs += turn.get("logs", [])
        errors += turn.get("errors", [])
    done = [l for l in logs if l.startswith("rendered")]
    if not done:
        return errors, None
    count = int(done[0].split()[1])
    channels = []
    for ch in range(count):
        line = [l for l in logs if l.startswith("ch%d " % ch)]
        channels.append(json.loads(line[0][len("ch%d " % ch):]) if line else None)
    return errors, channels


def render_in_child(lib_path, key):
    """`render` of page `key` with the engine `lib_path` in a child process (one engine library in
    each process: two Lean runtimes in one process are not tested)."""
    proc = subprocess.run([sys.executable, os.path.abspath(__file__), "--render-one", key, "--lib", lib_path],
                          capture_output=True, text=True, timeout=1800)
    lines = [l for l in proc.stdout.splitlines() if l.startswith("{")]
    if proc.returncode != 0 or not lines:
        return ["child exit %s: %s" % (proc.returncode, proc.stderr[-300:])], None
    out = json.loads(lines[-1])
    return out["errors"], out["channels"]


def bits(channels):
    """The little-endian binary32 bytes of all samples, channel after channel."""
    out = bytearray()
    for values in channels:
        out += struct.pack("<%df" % len(values), *values)
    return bytes(out)


def first_difference(a, b):
    for ch, (x, y) in enumerate(zip(a, b)):
        if len(x) != len(y):
            return "channel %d: %d against %d samples" % (ch, len(x), len(y))
        for i, (p, q) in enumerate(zip(x, y)):
            if struct.pack("<f", p) != struct.pack("<f", q):
                return "channel %d sample %d: %r against %r" % (ch, i, p, q)
    return "channel count %d against %d" % (len(a), len(b))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lib", required=True)
    ap.add_argument("--reference-lib")
    ap.add_argument("--write-expected", action="store_true")
    ap.add_argument("--render-one", help=argparse.SUPPRESS)
    args = ap.parse_args()
    if args.render_one:
        replay = load_replay()
        page = dict((k, p) for k, _, p in PAGES)[args.render_one]
        errors, channels = render(replay, replay.load(args.lib), page)
        print(json.dumps({"errors": errors, "channels": channels}), flush=True)
        os._exit(0)
    ref = args.reference_lib
    expected = {}
    if not args.write_expected and not ref:
        with open(EXPECTED) as f:
            expected = json.load(f)
    written = {}
    compared = 0
    for key, name, page in PAGES:
        errors, got = render_in_child(args.lib, key)
        check(name + " (no page error)", not errors and got is not None and None not in got, "; ".join(errors)[:300])
        if got is None or None in got:
            check(name, False, "no render")
            continue
        n = sum(len(c) for c in got)
        nonzero = sum(1 for c in got for v in c if v != 0)
        # a page that renders silence would compare equal with anything: require sound
        check(name + " renders sound", nonzero > n // 2, "%d of %d samples not zero" % (nonzero, n))
        digest = hashlib.sha256(bits(got)).hexdigest()
        if args.write_expected:
            written[key] = {"samples": n, "channels": len(got), "sha256": digest}
            continue
        if ref:
            rerrors, want = render_in_child(ref, key)
            ok = not rerrors and want is not None and bits(got) == bits(want)
            check(name + ": every sample equal to the reference engine (%d samples)" % n, ok,
                  "" if ok else ("; ".join(rerrors)[:300] or first_difference(got, want or [])))
        else:
            want = expected.get(key, {})
            ok = want.get("sha256") == digest and want.get("samples") == n
            check(name + ": samples equal to the stored values (%d samples)" % n, ok,
                  "" if ok else "sha256 %s, %d samples; stored %s" % (digest, n, json.dumps(want)))
        compared += n
    if args.write_expected:
        with open(EXPECTED, "w") as f:
            json.dump(written, f, indent=1)
            f.write("\n")
        print("wrote %s" % EXPECTED)
    else:
        print("samples compared: %d" % compared)
    n = {True: RESULTS.count(True), False: RESULTS.count(False)}
    print("%d pass, %d fail (out of %d)" % (n[True], n[False], len(RESULTS)))
    return 0 if n[False] == 0 else 1


if __name__ == "__main__":
    sys.exit(main())

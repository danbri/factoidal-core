#!/usr/bin/env python3
"""Render the sound track of tools/ios/pages/foafnaut-ident-with-sound.html with our engine.

The page makes its sound with Web Audio: the function `score` in its script. This tool runs
that function in Foafnaut's engine (BubblePopJS for the script, the Lean Web Audio
implementation, L4Factoidal.WebAudio, for the render) on an OfflineAudioContext. No other
browser and no other audio library takes part. The host (this script) only passes JSON to
the engine library and writes the WAV header; the samples come from the engine.

The page's script sends the rendered samples back as 16-bit PCM in Base64 lines of the
page log. The score's random numbers come from a fixed seed (2525).

    python3 tools/ios/audio/render-ident-sound.py --lib libweb-render.so [--seconds 25] \
        [--rate 48000] [--out foafnaut-ident.wav]
"""
import argparse
import base64
import ctypes
import json
import pathlib
import re
import struct
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent
PAGE = HERE.parent / "pages" / "foafnaut-ident-with-sound.html"

DRIVER = """
function encode(b) {
  var l = b.getChannelData(0), r = b.getChannelData(1), n = l.length, CH = 6000;
  for (var s = 0; s < n; s += CH) {
    var m = Math.min(CH, n - s), bytes = new Uint8Array(m * 4), j = 0;
    for (var i = s; i < s + m; i++) {
      var a = Math.max(-32768, Math.min(32767, Math.round(l[i] * 32767)));
      var c = Math.max(-32768, Math.min(32767, Math.round(r[i] * 32767)));
      bytes[j++] = a & 255; bytes[j++] = (a >> 8) & 255; bytes[j++] = c & 255; bytes[j++] = (c >> 8) & 255;
    }
    var t = '';
    for (var k = 0; k < bytes.length; k++) t += String.fromCharCode(bytes[k]);
    console.log('pcm ' + s + ' ' + btoa(t));
  }
  console.log('done ' + n);
}
var ctx = new OfflineAudioContext(2, Math.round(SECONDS * RATE), RATE);
score(ctx, ctx.destination, 0, 'full');
console.log('scored');
ctx.startRendering().then(encode, function (e) { console.log('error ' + e); });
"""


def score_source():
    """The page's RAIN table and score function, as the page has them."""
    text = PAGE.read_text()
    rain = re.search(r"var RAIN = \[.*?\];", text, re.S).group(0)
    start = text.index("function score(")
    end = text.index("svg.__score = score;")
    return rain + "\n" + text[start:end]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lib", required=True)
    ap.add_argument("--seconds", type=float, default=25)
    ap.add_argument("--rate", type=int, default=48000)
    ap.add_argument("--out", default=str(HERE / "foafnaut-ident.wav"))
    ap.add_argument("--max-turns", type=int, default=100000)
    args = ap.parse_args()

    lib = ctypes.CDLL(args.lib)
    lib.web_session_new.restype = ctypes.c_void_p
    lib.web_session_call.restype = ctypes.c_void_p
    lib.web_session_call.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p,
                                     ctypes.c_uint32, ctypes.c_uint32]
    lib.web_render_free.argtypes = [ctypes.c_void_p]
    session = lib.web_session_new()

    def call(html, request):
        p = lib.web_session_call(session, html.encode(), json.dumps(request).encode(), 800, 600)
        text = ctypes.string_at(p).decode()
        lib.web_render_free(p)
        return json.loads(text)

    script = score_source() + DRIVER.replace("SECONDS", repr(args.seconds)).replace("RATE", str(args.rate))
    page = "<!doctype html><meta charset=utf-8><body><script>\n" + script + "\n</script>"
    t0 = time.perf_counter()
    turn = call(page, {"op": "scriptSession", "action": "start", "engine": "bubblepop",
                       "url": "file:///ident.html", "width": 800, "height": 600,
                       "instructionsPerMs": 10**12})
    sid = turn.get("session")
    chunks, frames, logs = {}, None, list(turn.get("logs", []))
    errors = list(turn.get("errors", []))
    turns = 1
    while frames is None and not errors and turns < args.max_turns:
        for line in logs:
            if line.startswith("pcm "):
                _, at, data = line.split(" ", 2)
                chunks[int(at)] = base64.b64decode(data)
            elif line.startswith("done "):
                frames = int(line.split()[1])
            elif line.startswith("error"):
                errors.append(line)
            elif line == "scored":
                print(json.dumps({"stage": "scored", "s": round(time.perf_counter() - t0, 1)}), flush=True)
        if frames is not None or errors:
            break
        turn = call("", {"op": "scriptSession", "action": "advance", "session": sid, "ms": 50})
        logs = list(turn.get("logs", []))
        errors += turn.get("errors", [])
        if "error" in turn:
            errors.append(turn["error"])
        turns += 1
    if errors or frames is None:
        print(json.dumps({"errors": errors[:5], "turns": turns}), file=sys.stderr)
        return 1
    data = b"".join(chunks[k] for k in sorted(chunks))
    assert len(data) == frames * 4, (len(data), frames)
    rate = args.rate
    head = struct.pack("<4sI4s4sIHHIIHH4sI", b"RIFF", 36 + len(data), b"WAVE", b"fmt ", 16, 1, 2,
                       rate, rate * 4, 4, 16, b"data", len(data))
    pathlib.Path(args.out).write_bytes(head + data)
    peak = max(abs(v) for v in struct.unpack(f"<{len(data) // 2}h", data)) / 32767
    print(json.dumps({"out": args.out, "frames": frames, "rate": rate, "bytes": 44 + len(data),
                      "peak": round(peak, 4), "turns": turns,
                      "seconds": round(time.perf_counter() - t0, 1)}))
    return 0


if __name__ == "__main__":
    sys.exit(main())

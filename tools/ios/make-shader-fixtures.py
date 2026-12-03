#!/usr/bin/env python3
"""Write the two forms of the engine's scene shader (WGSL) as test fixtures.

The iOS host's shader test option (-BubblePopShaderTest) changes this text, and
the Rust tests in labs/demos/foafnaut/native-desktop/src/shader_test.rs check
each changed text with naga. The fixtures are copies of the engine reply, so
the tests need no Lean build.

Make them again after a change to the shader in labs/demos/foafnaut/SVG.lean:

    python3 tools/ios/make-shader-fixtures.py --lib <path>/libweb-render.so

The library is the engine that labs/demos/foafnaut/build-web-render.sh makes
(.build/web-render/engines/libweb-render.so). The script renders one page with
no opacity group (the plain form) and one page with opacity groups (the grouped
form), and writes the `wgsl` field of each frame header.
"""
import argparse
import ctypes
import json
import os
import struct
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "..", "labs", "demos", "foafnaut", "native-desktop", "tests",
                   "fixtures")
PLAIN = b"""<!doctype html><html><body style="margin:0;background:#fff">
<svg width="200" height="120"><rect x="10" y="10" width="80" height="60" fill="#36c"/>
<circle cx="140" cy="60" r="30" fill="#c63"/></svg></body></html>"""
GROUPED = b"""<!doctype html><html><body style="margin:0;background:#fff">
<svg width="200" height="120"><g opacity="0.5"><rect x="10" y="10" width="80" height="60"
fill="#36c"/><g opacity="0.5"><circle cx="140" cy="60" r="30" fill="#c63"/></g></g></svg>
</body></html>"""


def shader(lib, html, width, height):
    session = lib.web_session_new()
    if not session:
        raise SystemExit("engine did not start")
    request = {"cpu": False, "nativeAnimation": True, "animationTime": 0, "checks": False,
               "zoomUnit": 100}
    length = ctypes.c_uint32(0)
    ptr = lib.web_session_call_bin(session, html, json.dumps(request).encode(), width, height,
                                   ctypes.byref(length))
    if not ptr:
        raise SystemExit("engine returned no frame packet")
    packet = ctypes.string_at(ptr, length.value)
    lib.web_render_free(ptr)
    lib.web_session_free(session)
    _total, json_len, count = struct.unpack_from("<III", packet, 0)
    start = 12 + 4 * count
    header = json.loads(packet[start:start + json_len])
    text = header.get("wgsl")
    if not isinstance(text, str) or not text:
        raise SystemExit(f"frame header has no wgsl field (error: {header.get('error')})")
    return text


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lib", required=True, help="path to libweb-render.so or .dylib")
    ap.add_argument("--out", default=OUT)
    args = ap.parse_args()
    lib = ctypes.CDLL(args.lib)
    lib.web_session_new.restype = ctypes.c_void_p
    lib.web_session_free.argtypes = [ctypes.c_void_p]
    lib.web_session_call_bin.restype = ctypes.c_void_p
    lib.web_session_call_bin.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p,
                                         ctypes.c_uint32, ctypes.c_uint32,
                                         ctypes.POINTER(ctypes.c_uint32)]
    lib.web_render_free.argtypes = [ctypes.c_void_p]
    os.makedirs(args.out, exist_ok=True)
    plain = shader(lib, PLAIN, 200, 120)
    grouped = shader(lib, GROUPED, 200, 120)
    if "var groups:" in plain:
        raise SystemExit("the plain page gave the grouped form")
    if "var groups:" not in grouped:
        raise SystemExit("the grouped page gave the plain form")
    for name, text in (("scene-plain.wgsl", plain), ("scene-grouped.wgsl", grouped)):
        with open(os.path.join(args.out, name), "w") as f:
            f.write(text)
        print(f"{name}: {len(text)} bytes", file=sys.stderr)


if __name__ == "__main__":
    main()

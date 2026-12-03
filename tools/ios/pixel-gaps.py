#!/usr/bin/env python3
"""Gaps of the native engine library, in pixels: expected failures with their open issues.

Each case is a page, a pixel, the colour that the CSS specifications give there, and, for a gap,
the open issue. The engine draws the page once (`web_session_call_bin` with `cpu:true`; the CPU
pixels are drawn by `SVGRaster`). A case with an issue is an expected failure while the engine
draws another colour. When the engine draws the expected colour, the run FAILS ("unexpected
pass"): make the case an assertion and close the issue in the same landing. Cases with no issue
are controls: they show that the case reads the pixel that the page draws.
Conventions: skills/test-suites/SKILL.md, "Expected failures".

Usage (from the repository root, after `labs/demos/foafnaut/build-web-render.sh --native`):
    python3 tools/ios/pixel-gaps.py --lib labs/demos/foafnaut/.build/web-render/engines/libweb-render.so
Prints one line for each case and "N pass, M fail, K expected-fail (out of T)". Exit code 1 on a
fail or an unexpected pass.
"""
import argparse
import ctypes
import json
import struct
import sys

ISSUE = "https://github.com/danbri/factoidal-core/issues/"

# Tolerance for each channel: CSS Color 4 gives 127.5 for half of 255; an engine may round
# either way.
TOLERANCE = 2


def box(style):
    return ("<!doctype html><html><head><meta charset=\"utf-8\"><style>html,body{margin:0;"
            "background:#fff}div{width:40px;height:40px;background:#f00;" + style +
            "}</style></head><body><div></div></body></html>")


# (name, page, x, y, expected RGB, issue or None)
CASES = [
    ("control: an HTML box with opacity 1 is red", box("opacity:1"), 20, 20, (255, 0, 0), None),
    ("control: an HTML box with opacity 0 is not drawn", box("opacity:0"), 20, 20, (255, 255, 255), None),
    ("control: the pixel outside the box is white", box("opacity:0.5"), 60, 20, (255, 255, 255), None),
    # CSS Color 4, section 3.2: the element is drawn as a group and blended with its opacity.
    ("an HTML box with opacity 0.5, red over white, is RGB 255, 128, 128", box("opacity:0.5"), 20, 20,
     (255, 128, 128), ISSUE + "1385"),
]


def load(path):
    lib = ctypes.CDLL(path)
    lib.web_session_new.restype = ctypes.c_void_p
    lib.web_session_free.argtypes = [ctypes.c_void_p]
    lib.web_session_call_bin.restype = ctypes.c_void_p
    lib.web_session_call_bin.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p,
                                         ctypes.c_uint32, ctypes.c_uint32,
                                         ctypes.POINTER(ctypes.c_uint32)]
    lib.web_render_free.argtypes = [ctypes.c_void_p]
    return lib


def pixels(lib, html, width, height):
    """The CPU pixels (RGBA, row by row) of one render of `html`."""
    session = lib.web_session_new()
    if not session:
        raise SystemExit("engine did not start")
    length = ctypes.c_uint32(0)
    request = {"cpu": True, "checks": False, "zoomUnit": 100}
    ptr = lib.web_session_call_bin(session, html.encode(), json.dumps(request).encode(),
                                   width, height, ctypes.byref(length))
    if not ptr:
        raise SystemExit("engine returned no frame packet")
    packet = ctypes.string_at(ptr, length.value)
    lib.web_render_free(ptr)
    lib.web_session_free(session)
    _, json_len, count = struct.unpack_from("<III", packet, 0)
    lengths = struct.unpack_from(f"<{count}I", packet, 12)
    cursor = 12 + 4 * count
    header = json.loads(packet[cursor:cursor + json_len])
    cursor += json_len
    sections = []
    for n in lengths:
        sections.append(packet[cursor:cursor + n])
        cursor += n + (4 - n % 4) % 4
    if "pixelsSection" not in header:
        raise SystemExit(f"no pixelsSection in the answer: {sorted(header)} {header.get('error')}")
    return sections[header["pixelsSection"]]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lib", default="labs/demos/foafnaut/.build/web-render/engines/libweb-render.so")
    args = ap.parse_args()
    lib = load(args.lib)
    width = height = 80
    passed = failed = expected = 0
    for name, html, x, y, want, issue in CASES:
        data = pixels(lib, html, width, height)
        if len(data) != width * height * 4:
            print(f"FAIL {name}: {len(data)} pixel bytes, not {width * height * 4}")
            failed += 1
            continue
        i = (y * width + x) * 4
        got = tuple(data[i:i + 3])
        ok = all(abs(g - w) <= TOLERANCE for g, w in zip(got, want))
        if issue is None:
            if ok:
                passed += 1
                print(f"PASS {name}")
            else:
                failed += 1
                print(f"FAIL {name}: RGB {got}, expected {want}")
        elif ok:
            failed += 1
            print(f"FAIL unexpected pass: {name}: RGB {got}. Make the case an assertion and close {issue}")
        else:
            expected += 1
            print(f"XFAIL {name}: RGB {got}, expected {want} ({issue})")
    print(f"{passed} pass, {failed} fail, {expected} expected-fail (out of {len(CASES)})")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())

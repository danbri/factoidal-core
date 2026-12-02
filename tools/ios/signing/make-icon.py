#!/usr/bin/env python3
"""Draw the icons of the iOS demo apps as one family.

Every icon has the same dark blue gradient and the same bubble style (soft colour,
lighter rim, white highlight at the upper left, thin white rim line). Each demo has
its own set of bubbles, so the apps look related and are still easy to tell apart.
Add a new demo as a new entry in VARIANTS.

Standard library only, so it runs on a Mac or Linux with no packages. Writes a
1024 x 1024 opaque PNG (iOS masks the corners itself).

    python3 tools/ios/signing/make-icon.py OUT.png [VARIANT]

VARIANT is a key of VARIANTS; the default is bubblepopview.
"""
import math
import struct
import sys
import zlib

SIZE = 1024

PINK, YELLOW, CYAN, GREEN, VIOLET = (255, 92, 138), (255, 200, 64), (64, 214, 230), (96, 220, 120), (160, 120, 255)

# Per demo: (centre x, centre y, radius, (r, g, b), opacity) in a 1024 grid.
VARIANTS = {
    # BubblePopView (tools/ios/signing): the UIKit view that runs the engine.
    "bubblepopview": [
        (400, 430, 250, PINK, 0.82),
        (640, 400, 205, YELLOW, 0.78),
        (560, 650, 225, CYAN, 0.80),
    ],
    # Foafnaut iOS Probe (tools/ios/build-probe.sh): one large bubble, two small ones.
    "probe": [
        (470, 560, 300, CYAN, 0.80),
        (730, 300, 130, PINK, 0.82),
        (790, 560, 80, YELLOW, 0.78),
    ],
    # Foafnaut browser on iOS (planned): a ring of small bubbles.
    "foafnaut": [
        (512 + 250 * math.cos(a), 512 + 250 * math.sin(a), 120, c, 0.80)
        for a, c in zip([math.pi * (k / 2.5 - 0.5) for k in range(5)], [PINK, YELLOW, GREEN, CYAN, VIOLET])
    ],
}
BUBBLES = VARIANTS["bubblepopview"]


def coverage(d, r):
    """Fraction of a pixel inside a circle edge at signed distance r - d (one-pixel ramp)."""
    return max(0.0, min(1.0, r - d + 0.5))


def pixel(x, y):
    t = y / (SIZE - 1)
    col = [14 + 10 * t, 24 + 30 * t, 66 + 50 * t]
    for cx, cy, r, rgb, alpha in BUBBLES:
        d = math.hypot(x + 0.5 - cx, y + 0.5 - cy)
        a = coverage(d, r) * alpha
        if a <= 0:
            continue
        # Lighter towards the rim, as a soap bubble.
        rim = min(1.0, d / r) ** 3
        shade = [c + (255 - c) * 0.35 * rim for c in rgb]
        col = [c * (1 - a) + s * a for c, s in zip(col, shade)]
        # White highlight at the upper left of each bubble.
        hx, hy, hr = cx - 0.42 * r, cy - 0.42 * r, 0.16 * r
        h = coverage(math.hypot(x + 0.5 - hx, y + 0.5 - hy), hr) * 0.85
        col = [c * (1 - h) + 255 * h for c in col]
        # Thin white rim line.
        ring = max(0.0, 1.0 - abs(d - r + 4) / 3.0) * 0.55
        col = [c * (1 - ring) + 255 * ring for c in col]
    return bytes(max(0, min(255, int(round(c)))) for c in col)


def png(path):
    rows = bytearray()
    for y in range(SIZE):
        rows.append(0)
        for x in range(SIZE):
            rows += pixel(x, y)

    def chunk(kind, data):
        body = kind + data
        return struct.pack(">I", len(data)) + body + struct.pack(">I", zlib.crc32(body) & 0xFFFFFFFF)

    head = struct.pack(">IIBBBBB", SIZE, SIZE, 8, 2, 0, 0, 0)
    data = b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", head) + chunk(b"IDAT", zlib.compress(bytes(rows), 9)) + chunk(b"IEND", b"")
    with open(path, "wb") as f:
        f.write(data)


if __name__ == "__main__":
    BUBBLES = VARIANTS[sys.argv[2] if len(sys.argv) > 2 else "bubblepopview"]
    png(sys.argv[1])

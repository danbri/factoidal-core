#!/usr/bin/env python3
"""Evaluate raster rules of the GPU compositor layers on a layer dump, with no engine build.

Input: the file of `tools/ios/replay-frame-loop.py --layer-count --layer-dump FILE` (one JSON line
for each frame: the layers, and each composite op at scale 3 with its content bounds in the layer's
space, its total transform to target pixels, the clip rectangle in target pixels and the raster
that the engine's counter chose).

For a named rule set it simulates the rasters that a host would hold from frame to frame and gives
the numbers of section 8 of `docs/designissues/2026-12-03-gpu-compositor-layers.md`: bytes of all
rasters of a frame, the largest raster, rasters above the cap, new rasters and new pixels for each
frame in a frame window, fallback frames, and the reason for each new raster.

Rule sets (record section 8, the coordinator's list of 2026-12-03):
  base       the counter of stage 0: scale step of 2 (smallest step at or above the scale), region
             = bounds inside the inverse viewport with a 25% margin, none for the root.
  R1         scale: a raster key whose linear part is constant over the run is made at exactly its
             scale; only a key whose linear scale changes gets steps (ratio --step-ratio).
  R2         region: bounds inside the inverse of the clip rectangle; no margin for a key that does
             not move; a key that moves gets --margin device pixels, snapped outward to a 64 px
             grid of raster pixels. A new raster only when the needed window is not inside the
             region (a region miss). Empty window: no raster and no op.
  R3         opacity: an animated opacity is a slot. A layout change that leaves a key's content
             bounds unchanged does not make a new raster for it, and "non-slot value changed" is no
             fallback. This is an approximation: the dump has no subtree contents, so a change of
             content inside unchanged bounds is not seen.
Combine with "+", for example R1+R2+R3.

Usage:
  layer-rules.py DUMP --rules base R1 R2 R1+R2 R1+R2+R3 [--margin 128] [--step-ratio 2]
                 [--from 1000] [--to 4100] [--json OUT]
"""
import argparse
import json
import math
import statistics
import sys

LAYER_CAP = 16 * 1024 * 1024
PAGE_CAP = 64 * 1024 * 1024
MAX_DIM = 16384
GRID = 64


def scale_of(m):
    a, b, c, d = m[0], m[1], m[2], m[3]
    s = a * a + b * b + c * c + d * d
    det = a * d - b * c
    disc = max(0.0, s * s - 4 * det * det)
    return math.sqrt((s + math.sqrt(disc)) / 2)


def inverse(m):
    a, b, c, d, e, f = m
    det = a * d - b * c
    if abs(det) < 1e-12:
        return None
    ia, ib, ic, id_ = d / det, -b / det, -c / det, a / det
    return (ia, ib, ic, id_, -(ia * e + ic * f), -(ib * e + id_ * f))


def through(m, r):
    """Bounds of rectangle r = (x0, y0, x1, y1) mapped by m (x' = a x + c y + e)."""
    a, b, c, d, e, f = m
    xs, ys = [], []
    for x in (r[0], r[2]):
        for y in (r[1], r[3]):
            xs.append(a * x + c * y + e)
            ys.append(b * x + d * y + f)
    return (min(xs), min(ys), max(xs), max(ys))


def intersect(p, q):
    r = (max(p[0], q[0]), max(p[1], q[1]), min(p[2], q[2]), min(p[3], q[3]))
    return r if r[0] < r[2] and r[1] < r[3] else None


def contains(outer, inner, eps=1e-3):
    return (outer[0] <= inner[0] + eps and outer[1] <= inner[1] + eps and
            outer[2] >= inner[2] - eps and outer[3] >= inner[3] - eps)


def pixels(length, scale):
    x = math.ceil(length * scale)
    return x if x > 0 else 0


def parse_rules(name):
    parts = set(name.split("+"))
    unknown = parts - {"base", "R1", "R2", "R3"}
    if unknown:
        raise SystemExit(f"unknown rule {sorted(unknown)} in {name}")
    return {"R1": "R1" in parts, "R2": "R2" in parts, "R3": "R3" in parts}


def key_of(frame, op):
    layers = frame.get("layers") or []
    name = layers[op["layer"]]["name"] if op["layer"] < len(layers) else str(op["layer"])
    return (name, op["start"], op["count"])


def run_facts(frames):
    """For each raster key: whether its linear part and its transform are constant over the run."""
    lin, full = {}, {}
    for fr in frames:
        for op in fr["ops"]:
            m = op.get("matrix")
            if not m:
                continue
            k = key_of(fr, op)
            lin.setdefault(k, set()).add(tuple(round(x, 4) for x in m[:4]))
            full.setdefault(k, set()).add(tuple(round(x, 2) for x in m))
    return ({k: len(v) == 1 for k, v in lin.items()}, {k: len(v) == 1 for k, v in full.items()})


def step_scale(sigma, ratio, device=3.0):
    if sigma <= 0:
        return device
    k = math.ceil(math.log(sigma / device) / math.log(ratio) - 1e-9)
    s = device * ratio ** k
    if s < sigma:
        s *= ratio
    return s


def scale_ok(held, sigma, ratio):
    return held / ratio <= sigma + 1e-9 and sigma <= held * math.sqrt(ratio) + 1e-9


def simulate(frames, rules, margin=128.0, ratio=2.0, window=(1000, 4100), device=3.0):
    r = parse_rules(rules) if isinstance(rules, str) else rules
    constant_lin, still = run_facts(frames)
    held = {}  # key -> dict(scale, region, bounds, serial)
    lines = []
    above_keys = set()
    prev_hash = None
    recent_layout = []
    for fr in frames:
        # a layout-class frame: a new layout in this frame or in one of the 2 frames before (the
        # ends of CSS animations come in groups of 3 turns); else a paint-class frame
        recent_layout = (recent_layout + [bool(fr.get("newLayout"))])[-3:]
        frame_class = "layout" if any(recent_layout) else "paint"
        W, H = float(fr["width"]), float(fr["height"])
        view = (0.0, 0.0, W, H)
        used, new, new_px, why = {}, 0, 0, {}
        frame_bytes, largest, above = 0, 0, 0
        for op in fr["ops"]:
            m, b = op.get("matrix"), op.get("bounds")
            if not m or not b:
                continue
            inv = inverse(m)
            if inv is None:
                continue
            k = key_of(fr, op)
            clip = op.get("clip") if r["R2"] else view
            if r["R2"] and not clip:
                continue  # empty clip: no op
            needed = intersect(tuple(b), through(inv, tuple(clip)))
            if needed is None:
                continue  # offscreen: no raster and no op
            sigma = scale_of(m)
            if r["R1"] and constant_lin.get(k, False):
                scale, exact = sigma, True
            else:
                scale, exact = step_scale(sigma, ratio, device), False
            if r["R2"]:
                if still.get(k, False):
                    region = needed
                else:
                    wide = intersect(tuple(b), through(inv, (clip[0] - margin, clip[1] - margin,
                                                             clip[2] + margin, clip[3] + margin)))
                    region = wide or needed
                    g = GRID / scale
                    region = (math.floor(region[0] / g) * g, math.floor(region[1] / g) * g,
                              math.ceil(region[2] / g) * g, math.ceil(region[3] / g) * g)
                    region = (max(region[0], b[0]), max(region[1], b[1]), min(region[2], b[2]), min(region[3], b[3]))
            else:
                root = op["layer"] == 0
                wide = through(inv, (-0.25 * W, -0.25 * H, 1.25 * W, 1.25 * H))
                region = needed if root else (intersect(tuple(b), wide) or needed)
            h = held.get(k)
            reason = None
            if h is None:
                reason = "none held"
            elif h["serial"] != fr["serial"] and not (r["R3"] and h["bounds"] == tuple(b)):
                reason = "new serial"
            elif not (abs(h["scale"] - scale) < 1e-6 if exact else scale_ok(h["scale"], sigma, ratio)):
                reason = "scale"
            elif not contains(h["region"], needed):
                reason = "region"
            if reason is None:
                cur = h
            else:
                cur = {"scale": scale, "region": region, "bounds": tuple(b), "serial": fr["serial"]}
            w = pixels(cur["region"][2] - cur["region"][0], cur["scale"])
            hh = pixels(cur["region"][3] - cur["region"][1], cur["scale"])
            nbytes = 4 * min(w, MAX_DIM) * min(hh, MAX_DIM)
            if reason is not None:
                new += 1
                new_px += w * hh
                why[reason] = why.get(reason, 0) + 1
            if w > MAX_DIM or hh > MAX_DIM or 4 * w * hh > LAYER_CAP:
                above += 1
                above_keys.add(k)
            largest = max(largest, w, hh)
            if k not in used:
                frame_bytes += nbytes
            used[k] = cur
        held = used
        nonslot = prev_hash is not None and fr.get("notSlotHash") != prev_hash
        prev_hash = fr.get("notSlotHash")
        reasons = []
        if above:
            reasons.append("raster above the cap")
        if frame_bytes > PAGE_CAP:
            reasons.append("page above the cap")
        if nonslot and not r["R3"]:
            reasons.append("non-slot value changed")
        lines.append({"frame": fr["frame"], "class": frame_class, "bytes": frame_bytes, "largest": largest, "above": above,
                      "new": new, "newPx": new_px, "why": why, "fallback": reasons})
    return summarize(lines, window, above_keys)


def pct(xs, q):
    if not xs:
        return 0
    xs = sorted(xs)
    return xs[min(len(xs) - 1, int(math.ceil(q * len(xs))) - 1)]


def summarize(lines, window, above_keys):
    win = [x for x in lines if window[0] <= x["frame"] <= window[1]]
    why, why_class = {}, {"layout": {}, "paint": {}}
    for x in win:
        for k, n in x["why"].items():
            why[k] = why.get(k, 0) + n
            c = why_class[x.get("class", "paint")]
            c[k] = c.get(k, 0) + n
    over = [x["bytes"] - PAGE_CAP for x in lines if x["bytes"] > PAGE_CAP]
    return {
        "frames": len(lines), "windowFrames": len(win),
        "peakFrameBytes": max([x["bytes"] for x in lines] or [0]),
        "framesAbovePageCap": len(over), "maxBytesAbovePageCap": max(over or [0]),
        "largestDimension": max([x["largest"] for x in lines] or [0]),
        "rastersAboveCapMax": max([x["above"] for x in lines] or [0]),
        "framesWithRasterAboveCap": sum(1 for x in lines if x["above"]),
        "keysAboveCap": len(above_keys),
        "newRastersMedian": statistics.median([x["new"] for x in win]) if win else 0,
        "newPxMedian": statistics.median([x["newPx"] for x in win]) if win else 0,
        "newPxP95": pct([x["newPx"] for x in win], 0.95),
        "newWhy": why,
        "newWhyByFrameClass": why_class,
        "layoutClassFrames": sum(1 for x in win if x.get("class") == "layout"),
        "newPxMedianPaintClass": statistics.median([x["newPx"] for x in win if x.get("class") == "paint"] or [0]),
        "newPxP95PaintClass": pct([x["newPx"] for x in win if x.get("class") == "paint"], 0.95),
        "fallbackFrames": sum(1 for x in lines if x["fallback"]),
        "fallbackWindowFrames": sum(1 for x in win if x["fallback"]),
    }


def load(path):
    with open(path) as f:
        return [json.loads(line) for line in f if line.strip()]


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("dump")
    ap.add_argument("--rules", nargs="+", default=["base", "R1", "R2", "R1+R2", "R1+R2+R3"])
    ap.add_argument("--margin", type=float, nargs="+", default=[128.0])
    ap.add_argument("--step-ratio", type=float, nargs="+", default=[2.0])
    ap.add_argument("--from", dest="start", type=int, default=1000)
    ap.add_argument("--to", dest="end", type=int, default=4100)
    ap.add_argument("--json")
    args = ap.parse_args()
    frames = load(args.dump)
    out = []
    for rules in args.rules:
        for margin in args.margin:
            for ratio in args.step_ratio:
                s = simulate(frames, rules, margin, ratio, (args.start, args.end))
                row = {"rules": rules, "margin": margin, "stepRatio": ratio, **s}
                out.append(row)
                print(json.dumps(row), flush=True)
    if args.json:
        with open(args.json, "w") as f:
            json.dump(out, f, indent=1)
    return 0


if __name__ == "__main__":
    sys.exit(main())

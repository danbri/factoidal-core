#!/usr/bin/env python3
"""Rasters of the compositor layers path, second by second, with no GPU.

Drives an engine library as `gpu::layers_run` (labs/demos/foafnaut/native-desktop/src/gpu.rs) and
the iOS view host drive it: a script session, one presentation turn (`compositor: true`) and one
render call (`compositeLayers: 1`) for each step. The host's texture cache is followed exactly
(`layers.rs`, `TextureCache`): a raster is held from the frame that makes it until a `release`
of the engine, its replacement under the same id, or an eviction (least recently used, when the
held bytes pass the page cap of 256 MiB). So `compositeHave` is the list that a GPU host sends,
and the engine's answers are the same as with a GPU.

Prints one JSON line for each second of page time: rasters made by reason (the engine's
`reason`, WebLayers.rasterReasons), raster pixels, the bytes of the raster scene sections (the
storage buffers that the host makes for each raster), texture bytes held at the end of the
second, texture bytes of the rasters made and released in the same second, the fallback frames
by reason, and the largest rasters of the second (id, size, reason, layout serial, layer name
). Then a summary line. --frames-out writes each frame that makes rasters.

--names: at each frame that makes rasters, one more call (`op: layerCount`, `layerDump`, as
`FOAFNAUT_LAYERS_DUMP_AT` of gpu.rs) gives the layer of each op slice; a raster gets the name of
the layer of the op that draws it (the op's slice word). Compare the summary with a run without
--names to check that the extra call changes no raster.

--in-flight K (default 2): a model of GPU frees. A texture that the cache drops stays allocated
for K more frames (the submissions that use it are not complete). `allocatedBytes` = held bytes +
bytes dropped in the last K frames. It is a model, not a measurement of a GPU.

usage: raster-seconds.py --lib LIB --html PAGE [--points 402x778] [--scale 3] [--step 16]
                         [--seconds 25] [--names] [--in-flight 2] [--frames-out FILE]
Record: section 13 of docs/designissues/2026-12-03-gpu-compositor-layers.md."""
import argparse
import collections
import importlib.util
import json
import math
import os
import struct
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("replay", os.path.join(HERE, "..", "replay-frame-loop.py"))
replay = importlib.util.module_from_spec(spec)
spec.loader.exec_module(replay)

PAGE_BUDGET = 256 << 20      # layers.rs PAGE_BUDGET_BYTES
LAYER_BUDGET = 16 << 20      # layers.rs LAYER_BUDGET_BYTES
TEXTURE_DIMENSION = 16384    # iPhone Metal maxTextureDimension2D


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--lib", required=True)
    ap.add_argument("--html", required=True)
    ap.add_argument("--points", default="402x778")
    ap.add_argument("--scale", type=float, default=3.0)
    ap.add_argument("--step", type=int, default=16, help="ms of page time for each frame")
    ap.add_argument("--seconds", type=float, default=25.0)
    ap.add_argument("--names", action="store_true")
    ap.add_argument("--frames-out", help="write one JSON line for each frame with rasters to this file")
    ap.add_argument("--in-flight", type=int, default=2,
                    help="frames for which a dropped texture stays allocated (model of GPU frees)")
    args = ap.parse_args()

    pw, ph = (float(x) for x in args.points.split("x"))
    size = (math.ceil(pw * args.scale), math.ceil(ph * args.scale))
    zoom = round(args.scale * 100)
    html = open(args.html, "rb").read()
    lib = replay.load(args.lib)
    session = lib.web_session_new()
    start, _ = replay.query(lib, session, html, {"op": "scriptSession", "action": "start", "engine": "bubblepop",
                                                 "url": "about:blank", "width": size[0], "height": size[1],
                                                 "zoomUnit": zoom}, *size)
    script = start["session"]
    commands, animated, first = start.get("commands"), None, True
    held = {}                 # id -> {bytes, lastUse, made (ms), serial}
    frame_no, shader_version = 0, 0
    seconds = collections.defaultdict(lambda: {"made": collections.Counter(), "px": 0, "sceneBytes": 0,
                                               "frames": 0, "composite": 0, "fallback": collections.Counter(),
                                               "rasters": [], "madeAndReleasedBytes": 0, "evicted": 0,
                                               "releasedBytes": 0})
    frames_out = open(args.frames_out, "w") if args.frames_out else None
    t = 0
    end = int(args.seconds * 1000)
    totals = collections.Counter()
    peak = (0, 0)
    peak_allocated = (0, 0)
    freed_window = []
    while t < end:
        turn, _ = replay.query(lib, session, b"", {"op": "scriptSession", "action": "presentation",
                                                   "session": script, "ms": args.step, "zoomUnit": zoom,
                                                   "full": first, "compositor": True}, *size)
        turn = turn or {}
        if isinstance(turn.get("animated"), list):
            animated = turn["animated"]
        if isinstance(turn.get("commands"), list) and (turn.get("changed") is True or first):
            commands = turn["commands"]
        first = False
        t += args.step
        frame_no += 1
        request = {"cpu": False, "nativeAnimation": True, "animationTime": t, "checks": False, "zoomUnit": zoom,
                   "timelineMs": t, "compositeLayers": 1, "compositeHave": sorted(held),
                   "compositeShaders": shader_version,
                   "layerLimits": {"textureDimension": TEXTURE_DIMENSION, "layerBytes": LAYER_BUDGET,
                                   "pageBytes": PAGE_BUDGET}}
        if animated is not None:
            request["animated"] = animated
        if commands is not None:
            request["commands"] = commands
        head, sections, _ = replay.render_raw(lib, session, html, request, *size)
        lengths = [len(x) for x in sections]
        if head.get("error"):
            raise SystemExit(f"engine error at {t} ms: {head['error']}")
        sec = seconds[(t - 1) // 1000]
        sec["frames"] += 1
        if head.get("compositeAbi") != "lean-composite-v1":
            reasons = head.get("compositeFallback") or ["(no compositeFallback field)"]
            for r in reasons:
                sec["fallback"][r] += 1
            if any(r in ("memory-constrained", "thermal", "texture-constrained") for r in reasons):
                held.clear()
            continue
        sec["composite"] += 1
        if head.get("shaderVersion") is not None and head.get("compositeWgsl") is not None:
            shader_version = head["shaderVersion"]
        freed_now = 0
        for rid in head.get("release") or []:
            entry = held.pop(rid, None)
            if entry:
                freed_now += entry["bytes"]
                sec["releasedBytes"] += entry["bytes"]
                if (entry["made"] - 1) // 1000 == (t - 1) // 1000:
                    sec["madeAndReleasedBytes"] += entry["bytes"]
        # touch every raster of the ops (the ops section is not decoded here: every held raster
        # that the frame does not release is treated as used, which only delays an eviction)
        for entry in held.values():
            entry["lastUse"] = frame_no
        # the ops (contract 9.6): raster id (word 1), affine (words 2 to 7), slice (word 14)
        ops = {}
        if head.get("compositeOps"):
            raw = sections[head["compositeSection"]]
            for k in range(head["compositeOps"]):
                w = struct.unpack_from("<16I", raw, 64 * k)
                a, b = struct.unpack_from("<2f", raw, 64 * k + 8)
                opacity = struct.unpack_from("<f", raw, 64 * k + 32)[0]
                ops.setdefault(w[1], {"slice": w[14], "opScale": round(math.hypot(a, b), 4),
                                      "opOpacity": round(opacity, 4)})
        names = {}
        if args.names and head.get("rasters"):
            count = dict(request, op="layerCount", layerDump=True, layerScales=[args.scale],
                         layerLimits={"textureDimension": TEXTURE_DIMENSION})
            for key in ("compositeLayers", "compositeHave", "compositeShaders"):
                count.pop(key, None)
            answer, _ = replay.query(lib, session, html, count, *size)
            dump = (answer or {}).get("dump") or {}
            layer_name = {entry["index"]: entry["name"] for entry in dump.get("layers", [])}
            for scale_entry in ((answer or {}).get("scales") or {}).values():
                for o in scale_entry.get("opDump", []):
                    names.setdefault(o["start"], layer_name.get(o["layer"], "?"))
        made_now = []
        for r in head.get("rasters") or []:
            w, h = r["width"], r["height"]
            b = w * h * 4
            scene = (lengths[r["dataSection"]] + lengths[r["tilesSection"]])
            old = held.pop(r["id"], None)
            if old:
                freed_now += old["bytes"]
                sec["releasedBytes"] += old["bytes"]
            need = sum(e["bytes"] for e in held.values()) + b - PAGE_BUDGET
            if need > 0:
                for vid, _ in sorted(((k, e) for k, e in held.items() if e["lastUse"] < frame_no),
                                     key=lambda kv: kv[1]["lastUse"]):
                    if need <= 0:
                        break
                    evicted_bytes = held.pop(vid)["bytes"]
                    need -= evicted_bytes
                    freed_now += evicted_bytes
                    sec["evicted"] += 1
            held[r["id"]] = {"bytes": b, "lastUse": frame_no, "made": t, "serial": r.get("serial")}
            reason = r.get("reason", "(none)")
            sec["made"][reason] += 1
            totals[reason] += 1
            sec["px"] += w * h
            sec["sceneBytes"] += scene
            item = {"ms": t, "id": r["id"], "size": [w, h], "px": w * h, "reason": reason, "serial": r.get("serial")}
            op = ops.get(r["id"])
            if op:
                item.update(op)
                if args.names:
                    item["layer"] = names.get(op["slice"], "?")
            sec["rasters"].append(item)
            made_now.append(item)
        held_bytes = sum(e["bytes"] for e in held.values())
        sec["heldBytesEnd"] = held_bytes
        sec["heldTexturesEnd"] = len(held)
        sec["heldBytesMax"] = max(sec.get("heldBytesMax", 0), held_bytes)
        if held_bytes > peak[0]:
            peak = (held_bytes, t)
        # A texture that the cache drops is freed by the GPU only when the submissions that use it
        # are complete. Model: dropped bytes stay allocated for `--in-flight` more frames.
        freed_window.append(freed_now)
        del freed_window[:-args.in_flight]
        allocated = held_bytes + sum(freed_window)
        sec["allocatedBytesMax"] = max(sec.get("allocatedBytesMax", 0), allocated)
        if allocated > peak_allocated[0]:
            peak_allocated = (allocated, t)
        if frames_out and (made_now or freed_now):
            frames_out.write(json.dumps({"ms": t, "rasters": made_now, "heldBytes": held_bytes,
                                         "freedBytes": freed_now, "allocatedBytes": allocated,
                                         "heldIds": sorted(held),
                                         "ops": head.get("compositeOps")}) + "\n")
    lib.web_session_free(session)
    last_held = 0
    for s in sorted(seconds):
        v = seconds[s]
        last_held = v.get("heldBytesEnd", last_held)
        top = sorted(v["rasters"], key=lambda x: -x["px"])[:3]
        print(json.dumps({"second": s, "frames": v["frames"], "composite": v["composite"],
                          "fallback": dict(v["fallback"]), "made": dict(v["made"]), "rasters": len(v["rasters"]),
                          "rasterPx": v["px"], "sceneBytes": v["sceneBytes"], "heldBytesEnd": last_held,
                          "heldBytesMax": v.get("heldBytesMax", last_held),
                          "allocatedBytesMax": v.get("allocatedBytesMax", last_held),
                          "releasedBytes": v["releasedBytes"], "madeAndReleasedBytes": v["madeAndReleasedBytes"],
                          "evicted": v["evicted"], "top": top}))
    print(json.dumps({"summary": {"page": os.path.basename(args.html), "scale": args.scale, "step": args.step,
                                  "seconds": args.seconds, "made": dict(totals), "rasters": sum(totals.values()),
                                  "rasterPx": sum(v["px"] for v in seconds.values()),
                                  "heldBytesPeak": peak[0], "heldBytesPeakMs": peak[1],
                                  "inFlight": args.in_flight, "allocatedBytesPeak": peak_allocated[0],
                                  "allocatedBytesPeakMs": peak_allocated[1]}}))


if __name__ == "__main__":
    sys.exit(main())

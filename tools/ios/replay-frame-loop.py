#!/usr/bin/env python3
"""Run the BubblePopView frame loop against the native engine library on Linux.

This sends the same engine calls in the same order as `tools/ios/BubblePopView.m`
(`updatePresentationAt` then `drawFrame`): a `scriptSession` start, a `presentation`
turn whenever the clock reaches `nextWake`, then a binary render request with the
latest `animated` and `commands` lists. It does no GPU work. It times each engine call
and reads the size of each frame's scene sections, so the engine's share of an iOS
frame can be measured on a machine without Xcode.

Usage (from the repository root, after `labs/demos/foafnaut/build-web-render.sh --native`):

    python3 tools/ios/replay-frame-loop.py --lib labs/demos/foafnaut/.build/web-render/engines/libweb-render.so \
        --html tools/ios/fixtures/css-svg-animation.html --frames 60

Default size: iPhone 17 Pro portrait, 402 x 874 points at scale 3 (1206 x 2622 pixels).
One JSON line per frame goes to standard output; a summary goes to standard error.

`--record FILE` also writes each frame's request (time, `animated`, `commands`) to FILE, with
the session's start request (`start`) and the presentation request of each frame that had a
turn (`turn` of that frame), so that `tools/ios/perf/callgrind-loop.py` can run the session.
`--replay FILE --out DIR` sends those requests again, with `cpu:true`, and writes each
frame's CPU pixel sections to DIR. `--compare DIR1 DIR2` compares two such directories, for
example the replay of one recording through an engine before and after a change.

`--host-rule phone` follows the iPhone host's rule for when to draw: the display link runs only
while the last render reply said `nativeAnimation: true` or a presentation turn is due
(`nextWake`); a tick makes a render call only when that reply said `nativeAnimation: true`, a turn
ran in the tick, or `animated` or `commands` changed (the idle rule of branch
`wip/ios-frame-record`). Each tick also asks the engine which values a frame would show
(`compositorValues`). The summary counts render calls, skipped ticks, ticks with no display link,
and the ticks whose values differ from those of the last drawn frame (a change the host would not
show); the exit code is 1 when there is one.

`--layer-count` (stage 0 of `docs/designissues/2026-12-03-gpu-compositor-layers.md`) asks the
engine, after each render call, what the compositor layers of that frame would cost (op
`layerCount`): layers, pass-throughs, slices, isolation groups, clips that cross a layer, raster
bytes at device scales 3 and 2, new rasters against the raster set held after the last frame, and
the reasons why the frame would fall back to the present path. One `{"layerCount": ...}` line for
each frame; the summary goes to standard error (and to `--layer-summary FILE`).
"""
import argparse
import ctypes
import json
import statistics
import struct
import sys
import time


def load(path):
    lib = ctypes.CDLL(path)
    lib.web_session_new.restype = ctypes.c_void_p
    lib.web_session_free.argtypes = [ctypes.c_void_p]
    lib.web_session_call.restype = ctypes.c_void_p
    lib.web_session_call.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p,
                                     ctypes.c_uint32, ctypes.c_uint32]
    lib.web_session_call_bin.restype = ctypes.c_void_p
    lib.web_session_call_bin.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p,
                                         ctypes.c_uint32, ctypes.c_uint32,
                                         ctypes.POINTER(ctypes.c_uint32)]
    lib.web_render_free.argtypes = [ctypes.c_void_p]
    lib.web_render_plan.restype = ctypes.c_void_p
    lib.web_render_plan.argtypes = [ctypes.c_char_p, ctypes.c_char_p] + [ctypes.c_uint32] * 7
    return lib


def query(lib, session, html, request, w, h):
    t = time.perf_counter()
    ptr = lib.web_session_call(session, html, json.dumps(request).encode(), w, h)
    ms = (time.perf_counter() - t) * 1e3
    if not ptr:
        return None, ms
    text = ctypes.string_at(ptr).decode()
    lib.web_render_free(ptr)
    value = json.loads(text)
    return (value if isinstance(value, dict) else None), ms


def render(lib, session, html, request, w, h):
    length = ctypes.c_uint32(0)
    t = time.perf_counter()
    ptr = lib.web_session_call_bin(session, html, json.dumps(request).encode(), w, h,
                                   ctypes.byref(length))
    ms = (time.perf_counter() - t) * 1e3
    if not ptr:
        raise SystemExit("engine returned no frame packet")
    packet = ctypes.string_at(ptr, length.value)
    lib.web_render_free(ptr)
    total, json_len, count = struct.unpack_from("<III", packet, 0)
    lengths = struct.unpack_from(f"<{count}I", packet, 12)
    start = 12 + 4 * count
    header = json.loads(packet[start:start + json_len])
    return header, list(lengths), ms


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lib")
    ap.add_argument("--html")
    ap.add_argument("--frames", type=int, default=60)
    ap.add_argument("--points", default="402x874")
    ap.add_argument("--scale", type=float, default=3.0)
    ap.add_argument("--record")
    ap.add_argument("--replay")
    ap.add_argument("--out")
    ap.add_argument("--compare", nargs=2)
    ap.add_argument("--step", type=int, default=None,
                        help="fixed animation time step in ms per frame, instead of the wall clock "
                             "(two engines then get the same times, so --record outputs compare)")
    ap.add_argument("--full", choices=["yes", "no"], default="yes",
                    help="the presentation turn's full field (BubblePopView sends yes)")
    ap.add_argument("--pixels",
                    help="also write each frame's CPU pixel sections to this directory (cpu:true; "
                         "compare two runs with --compare)")
    ap.add_argument("--compositor", choices=["yes", "no"], default="yes",
                    help="send the presentation turn's compositor field and the render's timelineMs "
                         "(BubblePopView sends both); no: the engine's animation frames as before")
    ap.add_argument("--host-rule", choices=["every", "phone"], default="every",
                    help="every: a render call for each tick; phone: only while the last reply said "
                         "nativeAnimation true, a turn ran, or animated/commands changed (see above)")
    ap.add_argument("--behind",
                    help="a JSON list, for each frame, of ms to take from the frame's clock for its "
                         "timelineMs (with --compositor yes): to compare with a recording whose turns "
                         "drew their values at the last animation frame, not at the frame's clock")
    ap.add_argument("--layer-count", action="store_true",
                    help="after each render call, ask the engine what the compositor layers of the frame "
                         "would cost (op layerCount, stage 0 of "
                         "docs/designissues/2026-12-03-gpu-compositor-layers.md): one JSON line for each "
                         "frame and a summary; the raster set held is carried from frame to frame")
    ap.add_argument("--layer-summary",
                    help="with --layer-count: also write the summary as JSON to this file")
    args = ap.parse_args()
    if args.compare:
        return compare(*args.compare)
    if args.replay:
        return replay(args)
    if not args.lib or not args.html:
        ap.error("--lib and --html are required")

    lib = load(args.lib)
    session = lib.web_session_new()
    if not session:
        raise SystemExit("engine did not start")
    document = open(args.html, "rb").read()
    pw, ph = (int(x) for x in args.points.split("x"))
    width, height = int(-(-pw * args.scale // 1)), int(-(-ph * args.scale // 1))
    zoom = int(round(args.scale * 100))

    # updatePresentationAt, first call: start the script session.
    start_request = {
        "op": "scriptSession", "action": "start", "engine": "bubblepop", "url": "about:blank",
        "width": width, "height": height, "zoomUnit": zoom}
    start, start_ms = query(lib, session, document, start_request, width, height)
    start = start or {}
    script_session = start.get("session")
    commands = start.get("commands")
    clock = start.get("clock", 0) or 0
    initial_clock = clock
    wake = None
    animated = None
    print(json.dumps({"stage": "start", "ms": round(start_ms, 3), "session": script_session,
                      "clock": clock, "error": start.get("error")}), flush=True)

    first_presented = None
    phone = args.host_rule == "phone"
    link, last_native, last_inputs, shown = True, False, None, None
    ticks_skipped, ticks_stopped, missed = 0, 0, []

    def picture(timeline):
        """What a frame drawn at this tick would show of the animations: the compositor's values
        when the engine composites the frame, otherwise the request's `animated` list."""
        if args.compositor == "yes" and script_session is not None:
            values, _ = query(lib, session, b"", {"op": "compositorValues", "timelineMs": timeline},
                              width, height)
            if values and values.get("composited"):
                return {"composited": True, "animated": values.get("animated") or []}
        return {"composited": False, "animated": animated or []}

    frames = []
    recorded = []
    plan_key = None
    layer_have, layer_frames, layer_prev = [], [], {}
    for index in range(args.frames):
        frame_start = time.perf_counter()
        if args.step is not None:
            now = index * args.step
        else:
            now = 0 if first_presented is None else int((time.perf_counter() - first_presented) * 1e3)
        elapsed = now + initial_clock
        timeline = elapsed
        if args.behind:
            timeline = elapsed - json.load(open(args.behind))[index]
        if phone and not link:
            # no display link: no turn and no render until an input (none here)
            ticks_stopped += 1
            pic = picture(timeline)
            if pic["animated"] != shown:
                missed.append(index)
            recorded.append({"animationTime": now, "timelineMs": timeline, "rendered": False, "composited": pic})
            print(json.dumps({"frame": index, "animationTime": now, "tick": "no display link"}), flush=True)
            continue
        presentation_ms = 0.0
        turn_request = None
        if script_session is not None and (index == 0 or (wake is not None and elapsed >= wake)):
            advance = max(0, elapsed - clock)
            turn_request = {
                "op": "scriptSession", "action": "presentation", "session": script_session,
                "ms": advance, "full": args.full == "yes", "zoomUnit": zoom,
                **({"compositor": True} if args.compositor == "yes" else {})}
            turn, presentation_ms = query(lib, session, b"", turn_request, width, height)
            turn = turn or {}
            wake = turn.get("nextWake")
            clock = turn.get("clock", clock)
            if isinstance(turn.get("animated"), list):
                animated = turn["animated"]
            if isinstance(turn.get("commands"), list):
                commands = turn["commands"]
        request = {"cpu": False, "nativeAnimation": True, "animationTime": now,
                   "checks": False, "zoomUnit": zoom}
        if animated is not None:
            request["animated"] = animated
        if commands is not None:
            request["commands"] = commands
        if args.compositor == "yes" and script_session is not None:
            request["timelineMs"] = timeline
        composited = None
        if phone:
            pic = picture(timeline)
            inputs = json.dumps([animated, commands])
            if not (index == 0 or turn_request is not None or last_native or inputs != last_inputs):
                ticks_skipped += 1
                if pic["animated"] != shown:
                    missed.append(index)
                recorded.append(dict(request, rendered=False, composited=pic))
                print(json.dumps({"frame": index, "animationTime": now, "tick": "skipped"}), flush=True)
                continue
            composited = pic
        elif args.compositor == "yes" and args.record and script_session is not None:
            # the values this frame takes from the engine's compositor (none: the request's)
            values, _ = query(lib, session, b"", {"op": "compositorValues", "timelineMs": timeline}, width, height)
            composited = values
        entry = dict(request, composited=composited) if composited is not None else dict(request)
        if turn_request is not None:
            entry["turn"] = turn_request
        recorded.append(entry)
        if args.pixels:
            import os
            os.makedirs(args.pixels, exist_ok=True)
            head, raw, _ = render_raw(lib, session, document, dict(request, cpu=True), width, height)
            with open(f"{args.pixels}/{index:04d}.json", "w") as f:
                json.dump({k: v for k, v in head.items() if k != "wgsl"}, f)
            for k, data in enumerate(raw):
                with open(f"{args.pixels}/{index:04d}.{k}.bin", "wb") as f:
                    f.write(data)
        header, sections, render_ms = render(lib, session, document, request, width, height)
        if first_presented is None and "dataSection" in header:
            first_presented = time.perf_counter()
        data_bytes = sections[header["dataSection"]] if "dataSection" in header else 0
        tile_bytes = sections[header["tilesSection"]] if "tilesSection" in header else 0
        plan_ms = None
        key = (header.get("width"), header.get("height"), data_bytes // 4)
        if "dataSection" in header and key != plan_key:
            t = time.perf_counter()
            ptr = lib.web_render_plan(b"svg-window", b"bgra8unorm", key[0], key[1], key[2],
                                      65536, 16384, 0x7fffffff, 0x7fffffff)
            plan_ms = (time.perf_counter() - t) * 1e3
            if ptr:
                lib.web_render_free(ptr)
            plan_key = key
        record = {
            "frame": index, "animationTime": now, "presentationMs": round(presentation_ms, 3),
            "renderMs": round(render_ms, 3), "planMs": None if plan_ms is None else round(plan_ms, 3),
            "frameMs": round((time.perf_counter() - frame_start) * 1e3, 3),
            "animated": len(animated or []), "nextWake": wake,
            "dataBytes": data_bytes, "tileBytes": tile_bytes,
            "nativeAnimation": header.get("nativeAnimation"),
            "compositorNextMs": header.get("compositorNextMs"), "error": header.get("error"),
        }
        if phone:
            last_native = header.get("nativeAnimation") is True
            last_inputs = inputs
            shown = pic["animated"]
            link = last_native or wake is not None
        if args.layer_count:
            line = layer_count(lib, session, document, request, width, height, layer_have, layer_prev)
            line["frame"], line["animationTime"] = index, now
            layer_have = line.pop("have")
            layer_frames.append(line)
            print(json.dumps({"layerCount": line}), flush=True)
        frames.append(record)
        print(json.dumps(record), flush=True)
        if header.get("error") and index == 0:
            break

    # the render's layouts and kept layouts over the run (op `frameWork`)
    work, _ = query(lib, session, b"", {"op": "frameWork"}, width, height)
    lib.web_session_free(session)
    if args.record:
        with open(args.record, "w") as f:
            json.dump({"html": args.html, "width": width, "height": height, "start": start_request,
                       "requests": recorded}, f)
    steady = frames[3:] or frames
    def summary(field):
        values = [f[field] for f in steady]
        return f"median {statistics.median(values):.1f} ms, max {max(values):.1f} ms"
    print(f"frames {len(frames)} (summary skips the first 3): frame {summary('frameMs')}; "
          f"render {summary('renderMs')}; presentation {summary('presentationMs')}; "
          f"scene {steady[-1]['dataBytes']} data bytes, {steady[-1]['tileBytes']} tile bytes; "
          f"presentation turns {sum(1 for f in frames if f['presentationMs'] > 0)}; "
          f"render layouts {(work or {}).get('layouts')}, kept {(work or {}).get('kept')}",
          file=sys.stderr)
    if args.layer_count:
        layer_summary_out = layer_summary(layer_frames)
        print("layer count: " + json.dumps(layer_summary_out), file=sys.stderr)
        if args.layer_summary:
            with open(args.layer_summary, "w") as f:
                json.dump(layer_summary_out, f, indent=1)
    if phone:
        print(f"host rule phone: ticks {args.frames}, render calls {len(frames)}, skipped ticks "
              f"{ticks_skipped}, ticks with no display link {ticks_stopped}, ticks whose values differ "
              f"from the last drawn frame {len(missed)}{' ' + str(missed[:10]) if missed else ''}",
              file=sys.stderr)
        return 1 if missed else 0


def layer_count(lib, session, document, request, width, height, have, prev):
    """One `layerCount` op for the frame of `request`: the counts at device scales 3 and 2, the
    fallback reasons (the engine's, and "non-slot value changed" when an animated value that is not
    a paint slot differs from the last counted frame), and the raster set held after the frame."""
    lc_request = dict(request, op="layerCount", layerHave=have, layerScales=[3, 2])
    value, ms = query(lib, session, document, lc_request, width, height)
    if not value or "layers" not in value:
        raise SystemExit(f"layerCount gave no count: {value}")
    reasons = list(value.get("fallback") or [])
    if "notSlotHash" in prev and value["notSlotHash"] != prev["notSlotHash"]:
        reasons.append("non-slot value changed")
    new_layout = "serial" in prev and value["serial"] != prev["serial"]
    prev["notSlotHash"], prev["serial"] = value["notSlotHash"], value["serial"]
    s3, s2 = value["scales"].get("300", {}), value["scales"].get("200", {})
    return {
        "layerCountMs": round(ms, 3), "serial": value["serial"], "newLayout": new_layout,
        "composited": value.get("composited"),
        **{k: value[k] for k in ("layers", "passThroughs", "slices", "rootSlices", "leaves", "maxDepth",
                                 "topLayers", "topLayersUnderClip", "ops", "removed", "isolations",
                                 "isolationScopes", "clipsAxisAligned", "clipsGeneral",
                                 "animatedOpacityLayers", "notSlots", "notSlotsByProperty",
                                 "notSlotNodesThatAreLayers")},
        "passThroughNames": value.get("passThroughNames"),
        "fallback": reasons, "scale3": s3, "scale2": s2, "have": value.get("have") or [],
    }


def layer_summary(lines):
    """The summary of a --layer-count run (record section 5, stage 0)."""
    if not lines:
        return {}
    reasons = {}
    for line in lines:
        for r in line["fallback"]:
            reasons[r] = reasons.get(r, 0) + 1
    clean = [x for x in lines if not x["fallback"]]
    seconds = max(1e-3, (lines[-1]["animationTime"] - lines[0]["animationTime"]) / 1000)
    ops = sorted(x["ops"] for x in lines)
    def peak(scale, key):
        return max(x[scale].get(key, 0) for x in lines)
    return {
        "frames": len(lines),
        "seconds": round(seconds, 3),
        "framesCompositeNoNewRaster": sum(1 for x in clean if x["scale3"].get("new", 0) == 0),
        "framesCompositeWithNewRasters": sum(1 for x in clean if x["scale3"].get("new", 0) > 0),
        "fallbackFrames": len(lines) - len(clean),
        "fallbackFramesByReason": reasons,
        "framesWithNewLayout": sum(1 for x in lines if x["newLayout"]),
        "layers": {"min": min(x["layers"] for x in lines), "max": max(x["layers"] for x in lines)},
        "passThroughs": {"min": min(x["passThroughs"] for x in lines), "max": max(x["passThroughs"] for x in lines)},
        "slices": {"min": min(x["slices"] for x in lines), "max": max(x["slices"] for x in lines)},
        "maxDepth": max(x["maxDepth"] for x in lines),
        "isolationsMax": max(x["isolations"] for x in lines),
        "clipsAxisAlignedMax": max(x["clipsAxisAligned"] for x in lines),
        "clipsGeneralMax": max(x["clipsGeneral"] for x in lines),
        "topLayers": lines[-1]["topLayers"], "topLayersUnderClip": lines[-1]["topLayersUnderClip"],
        "notSlotsMax": max(x["notSlots"] for x in lines),
        "notSlotsByPropertyLast": lines[-1]["notSlotsByProperty"],
        "animatedOpacityLayersMax": max(x["animatedOpacityLayers"] for x in lines),
        "peakTextureBytes": {"3": peak("scale3", "bytes"), "2": peak("scale2", "bytes")},
        "peakRootBytes": {"3": peak("scale3", "rootBytes"), "2": peak("scale2", "rootBytes")},
        "largestDimension": {"3": peak("scale3", "largestDimension"), "2": peak("scale2", "largestDimension")},
        "framesAboveCap": {"3": sum(1 for x in lines if x["scale3"].get("aboveCap", 0) or x["scale3"].get("overPageCap")),
                           "2": sum(1 for x in lines if x["scale2"].get("aboveCap", 0) or x["scale2"].get("overPageCap"))},
        "rasterPixelsPerSecond": {
            "3": round(sum(x["scale3"].get("newPixels", 0) for x in lines) / seconds),
            "2": round(sum(x["scale2"].get("newPixels", 0) for x in lines) / seconds)},
        "newRasters": {"3": sum(x["scale3"].get("new", 0) for x in lines),
                       "2": sum(x["scale2"].get("new", 0) for x in lines)},
        "compositeOps": {"min": ops[0], "median": statistics.median(ops), "max": ops[-1]},
        "layerCountMsMedian": round(statistics.median(x["layerCountMs"] for x in lines), 3),
    }


def render_raw(lib, session, html, request, w, h):
    length = ctypes.c_uint32(0)
    t = time.perf_counter()
    ptr = lib.web_session_call_bin(session, html, json.dumps(request).encode(), w, h,
                                   ctypes.byref(length))
    ms = (time.perf_counter() - t) * 1e3
    packet = ctypes.string_at(ptr, length.value)
    lib.web_render_free(ptr)
    total, json_len, count = struct.unpack_from("<III", packet, 0)
    lengths = struct.unpack_from(f"<{count}I", packet, 12)
    cursor = 12 + 4 * count
    header = json.loads(packet[cursor:cursor + json_len])
    cursor += json_len
    sections = []
    for n in lengths:
        sections.append(packet[cursor:cursor + n])
        cursor += n + (4 - n % 4) % 4
    return header, sections, ms


def replay(args):
    import os
    rec = json.load(open(args.replay))
    lib = load(args.lib)
    session = lib.web_session_new()
    document = open(rec["html"], "rb").read()
    os.makedirs(args.out, exist_ok=True)
    times = []
    for index, request in enumerate(rec["requests"]):
        if request.get("rendered") is False:
            continue    # a tick that a --host-rule phone run did not draw
        request = {k: v for k, v in request.items() if k not in ("turn", "composited", "rendered")}
        request = dict(request, cpu=True)
        header, sections, ms = render_raw(lib, session, document, request, rec["width"], rec["height"])
        times.append(ms)
        head = {k: v for k, v in header.items() if k not in ("wgsl",)}
        with open(f"{args.out}/{index:04d}.json", "w") as f:
            json.dump(head, f)
        for k, data in enumerate(sections):
            with open(f"{args.out}/{index:04d}.{k}.bin", "wb") as f:
                f.write(data)
    lib.web_session_free(session)
    steady = times[3:] or times
    print(f"replayed {len(times)} frames: render median {statistics.median(steady):.1f} ms, "
          f"max {max(steady):.1f} ms (first 3 skipped)", file=sys.stderr)


def pixel_sections(directory, index):
    head = json.load(open(f"{directory}/{index:04d}.json"))
    keys = sorted(k for k in head if k.lower().endswith("section") and "pixel" in k.lower())
    return head, {k: open(f"{directory}/{index:04d}.{head[k]}.bin", "rb").read() for k in keys}


def compare(a, b):
    import glob
    count = len(glob.glob(f"{a}/*.json"))
    worst = 0
    differing = 0
    for index in range(count):
        ha, pa = pixel_sections(a, index)
        hb, pb = pixel_sections(b, index)
        if not pa:
            raise SystemExit(f"frame {index}: no pixel section in header keys {sorted(ha)}")
        for key in pa:
            x, y = pa[key], pb.get(key, b"")
            if len(x) != len(y):
                print(f"frame {index} {key}: lengths {len(x)} and {len(y)}")
                differing += 1
                continue
            import numpy
            u = numpy.frombuffer(x, dtype=numpy.uint8).astype(numpy.int16)
            v = numpy.frombuffer(y, dtype=numpy.uint8).astype(numpy.int16)
            delta = numpy.abs(u - v)
            diff = int(numpy.count_nonzero(delta.reshape(-1, 4).max(axis=1))) if len(x) % 4 == 0 else int(numpy.count_nonzero(delta))
            big = int(delta.max()) if len(x) else 0
            worst = max(worst, big)
            if diff:
                differing += 1
            print(f"frame {index} {key}: {diff} pixels differ, largest channel difference {big}")
    print(f"{count} frames compared; {differing} pixel sections differ; largest channel difference {worst}")
    return 1 if differing else 0


if __name__ == "__main__":
    sys.exit(main())

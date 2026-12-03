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

`--frame-work` sorts each render call into a class by the engine's own counts of that call (op
`frameWork`, reset before and after the call): `layout` (a new layout: cascade, layout, scene and
compile), `paint` (a kept layout and a new scene from `WebPaint.patch`: the compositor's path), or
`same` (a kept layout and the scene of the frame before). Each frame line gets `class`, `work` (the
counts), `cpuMs` (process CPU time of the call, engine threads included) and `changed` (the animated
properties whose value differs from the last drawn frame, with the count of elements; an item that
is new counts as changed, an item that is gone does not). The summary gives the calls, CPU median
and p95 of each class, and the calls above 3 times the median CPU with the properties that changed.

With `--host-rule phone` the run also follows the host's scale rule (`--animation-scale`, default
2; 0 turns it off; `-BubblePopAnimationScale` of `BubblePopView.m`): each render request has
`screenZoomUnit` (`--scale` * 100) and `animationZoomUnit`, and the next tick draws at the reply's
`nextZoomUnit` (decided in Lean, `Zoom.nextZoomUnit`), with the drawable size of that zoom unit. A
reply that asks for another zoom unit keeps the display link for one more frame, and a tick whose
size differs from the last drawn frame is drawn. Each frame line has `zoomUnit`.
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
    ap.add_argument("--full", choices=["first", "yes", "no"], default="first",
                    help="the presentation turn's full field: first (BubblePopView: only the first turn; "
                         "later turns give commands only when the page changed), yes (every turn, the "
                         "host before 2026-12-03), no")
    ap.add_argument("--pixels",
                    help="also write each frame's CPU pixel sections to this directory (cpu:true; "
                         "compare two runs with --compare)")
    ap.add_argument("--compositor", choices=["yes", "no"], default="yes",
                    help="send the presentation turn's compositor field and the render's timelineMs "
                         "(BubblePopView sends both); no: the engine's animation frames as before")
    ap.add_argument("--host-rule", choices=["every", "phone"], default="every",
                    help="every: a render call for each tick; phone: only while the last reply said "
                         "nativeAnimation true, a turn ran, or animated/commands changed (see above)")
    ap.add_argument("--animation-scale", type=float, default=None,
                    help="with --host-rule phone: the scale rule's cap while an animation runs "
                         "(default 2, as BubblePopView; 0: the rule is off)")
    ap.add_argument("--behind",
                    help="a JSON list, for each frame, of ms to take from the frame's clock for its "
                         "timelineMs (with --compositor yes): to compare with a recording whose turns "
                         "drew their values at the last animation frame, not at the frame's clock")
    ap.add_argument("--start-extra",
                    help="a JSON object of more fields for the script session start (the iOS host "
                         "sends {\"instructionsPerMs\":7000,\"dangerouslyPermitAudio\":true})")
    ap.add_argument("--actions",
                    help="a JSON file: a list of {\"atMs\": T, \"actions\": [...]} (WebDriver input "
                         "sources, as the iOS host sends touches): each is an `actions` turn at the "
                         "first frame whose animation time is at or after T, before its presentation "
                         "turn; its line gives its layouts, instructions and CPU time")
    ap.add_argument("--nesting", action="store_true",
                    help="give each frame's GPU opacity nesting (the deepest list of opacity scopes of a "
                         "primitive, read from the opacity words of the tile section) and its shader "
                         "(plain, or grouped with its depth)")
    ap.add_argument("--frame-work", action="store_true",
                    help="sort each render call into layout, paint or same by the engine's frameWork "
                         "counts of that call, with its CPU time and the properties that changed (see above)")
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
    screen_zoom = zoom
    phone = args.host_rule == "phone"
    cap_scale = args.animation_scale if args.animation_scale is not None else (2.0 if phone else 0.0)
    animation_zoom = int(round(cap_scale * 100)) if phone else 0
    next_zoom = 0

    def size_at(unit):
        return int(-(-pw * unit // 100)), int(-(-ph * unit // 100))

    # updatePresentationAt, first call: start the script session.
    start_request = {
        "op": "scriptSession", "action": "start", "engine": "bubblepop", "url": "about:blank",
        "width": width, "height": height, "zoomUnit": zoom}
    if args.start_extra:
        start_request.update(json.loads(args.start_extra))
    pending_inputs = sorted(json.load(open(args.actions)), key=lambda x: x["atMs"]) if args.actions else []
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
    link, last_native, last_inputs, shown = True, False, None, None
    last_size = None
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

    full_sent = False
    frames = []
    recorded = []
    drawn_values = {}
    plan_key = None
    for index in range(args.frames):
        frame_start = time.perf_counter()
        if args.step is not None:
            now = index * args.step
        else:
            now = 0 if first_presented is None else int((time.perf_counter() - first_presented) * 1e3)
        elapsed = now + initial_clock
        timeline = elapsed
        # the host's scale rule: this tick draws at the last reply's nextZoomUnit
        zoom = next_zoom if animation_zoom and next_zoom else screen_zoom
        width, height = size_at(zoom)
        if args.behind:
            timeline = elapsed - json.load(open(args.behind))[index]
        if phone and not link and not (pending_inputs and pending_inputs[0]["atMs"] <= now):
            # no display link: no turn and no render until an input (a due `--actions` entry
            # wakes the link, as a touch does on the phone)
            ticks_stopped += 1
            pic = picture(timeline)
            if pic["animated"] != shown:
                missed.append(index)
            recorded.append({"animationTime": now, "timelineMs": timeline, "rendered": False, "composited": pic,
                             "zoomUnit": zoom})
            print(json.dumps({"frame": index, "animationTime": now, "tick": "no display link",
                              "zoomUnit": zoom}), flush=True)
            continue
        presentation_ms = 0.0
        turn_request = None
        input_lines = []
        while pending_inputs and script_session is not None and pending_inputs[0]["atMs"] <= now:
            act = pending_inputs.pop(0)
            cpu0 = time.process_time()
            reply, act_ms = query(lib, session, b"", {
                "op": "scriptSession", "action": "actions", "session": script_session, "zoomUnit": zoom,
                "actions": act["actions"]}, width, height)
            reply = reply or {}
            input_lines.append(dict(turn_fields(reply), atMs=act["atMs"], ms=round(act_ms, 3),
                                    cpuMs=round((time.process_time() - cpu0) * 1e3, 3)))
            wake = reply.get("nextWake")
            clock = reply.get("clock", clock)
            if isinstance(reply.get("animated"), list):
                animated = reply["animated"]
            if isinstance(reply.get("commands"), list):
                commands = reply["commands"]
        turn_line = None
        if script_session is not None and (index == 0 or (wake is not None and elapsed >= wake)):
            advance = max(0, elapsed - clock)
            turn_request = {
                "op": "scriptSession", "action": "presentation", "session": script_session,
                "ms": advance, "zoomUnit": zoom,
                "full": args.full == "yes" or (args.full == "first" and not full_sent),
                **({"compositor": True} if args.compositor == "yes" else {})}
            cpu0 = time.process_time()
            turn, presentation_ms = query(lib, session, b"", turn_request, width, height)
            full_sent = full_sent or turn is not None
            turn = turn or {}
            turn_line = dict(turn_fields(turn), cpuMs=round((time.process_time() - cpu0) * 1e3, 3))
            wake = turn.get("nextWake")
            clock = turn.get("clock", clock)
            if isinstance(turn.get("animated"), list):
                animated = turn["animated"]
            # the host takes commands only from a turn that changed the page, or from a full one
            if isinstance(turn.get("commands"), list) and (turn.get("changed") is True or turn_request["full"]):
                commands = turn["commands"]
        request = {"cpu": False, "nativeAnimation": True, "animationTime": now,
                   "checks": False, "zoomUnit": zoom}
        if animated is not None:
            request["animated"] = animated
        if commands is not None:
            request["commands"] = commands
        if args.compositor == "yes" and script_session is not None:
            request["timelineMs"] = timeline
        if animation_zoom:
            request["screenZoomUnit"] = screen_zoom
            request["animationZoomUnit"] = animation_zoom
        composited = None
        if phone:
            pic = picture(timeline)
            inputs = json.dumps([animated, commands])
            if not (index == 0 or turn_request is not None or input_lines or last_native or inputs != last_inputs
                    or (width, height) != last_size):
                ticks_skipped += 1
                if pic["animated"] != shown:
                    missed.append(index)
                recorded.append(dict(request, rendered=False, composited=pic))
                print(json.dumps({"frame": index, "animationTime": now, "tick": "skipped",
                                  "zoomUnit": zoom}), flush=True)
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
        if args.frame_work:
            query(lib, session, b"", {"op": "frameWork", "reset": True}, width, height)
            cpu_start = time.process_time()
        if args.nesting:
            header, raw, render_ms = render_raw(lib, session, document, request, width, height)
            sections = [len(r) for r in raw]
            nesting, shader = gpu_nesting(header, raw)
        else:
            header, sections, render_ms = render(lib, session, document, request, width, height)
        if args.frame_work:
            cpu_ms = (time.process_time() - cpu_start) * 1e3
            call_work, _ = query(lib, session, b"", {"op": "frameWork", "reset": True}, width, height)
            values = composited["animated"] if composited is not None and "animated" in composited \
                else (animated or [])
            now_values = {(v[0], v[1]): v[2] for v in values}
            changed = {}
            for k, v in now_values.items():
                if drawn_values.get(k) != v:
                    changed[k[1]] = changed.get(k[1], 0) + 1
            drawn_values = now_values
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
            "zoomUnit": zoom, "nextZoomUnit": header.get("nextZoomUnit"),
        }
        if args.nesting:
            record.update({"nesting": nesting, "shader": shader})
        if turn_line is not None:
            record["turn"] = turn_line
        if input_lines:
            record["inputs"] = input_lines
        if args.frame_work:
            record.update({"class": frame_class(call_work), "cpuMs": round(cpu_ms, 3), "work": call_work,
                           "changed": changed})
        if phone:
            last_native = header.get("nativeAnimation") is True
            last_inputs = inputs
            shown = pic["animated"]
            last_size = (width, height)
            if animation_zoom and isinstance(header.get("nextZoomUnit"), int) and header["nextZoomUnit"] > 0:
                next_zoom = header["nextZoomUnit"]
            rescale = bool(animation_zoom and next_zoom and next_zoom != zoom)
            link = last_native or wake is not None or rescale
        frames.append(record)
        print(json.dumps(record), flush=True)
        if header.get("error") and index == 0:
            break

    # the render's layouts and kept layouts over the run (op `frameWork`; with --frame-work the
    # counts were reset at each call, so the sums of the frames' counts)
    work, _ = query(lib, session, b"", {"op": "frameWork"}, width, height)
    if args.frame_work:
        work = {k: sum((f.get("work") or {}).get(k, 0) for f in frames) for k in ("layouts", "kept")}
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
    if args.frame_work:
        frame_work_summary(steady)
    if args.nesting:
        drawn = [f for f in frames if f.get("nesting") is not None]
        if drawn:
            ns = sorted(f["nesting"] for f in drawn)
            shaders = {}
            for f in drawn:
                shaders[f["shader"]] = shaders.get(f["shader"], 0) + 1
            print(f"nesting over {len(drawn)} frames: min {ns[0]}, median {statistics.median(ns)}, "
                  f"max {ns[-1]}, frames above 2: {sum(1 for n in ns if n > 2)}; shaders {shaders}",
                  file=sys.stderr)
    if phone:
        print(f"host rule phone: ticks {args.frames}, render calls {len(frames)}, skipped ticks "
              f"{ticks_skipped}, ticks with no display link {ticks_stopped}, ticks whose values differ "
              f"from the last drawn frame {len(missed)}{' ' + str(missed[:10]) if missed else ''}; "
              f"scale rule {'animationZoomUnit ' + str(animation_zoom) if animation_zoom else 'off'}, "
              f"zoom units of render calls {sorted({f['zoomUnit'] for f in frames})}",
              file=sys.stderr)
        return 1 if missed else 0


def turn_fields(reply):
    """The work of one script turn from its answer: layouts, style passes, instructions, tasks,
    the reasons of whole-page style passes, `changed`, `nextWake`."""
    return {k: reply.get(k) for k in ("layouts", "wholeStyles", "partStyles", "wholeWhy", "instructions",
                                       "tasks", "changed", "nextWake", "error")}


def gpu_nesting(header, raw):
    """(nesting, shader) of a render answer with GPU sections: the shader is `plain`, or
    `grouped<d>` for the grouped shader of depth d (`SVG.lean` `groupStackShader`); the nesting is
    the largest count of the opacity stacks (`SVG.lean` `opacityWords`: a lookup word for each
    storage row, then the stacks `[0, n, (id, bits) x n, ...]`, inserted before the paint table
    with their size). None when the answer has no tile section."""
    import re
    if "tilesSection" not in header or "dataSection" not in header:
        return None, None
    m = re.search(r"var ids:array<u32,(\d+)>", header.get("wgsl") or "")
    if not m:
        return 0, "plain"
    tiles = raw[header["tilesSection"]]
    words = struct.unpack(f"<{len(tiles) // 4}I", tiles)
    paint_end = len(words) - 1
    scope_end = paint_end - words[paint_end] - 1
    size = words[scope_end]
    w = words[scope_end - size:scope_end]
    i = len(raw[header["dataSection"]]) // 16
    if i >= len(w) or w[i] != 0:
        raise SystemExit(f"opacity words: no stack start at row {i} (size {len(w)})")
    i += 1
    deepest = 0
    while i < len(w):
        deepest = max(deepest, w[i])
        i += 1 + 2 * w[i]
    if i != len(w):
        raise SystemExit(f"opacity words: stacks end at {i}, not {len(w)}")
    return deepest, f"grouped{m.group(1)}"


def frame_class(work):
    """The class of one render call from its `frameWork` counts (see the module doc)."""
    work = work or {}
    if work.get("layouts", 0) > 0:
        return "layout"
    if work.get("paintOnly", 0) > 0:
        return "paint"
    if work.get("kept", 0) > 0:
        return "same"
    return "other"


def frame_work_summary(frames):
    """Standard error: for each class, the calls and the CPU median and p95; then the calls above
    3 times the median CPU of all calls, with their classes and the properties that changed."""
    if not frames:
        return
    by = {}
    for f in frames:
        by.setdefault(f["class"], []).append(f)
    for name in ("layout", "paint", "same", "other"):
        fs = by.get(name)
        if not fs:
            continue
        cpu = sorted(f["cpuMs"] for f in fs)
        print(f"class {name}: {len(fs)} calls, cpu median {statistics.median(cpu):.1f} ms, "
              f"p95 {cpu[int(0.95 * (len(cpu) - 1))]:.1f} ms, max {cpu[-1]:.1f} ms", file=sys.stderr)
    limit = 3 * statistics.median(f["cpuMs"] for f in frames)
    slow = [f for f in frames if f["cpuMs"] > limit]
    causes, classes = {}, {}
    for f in slow:
        key = "+".join(sorted(f["changed"])) or "none"
        causes[key] = causes.get(key, 0) + 1
        classes[f["class"]] = classes.get(f["class"], 0) + 1
    print(f"calls above 3 x median cpu ({limit:.1f} ms): {len(slow)}; classes {classes}; "
          f"properties changed {causes}; animation times (ms) {[f['animationTime'] for f in slow[:40]]}"
          f"{' ...' if len(slow) > 40 else ''}", file=sys.stderr)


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

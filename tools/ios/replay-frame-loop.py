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

With `--host-rule phone` the run also follows the host's scale rule (`--animation-scale`, default
2; 0 turns it off; `-BubblePopAnimationScale` of `BubblePopView.m`): each render request has
`screenZoomUnit` (`--scale` * 100) and `animationZoomUnit`, and the next tick draws at the reply's
`nextZoomUnit` (decided in Lean, `Zoom.nextZoomUnit`), with the drawable size of that zoom unit. A
reply that asks for another zoom unit keeps the display link for one more frame, and a tick whose
size differs from the last drawn frame is drawn. Each frame line has `zoomUnit`.
`--layer-count` (stage 0 of `docs/designissues/2026-12-03-gpu-compositor-layers.md`) asks the
engine, after each render call, what the compositor layers of that frame would cost (op
`layerCount`): layers, pass-throughs, slices, isolation groups, clips that cross a layer, raster
bytes at device scales 3 and 2, new rasters against the raster set held after the last frame, and
the reasons why the frame would fall back to the present path. One `{"layerCount": ...}` line for
each frame; the summary goes to standard error (and to `--layer-summary FILE`).

`--frame-work` sorts each render call into a class by the engine's own counts of that call (op
`frameWork`, reset before and after the call): `layout` (a new layout: cascade, layout, scene and
compile), `paint` (a kept layout and a new scene from `WebPaint.patch`: the compositor's path), or
`same` (a kept layout and the scene of the frame before). Each frame line gets `class`, `work` (the
counts), `cpuMs` (process CPU time of the call, engine threads included) and `changed` (the animated
properties whose value differs from the last drawn frame, with the count of elements; an item that
is new counts as changed, an item that is gone does not). The summary gives the calls, CPU median
and p95 of each class, and the calls above 3 times the median CPU with the properties that changed.
"""
import argparse
import collections
import ctypes
import json
import os
import subprocess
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


def still_same_request(request, drawn, free=("timelineMs", "animationTime")):
    """Whether `request` (the fields of a tick's render request that the host sets before the still
    rule) equals `drawn` (the last drawn request) in every field but those in `free`. Host contract
    of section 9.28.6 of docs/designissues/2026-12-03-bubblepopview-frame-path.md: a change of any
    other field ends a still window; for example images, fonts or resources that arrive late
    (`images`, `heldImages`, `fontData`, `resources`), a new `animated` list or new `commands`, or a
    new zoom unit."""
    if drawn is None:
        return False
    keys = set(request) | {k for k in ("animated", "commands", "screenZoomUnit", "animationZoomUnit")
                           if k in drawn}
    return all(request.get(k) == drawn.get(k) for k in keys if k not in free)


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
    ap.add_argument("--still-until", action="store_true",
                    help="with --host-rule phone: send stillWindow and follow the still rule (stage S1 of "
                         "section 9.28 of docs/designissues/2026-12-03-bubblepopview-frame-path.md): no "
                         "render call before the last reply's stillUntilMs while every presentation turn "
                         "says stillKept, no input comes and the size stays")
    ap.add_argument("--still-pixels", type=int, default=0, metavar="N",
                    help="with --still-until: at up to N ticks in a window (each --still-pixels-every "
                         "th), render the CPU picture of the last drawn request and of the tick's "
                         "request and compare them byte for byte; the summary counts those that differ")
    ap.add_argument("--still-pixels-every", type=int, default=3, metavar="K")
    ap.add_argument("--animation-scale", type=float, default=None,
                    help="with --host-rule phone: the scale rule's cap while an animation runs "
                         "(default 2, as BubblePopView; 0: the rule is off)")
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
    ap.add_argument("--layer-dump",
                    help="with --layer-count: write one JSON line for each dumped frame to this file: every "
                         "layer (kind, parent, slots) and every op at scale 3 (bounds in the layer's space, "
                         "total transform, clip in target px, the raster chosen and why); input of "
                         "tools/ios/layer-rules.py")
    ap.add_argument("--layer-dump-every", type=int, default=1,
                    help="with --layer-dump: dump every N-th frame (default every frame)")
    ap.add_argument("--composite", action="store_true",
                    help="send compositeLayers 1 with each render (stage 1 of the layers record, contract "
                         "section 9): count composite, same and fallback frames, rasters made and ops; the "
                         "rasters held are carried from frame to frame (compositeHave, release)")
    ap.add_argument("--composite-check", type=int, default=0,
                    help="with --composite: every N-th composite frame (and the first), compose the frame "
                         "on the CPU from the rasters' CPU pixels (compositeCpu) and compare it with "
                         "today's CPU frame of the same request (cpu:true, no compositeLayers)")
    ap.add_argument("--composite-check-at", type=float, nargs="*", default=[],
                    help="with --composite: also check the first composite frame at or after each of "
                         "these animation times (ms)")
    ap.add_argument("--composite-summary",
                    help="with --composite: also write the summary as JSON to this file")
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
    ap.add_argument("--scroll-step", type=int, default=None, metavar="PX",
                    help="scroll the page by PX CSS pixels (PX x scale rows) in each frame, with the fields of the desktop host: "
                         "shell.scroll (the position before the frame) and nativeScroll true; the frame "
                         "line gets scrollPosition (the answer's) and answerBytes (all sections)")
    ap.add_argument("--layers-band", action="store_true",
                    help="send layers:true (the page band and chrome layers of the desktop and Hub hosts)")
    ap.add_argument("--scroll-deltas", metavar="PX,PX,...",
                    help="instead of --scroll-step: the scroll motion of each frame in CSS px (frame k scrolls "
                         "by the k-th value; the last value repeats), for a fling profile")
    ap.add_argument("--keep-bands", action="store_true",
                    help="with --layers-band and a scroll: the host holds page bands between frames and does what "
                         "FrameCost.ScrollPlan.plan says (show a held band with no engine call, wait at its edge, "
                         "ask ahead for the next band, release far bands); the plan runs in "
                         "tools/ios/scroll-plan-server.lean (needs --plan-lean-path)")
    ap.add_argument("--plan-lean-path",
                    help="with --keep-bands: LEAN_PATH that holds the olean of L4Factoidal.FrameCost.ScrollPlan "
                         "(lean -o of formal/lean4/L4Factoidal/FrameCost/ScrollPlan.lean)")
    ap.add_argument("--band-frames", type=int, default=2,
                    help="with --keep-bands: frames that a band asked for takes to come (default 2)")
    ap.add_argument("--texture-rows", type=int, default=16384,
                    help="with --keep-bands: the largest texture side of the host (default 16384, iPhone Metal)")
    ap.add_argument("--band-budget-mb", type=float, default=64.0,
                    help="with --keep-bands: bytes the host may hold in bands, in MB (default 64)")
    ap.add_argument("--stats", action="store_true",
                    help="send stats:true with each render call and write the answer's frameClass and "
                         "layoutWhy (WebDocument.renderWhy: why the call laid out) in the frame line")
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
    # --still-until: the window of the last render reply (`stillUntilMs`), the ticks skipped in
    # it, those of them whose values differ, the presentation turns and those that said stillKept
    still = args.still_until and phone
    still_until, ticks_still, still_missed, still_turns, still_kept = None, 0, [], 0, 0
    # --still-pixels: the request of the last drawn frame, the scroll it had, the pictures compared
    # and those that differ (tick indices)
    last_drawn, last_scroll, pixel_checks, pixel_differ = None, None, 0, []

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
    layer_have, layer_frames, layer_prev = [], [], {}
    dump_file = open(args.layer_dump, "w") if args.layer_dump else None
    comp = CompositeHost(args.composite_check, args.composite_check_at) if args.composite else None
    deltas = [int(x) for x in args.scroll_deltas.split(",")] if args.scroll_deltas else None
    scrolling = args.scroll_step is not None or deltas is not None
    keep = None
    if args.keep_bands:
        if not (args.layers_band and scrolling and args.plan_lean_path):
            ap.error("--keep-bands needs --layers-band, --scroll-step or --scroll-deltas, and --plan-lean-path")
        keep = KeepBands(args.plan_lean_path, args.band_frames, args.texture_rows,
                         int(args.band_budget_mb * 1e6))

    def scroll_at(index, zoom):
        """The scroll before frame `index`, in rows of the frame (CSS px x scale)."""
        if deltas is None:
            return index * args.scroll_step * zoom // 100
        px = sum(deltas[min(k, len(deltas) - 1)] for k in range(index))
        return max(0, px) * zoom // 100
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
                **({"compositor": True} if args.compositor == "yes" else {}),
                **({"stillWindow": True} if still else {})}
            cpu0 = time.process_time()
            turn, presentation_ms = query(lib, session, b"", turn_request, width, height)
            full_sent = full_sent or turn is not None
            turn = turn or {}
            if still:
                still_turns += 1
                still_kept += turn.get("stillKept") is True
            turn_line = dict(turn_fields(turn), cpuMs=round((time.process_time() - cpu0) * 1e3, 3))
            wake = turn.get("nextWake")
            clock = turn.get("clock", clock)
            if isinstance(turn.get("animated"), list):
                animated = turn["animated"]
            # the host takes commands only from a turn that changed the page, or from a full one
            if isinstance(turn.get("commands"), list) and (turn.get("changed") is True or turn_request["full"]):
                commands = turn["commands"]
        # the fixed fields of the app's request (BubblePopView.m; tools/ios/test_render_request.py)
        request = {"cpu": False, "nativeAnimation": True, "layoutSections": True, "animationTime": now,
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
        if still:
            request["stillWindow"] = True
        composited = None
        if phone:
            pic = picture(timeline)
            inputs = json.dumps([animated, commands])
            # the still rule: inside the last reply's window, with no input, no size change, a
            # presentation turn (if one ran) that said stillKept, and a request equal to the last
            # drawn one but for its times (`still_same_request`), the host makes no render call
            # (a scroll is host input: a tick whose scroll differs from the last drawn frame is drawn)
            if (still and still_until is not None and timeline < still_until and not input_lines
                    and (turn_request is None or turn.get("stillKept") is True)
                    and still_same_request(request, last_drawn)
                    and (width, height) == last_size
                    and (not scrolling or scroll_at(index, zoom) == last_scroll)):
                ticks_still += 1
                if pic["animated"] != shown:
                    missed.append(index)
                    still_missed.append(index)
                if (args.still_pixels and pixel_checks < args.still_pixels and last_drawn is not None
                        and ticks_still % max(1, args.still_pixels_every) == 0):
                    # the picture the host shows (the last drawn request) against the picture of
                    # this tick's request, both on the CPU
                    now_request = dict(request)
                    for k in ("stats", "shell", "nativeScroll", "layers"):
                        if k in last_drawn:
                            now_request[k] = last_drawn[k]
                    _, raw_a, _ = render_raw(lib, session, document, dict(last_drawn, cpu=True), width, height)
                    _, raw_b, _ = render_raw(lib, session, document, dict(now_request, cpu=True), width, height)
                    pixel_checks += 1
                    if raw_a != raw_b:
                        pixel_differ.append(index)
                recorded.append(dict(request, rendered=False, composited=pic))
                print(json.dumps({"frame": index, "animationTime": now, "tick": "still",
                                  "stillUntilMs": still_until, "zoomUnit": zoom,
                                  **({"turn": turn_line} if turn_line is not None else {})}), flush=True)
                continue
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
        if args.stats:
            request = dict(request, stats=True)
        if scrolling:
            # PX is in CSS pixels (points); the engine's scroll position is in rows of the frame
            request = dict(request, shell={"scroll": scroll_at(index, zoom)}, nativeScroll=True)
        if args.layers_band:
            request = dict(request, layers=True)
        if keep is not None:
            line = keep.frame(index, request, lambda req: render(lib, session, document, req, width, height),
                              width)
            line.update({"animationTime": now, "presentationMs": round(presentation_ms, 3),
                         "frameMs": round((time.perf_counter() - frame_start) * 1e3, 3)})
            frames.append(line)
            print(json.dumps(line), flush=True)
            continue
        if args.nesting:
            header, raw, render_ms = render_raw(lib, session, document, request, width, height)
            sections = [len(r) for r in raw]
            nesting, shader = gpu_nesting(header, raw)
        elif comp is not None:
            header, sections, render_ms = comp.frame(lib, session, document, request, width, height, index, now)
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
        if first_presented is None and ("dataSection" in header or "compositeAbi" in header):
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
        if still:
            record["stillUntilMs"] = header.get("stillUntilMs")
        if args.stats:
            record.update({"frameClass": header.get("frameClass"), "layoutWhy": header.get("layoutWhy")})
        if scrolling:
            record.update({"scrollPosition": header.get("scrollPosition"),
                           "answerBytes": sum(sections) if sections and isinstance(sections[0], int)
                           else sum(len(x) for x in sections)})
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
            still_until = header.get("stillUntilMs") if still else None
            last_drawn = request
            last_scroll = scroll_at(index, zoom) if scrolling else None
        if args.layer_count:
            dump = None
            if dump_file is not None and index % max(1, args.layer_dump_every) == 0:
                dump = {"frame": index, "animationTime": now}
            line = layer_count(lib, session, document, request, width, height, layer_have, layer_prev, dump)
            if dump is not None:
                dump_file.write(json.dumps(dump) + "\n")
            line["frame"], line["animationTime"] = index, now
            layer_have = line.pop("have")
            layer_frames.append(line)
            print(json.dumps({"layerCount": line}), flush=True)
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
    if dump_file is not None:
        dump_file.close()
    if keep is not None:
        keep_summary = keep.summary(frames)
        keep.close()
        print("keep bands: " + json.dumps(keep_summary), file=sys.stderr)
    if comp is not None:
        comp_summary = comp.summary()
        print("composite: " + json.dumps(comp_summary), file=sys.stderr)
        if args.composite_summary:
            with open(args.composite_summary, "w") as f:
                json.dump(comp_summary, f, indent=1)
    if args.layer_count:
        layer_summary_out = layer_summary(layer_frames)
        print("layer count: " + json.dumps(layer_summary_out), file=sys.stderr)
        if args.layer_summary:
            with open(args.layer_summary, "w") as f:
                json.dump(layer_summary_out, f, indent=1)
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
        if still:
            with_window = sum(1 for f in frames if f.get("stillUntilMs") is not None)
            print(f"still rule: ticks skipped in a still window {ticks_still}, of them ticks whose values "
                  f"differ {len(still_missed)}{' ' + str(still_missed[:10]) if still_missed else ''}; "
                  f"presentation turns {still_turns}, with stillKept {still_kept}; render calls with "
                  f"stillUntilMs {with_window}; pictures compared {pixel_checks}, that differ "
                  f"{len(pixel_differ)}{' ' + str(pixel_differ[:10]) if pixel_differ else ''}",
                  file=sys.stderr)
            print("still summary: " + json.dumps({
                "ticks": args.frames, "renderCalls": len(frames), "stillTicks": ticks_still,
                "stillDiffer": len(still_missed), "missed": len(missed), "stillTurns": still_turns,
                "stillKept": still_kept, "renderCallsWithWindow": with_window,
                "pixelChecks": pixel_checks, "pixelsDiffer": len(pixel_differ)}), file=sys.stderr)
            if pixel_differ:
                return 1
        return 1 if missed else 0


class KeepBands:
    """--keep-bands: a host that holds page bands (`layers:true` answers) between frames and does what
    `L4Factoidal.FrameCost.ScrollPlan.plan` says. It decides nothing: the plan gives the band to show
    (or `wait` at a band's edge, or `render`), the bands to hold, and the scroll to ask a band at. A band
    asked for comes `band_frames` frames later (its engine call is made at once and counted in the frame
    that asks: on the phone it runs on the engine thread while the frames show held bands); a band for
    a `render` frame is shown in the frame that asks. Frames that show a held band make no engine call."""

    def __init__(self, lean_path, band_frames, texture_rows, budget_bytes):
        root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
        lean = os.path.expanduser("~/.elan/bin/lean")
        self.proc = subprocess.Popen([lean if os.path.exists(lean) else "lean", "--run",
                                      os.path.join(root, "tools/ios/scroll-plan-server.lean")],
                                     cwd=os.path.join(root, "formal/lean4"),
                                     env=dict(os.environ, LEAN_PATH=lean_path + ":" + os.path.join(
                                         root, "formal/lean4/.lake/build/lib/lean")),
                                     stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
        self.band_frames, self.texture_rows, self.budget = band_frames, texture_rows, budget_bytes
        self.held, self.pending, self.velocity, self.last = [], None, 0, None
        self.view, self.limit = None, None
        # the page does not change on its own (last answer: `animating` and `animations` false);
        # the replay makes no script, timer or input turn of its own
        self.current = True
        self.peak_bytes = 0

    def plan(self, scroll, delta, width):
        words = [scroll, delta, self.velocity, self.view, self.limit,
                 -1 if self.pending is None else self.pending["scroll"], self.band_frames,
                 self.texture_rows, width * 4, self.budget, 1 if self.current else 0, len(self.held)]
        for b in self.held:
            words += [b["top"], b["height"]]
        self.proc.stdin.write(" ".join(str(w) for w in words) + "\n")
        self.proc.stdin.flush()
        answer = json.loads(self.proc.stdout.readline())
        if "error" in answer:
            raise SystemExit("scroll plan: " + answer["error"])
        return answer

    def frame(self, index, request, call, width):
        want = request["shell"]["scroll"]
        scroll = want if self.limit is None else max(0, min(want, self.limit))
        delta = 0 if self.last is None else scroll - self.last
        self.last = scroll
        if self.pending is not None and index >= self.pending["ready"]:
            self.held.append(self.pending["band"])
            self.pending = None
        if self.view is None:
            plan = {"display": ["render"], "hold": [], "ask": [scroll, True], "velocity": 0}
        else:
            plan = self.plan(scroll, delta, width)
        self.velocity = plan["velocity"]
        shown = plan["display"]
        before = len(self.held)
        self.held = [self.held[k] for k in plan["hold"]]
        line = {"frame": index, "scrollPosition": scroll, "display": shown[0],
                "offset": shown[2] if len(shown) > 2 else None, "behind": shown[3] if len(shown) > 3 else 0,
                "released": before - len(self.held), "engineCall": False, "renderMs": 0.0,
                "dataBytes": 0, "tileBytes": 0, "velocity": plan["velocity"]}
        ask = plan["ask"]
        if ask is not None:
            head, sections, ms = call(dict(request, shell={"scroll": ask[0]}))
            place = head.get("layers") or {}
            if "bandTop" not in place:
                raise SystemExit("--keep-bands: the answer has no band (layers:true): " + str(head.get("error")))
            band = {"top": place["bandTop"], "height": place["bandHeight"]}
            self.view, self.limit = place["view"], place["scrollLimit"]
            self.current = not (place.get("animating") or place.get("animations"))
            if shown[0] == "render":
                self.held.append(band)
            else:
                self.pending = {"scroll": ask[0], "ready": index + self.band_frames, "band": band}
            line.update({"engineCall": True, "askScroll": ask[0], "urgent": ask[1], "renderMs": round(ms, 3),
                         "answerBytes": sum(sections) if sections and isinstance(sections[0], int)
                         else sum(len(x) for x in sections)})
        rows = sum(b["height"] for b in self.held) + (self.pending["band"]["height"] if self.pending else 0)
        line.update({"held": len(self.held), "heldBytes": rows * width * 4})
        self.peak_bytes = max(self.peak_bytes, rows * width * 4)
        return line

    def summary(self, frames):
        calls = [f for f in frames if f["engineCall"]]
        waits = [f for f in frames if f["display"] == "wait"]
        return {"frames": len(frames), "engineCalls": len(calls),
                "urgentCalls": sum(1 for f in calls if f.get("urgent")),
                "framesWithNoCall": len(frames) - len(calls), "waitFrames": len(waits),
                "mostRowsBehind": max((f["behind"] for f in waits), default=0),
                "renderFrames": sum(1 for f in frames if f["display"] == "render"),
                "peakBandBytes": self.peak_bytes, "lastScroll": frames[-1]["scrollPosition"] if frames else None}

    def close(self):
        self.proc.stdin.close()
        self.proc.wait(timeout=60)


class CompositeHost:
    """A host of composite frames (contract section 9 of the layers record), with no GPU: it keeps
    the raster ids that a GPU host would hold, and counts frames by kind. With `check`, it also
    keeps each raster's CPU pixels and composes some frames on the CPU (`compose`)."""

    def __init__(self, check, check_at=()):
        self.check = check
        self.check_at = sorted(check_at)
        self.have = set()
        self.shaders = 0
        self.pixels = {}
        self.lines = []
        self.checks = []
        self.sizes = {}
        # the sub-scene bytes (data and tiles) of each raster held: the engine keeps the same
        # bytes for each raster (WebLayers.Raster.data, .tiles; record section 8.2)
        self.scene = {}
        self.composites = 0

    def frame(self, lib, session, document, request, width, height, index, now):
        req = dict(request, compositeLayers=1, compositeHave=sorted(self.have),
                   compositeShaders=self.shaders, layerLimits={"textureDimension": 8192})
        want_check = self.check > 0 and (self.composites == 0 or self.composites % self.check == 0)
        if self.check_at and now >= self.check_at[0]:
            want_check = True
        if self.check > 0 or self.check_at:
            req["compositeCpu"] = True
        header, sections, ms = render_raw(lib, session, document, req, width, height)
        line = {"frame": index, "animationTime": now, "renderMs": round(ms, 3)}
        if header.get("compositeAbi") == "lean-composite-v1":
            if "rasterWgsl" in header:
                self.shaders = header["shaderVersion"]
            rasters = header.get("rasters") or []
            for r in rasters:
                self.have.add(r["id"])
                self.sizes[r["id"]] = (r["width"], r["height"])
                self.scene[r["id"]] = len(sections[r["dataSection"]]) + len(sections[r["tilesSection"]])
                if "pixelsSection" in r:
                    self.pixels[r["id"]] = (r["width"], r["height"], sections[r["pixelsSection"]])
            for i in header.get("release") or []:
                self.have.discard(i)
                self.sizes.pop(i, None)
                self.scene.pop(i, None)
                self.pixels.pop(i, None)
            ops = decode_ops(sections[header["compositeSection"]], header["compositeOps"])
            line.update(kind="same" if header.get("compositeSame") else "composite",
                        rasters=len(rasters), rasterPx=sum(r["width"] * r["height"] for r in rasters),
                        rasterReasons=[r.get("reason", "") for r in rasters],
                        ops=len(ops), textureBytes=sum(4 * w * h for (w, h) in self.sizes.values()),
                        sceneBytes=sum(self.scene.values()))
            if want_check and self.pixels is not None:
                plain_head, plain_sections, _ = render_raw(lib, session, document, dict(request, cpu=True), width, height)
                self.checks.append(dict(compare_composite(header, ops, self.pixels, plain_head, plain_sections, width, height),
                                        frame=index, animationTime=now))
                while self.check_at and now >= self.check_at[0]:
                    self.check_at.pop(0)
            self.composites += 1
        else:
            line.update(kind="fallback", reasons=header.get("compositeFallback") or [])
        self.lines.append(line)
        print(json.dumps({"composite": line}), flush=True)
        return header, [len(x) for x in sections], ms

    def summary(self):
        lines = self.lines
        if not lines:
            return {}
        reasons = {}
        for x in lines:
            for r in x.get("reasons", []):
                reasons[r] = reasons.get(r, 0) + 1
        comp = [x for x in lines if x["kind"] != "fallback"]
        ops = sorted(x["ops"] for x in comp) or [0]
        seconds = max(1e-3, (lines[-1]["animationTime"] - lines[0]["animationTime"]) / 1000)
        ms = sorted(x["renderMs"] for x in comp) or [0]
        fb_ms = sorted(x["renderMs"] for x in lines if x["kind"] == "fallback") or [0]
        return {
            "frames": len(lines), "seconds": round(seconds, 3),
            "compositeFrames": sum(1 for x in lines if x["kind"] == "composite"),
            "compositeSameFrames": sum(1 for x in lines if x["kind"] == "same"),
            "compositeFramesNoNewRaster": sum(1 for x in comp if x["rasters"] == 0),
            "fallbackFrames": sum(1 for x in lines if x["kind"] == "fallback"),
            "fallbackReasons": reasons,
            "rastersMade": sum(x.get("rasters", 0) for x in comp),
            "rastersByReason": dict(collections.Counter(r for x in comp for r in x.get("rasterReasons", []))),
            "rasterPxPerSecond": round(sum(x.get("rasterPx", 0) for x in comp) / seconds),
            "peakTextureBytes": max([x.get("textureBytes", 0) for x in comp] or [0]),
            "compositeOps": {"min": ops[0], "median": statistics.median(ops), "max": ops[-1]},
            "renderMsCompositeMedian": statistics.median(ms), "renderMsCompositeMax": ms[-1],
            "renderMsFallbackMedian": statistics.median(fb_ms),
            "checks": self.checks,
        }


def decode_ops(section, count):
    ops = []
    for i in range(count):
        w = struct.unpack_from("<2I7f7I", section, 64 * i)
        ops.append({"kind": w[0], "raster": w[1], "affine": w[2:8], "opacity": w[8], "clip": w[9],
                    "scissor": w[10:14], "slice": w[14], "edges": w[15]})
    return ops


def compare_composite(header, ops, pixels, plain_head, plain_sections, width, height):
    """Compose the frame on the CPU as the contract's composite pass does (premultiplied over
    white, bilinear with clamp to edge, scissor), and compare with today's CPU frame."""
    import numpy as np
    out = np.ones((height, width, 4), dtype=np.float64)
    ys, xs = np.mgrid[0:height, 0:width]
    cx, cy = xs + 0.5, ys + 0.5
    missing = 0
    for op in ops:
        if op["raster"] not in pixels:
            missing += 1
            continue
        tw, th, raw = pixels[op["raster"]]
        tex = np.frombuffer(raw, dtype=np.uint8).reshape(th, tw, 4).astype(np.float64) / 255
        a, b, c, d, e, f = op["affine"]
        det = a * d - b * c
        if abs(det) < 1e-12:
            continue
        px, py = cx - e, cy - f
        u = (d * px - c * py) / det
        v = (-b * px + a * py) / det
        inside = (u >= 0) & (u <= tw) & (v >= 0) & (v <= th)
        k = np.full((height, width), op["opacity"], dtype=np.float64)
        if op["clip"] == 1:
            x0, y0, x1, y1 = op["scissor"]
            inside &= (xs >= x0) & (xs < x1) & (ys >= y0) & (ys < y1)
            # shader version 2: the edge word (op word 15) weights the first and last column and
            # row of the scissor by the clip's coverage of that pixel
            e = op.get("edges", 0)
            for mask, shift in (((xs == x0)), 0), ((ys == y0), 8), ((xs + 1 == x1), 16), ((ys + 1 == y1), 24):
                k = np.where(mask, k * (1 - ((e >> shift) & 255) / 255), k)
        if not inside.any():
            continue
        fx = np.clip(u - 0.5, 0, tw - 1)
        fy = np.clip(v - 0.5, 0, th - 1)
        x0i = np.floor(fx).astype(int)
        y0i = np.floor(fy).astype(int)
        x1i = np.minimum(x0i + 1, tw - 1)
        y1i = np.minimum(y0i + 1, th - 1)
        wx = (fx - x0i)[..., None]
        wy = (fy - y0i)[..., None]
        top = tex[y0i, x0i] * (1 - wx) + tex[y0i, x1i] * wx
        bottom = tex[y1i, x0i] * (1 - wx) + tex[y1i, x1i] * wx
        src = (top * (1 - wy) + bottom * wy) * k[..., None]
        blended = src + out * (1 - src[..., 3:4])
        out = np.where(inside[..., None], blended, out)
    mine = np.clip(np.round(out[..., :3] * 255), 0, 255)
    ref = np.frombuffer(plain_sections[plain_head["pixelsSection"]], dtype=np.uint8).reshape(height, width, 4)[..., :3]
    diff = np.abs(mine - ref.astype(np.float64)).max(axis=2)
    n = width * height
    return {"pixels": n, "maxDiff": int(diff.max()), "above2": int((diff > 2).sum()),
            "above8": int((diff > 8).sum()), "above64": int((diff > 64).sum()),
            "fractionAbove8": round(float((diff > 8).sum()) / n, 6), "missingRasters": missing}


def layer_count(lib, session, document, request, width, height, have, prev, dump=None):
    """One `layerCount` op for the frame of `request`: the counts at device scales 3 and 2, the
    fallback reasons (the engine's, and "non-slot value changed" when an animated value that is not
    a paint slot differs from the last counted frame), and the raster set held after the frame."""
    lc_request = dict(request, op="layerCount", layerHave=have, layerScales=[3, 2])
    if dump is not None:
        lc_request["layerDump"] = True
    value, ms = query(lib, session, document, lc_request, width, height)
    if not value or "layers" not in value:
        raise SystemExit(f"layerCount gave no count: {value}")
    reasons = list(value.get("fallback") or [])
    if "notSlotHash" in prev and value["notSlotHash"] != prev["notSlotHash"]:
        reasons.append("non-slot value changed")
    new_layout = "serial" in prev and value["serial"] != prev["serial"]
    if dump is not None:
        d = value.get("dump") or {}
        dump.update(serial=value["serial"], notSlotHash=value["notSlotHash"], newLayout=new_layout,
                    width=width, height=height, layers=d.get("layers", []), notSlots=d.get("notSlots", []),
                    ops=value["scales"].get("300", {}).get("opDump", []))
    prev["notSlotHash"], prev["serial"] = value["notSlotHash"], value["serial"]
    s3, s2 = value["scales"].get("300", {}), value["scales"].get("200", {})
    s3 = {k: v for k, v in s3.items() if k != "opDump"}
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


def turn_fields(reply):
    """The work of one script turn from its answer: layouts, style passes, instructions, tasks,
    the reasons of whole-page style passes, `changed`, `nextWake`."""
    return {k: reply.get(k) for k in ("layouts", "wholeStyles", "partStyles", "wholeWhy", "instructions",
                                       "tasks", "jobs", "changed", "nextWake", "stillKept", "error")}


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

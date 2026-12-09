"""Library of tools/frame-budget.py: the frame loop, the scene decoder, the callgrind jobs, the
static audit counts and the budget comparison. See the docstring of tools/frame-budget.py for
what each metric is and which finding of docs/designissues/2026-12-03-bubblepopview-frame-path.md
it catches.

Nothing here builds Lean or the engine. The engine is a library that the caller built.
"""
import collections
import ctypes
import importlib.util
import json
import math
import os
import re
import shutil
import statistics
import struct
import subprocess
import sys
import tempfile
import time
from array import array
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent
ENGINE_FRAMES = (16.7, 11.1, 8.3)   # milliseconds: 60, 90 and 120 Hz frame budgets

# --------------------------------------------------------------------------------------------
# Engine calls: the same calls as tools/ios/replay-frame-loop.py
# --------------------------------------------------------------------------------------------


def replay_module():
    """tools/ios/replay-frame-loop.py, imported by path (its file name has a hyphen)."""
    spec = importlib.util.spec_from_file_location("replay_frame_loop", REPO / "tools/ios/replay-frame-loop.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def split_packet(packet):
    """A binary frame packet: three u32 (total, head JSON length, section count), the section
    lengths, the head JSON, then the sections, each padded to 4 bytes (as in replay-frame-loop.py,
    `render_raw`). Returns (head, sections)."""
    total, json_len, count = struct.unpack_from("<III", packet, 0)
    lengths = struct.unpack_from("<%dI" % count, packet, 12)
    cursor = 12 + 4 * count
    head = json.loads(packet[cursor:cursor + json_len])
    cursor += json_len
    sections = []
    for n in lengths:
        sections.append(packet[cursor:cursor + n])
        cursor += n + (4 - n % 4) % 4
    return head, sections


def render_packet(lib, session, html, request, width, height):
    """One binary render call. Returns (packet bytes, milliseconds)."""
    length = ctypes.c_uint32(0)
    t = time.perf_counter()
    ptr = lib.web_session_call_bin(session, html, json.dumps(request).encode(), width, height,
                                   ctypes.byref(length))
    ms = (time.perf_counter() - t) * 1e3
    if not ptr:
        raise RuntimeError("engine returned no frame packet")
    packet = ctypes.string_at(ptr, length.value)
    lib.web_render_free(ptr)
    return packet, ms


# --------------------------------------------------------------------------------------------
# Scene decoder
# --------------------------------------------------------------------------------------------

TAG_RECT, TAG_CIRCLE, TAG_ELLIPSE, TAG_LINE, TAG_POLYGON, TAG_PATH = 1, 2, 3, 4, 5, 6


def decode_records(data):
    """Decode the data section of a frame packet (a sequence of binary32 floats, 4 to a row).

    Layout, from labs/demos/foafnaut/SVG.lean: `Scene.data` (line 3146) is 8 floats (the
    mapping: sx, sy, tx, ty, minX, minY, viewportWidth, viewportHeight), then one record for
    each primitive (`Primitive.rows`, line 3076). A record is, in rows of 4 floats:
      row 0       `geometryRows` (line 2911): the primitive's bounds in its OWN space, before its
                  transform: rect x y w h; circle cx cy r 0; ellipse cx cy rx ry; line x1 y1 x2 y2;
                  polygon and path: x0 y0 x1 y1 (the box of the points)
      row 1       tag (1 rect, 2 circle, 3 ellipse, 4 line, 5 polygon, 6 path), count, even-odd
                  flag, header mode code (`Primitive.fixedRows`, line 3012; `Primitive.headerModeCode`, line 2994): the code is
                  `clips * 4 + (2 when a transform follows) + cap bit` (`headerModeCode`)
      row 2, 3    fill and stroke, rgba, with alpha already multiplied in (`resolved`, line 2877)
      row 4       stroke width, EFFECTIVE OPACITY (`Primitive.effectiveOpacity`, line 2922: 0 when
                  the transform is singular, the style is not visible, or the opacity is 0),
                  dash piece count, dash flag
      then        shape rows (path: `count` edges; polygon: (count+1)/2 rows), 5 rows for each
                  dash piece, 2 rows of the INVERSE transform (a c e 0 / b d f 0) when the
                  header says so, 3 rows for each clip
    The row count is `Primitive.rowCount` (line 3081) = `BackendPrimitive.storageRows` (line 1915).

    Returns (mapping, records, rows_left). `rows_left` is the number of rows after the last
    record that was read: 0 when the section is understood. A record that does not parse
    stops the decoder."""
    rows = len(data) // 4
    mapping = tuple(data[0:8])
    records = []
    base = 2
    while base + 5 <= rows:
        i = base * 4
        try:
            tag, count, hw = int(data[i + 4]), int(data[i + 5]), int(data[i + 7])
            dash = int(data[i + 16 + 2])
        except (ValueError, OverflowError):
            break
        if not 1 <= tag <= 6 or dash < 0 or count < 0 or hw < 0:
            break
        shape = count if tag == TAG_PATH else (count + 1) // 2 if tag == TAG_POLYGON else 0
        has_affine = hw % 4 >= 2
        clips = hw // 4
        n = 5 + shape + 5 * dash + (2 if has_affine else 0) + 3 * clips
        if base + n > rows:
            break
        affine = None
        if has_affine:
            t = (base + 5 + shape + 5 * dash) * 4
            affine = (data[t], data[t + 4], data[t + 1], data[t + 5], data[t + 2], data[t + 6])  # a b c d e f
        records.append({
            "row": base, "rows": n, "tag": tag, "bounds": tuple(data[i:i + 4]),
            "stroke": tuple(data[i + 12:i + 16]), "strokeWidth": data[i + 16],
            "opacity": data[i + 17], "inverse": affine,
        })
        base += n
    return mapping, records, rows - base


def local_box(record):
    """x0, y0, x1, y1 of a record's bounds in the primitive's own space (the box that
    `Primitive.screenBox`, SVG.lean line 3460, starts from)."""
    a, b, c, d = record["bounds"]
    tag = record["tag"]
    if tag == TAG_RECT:
        return min(a, a + c), min(b, b + d), max(a, a + c), max(b, b + d)
    if tag == TAG_CIRCLE:
        return a - c, b - c, a + c, b + c
    if tag == TAG_ELLIPSE:
        return a - c, b - d, a + c, b + d
    if tag == TAG_LINE:
        return min(a, c), min(b, d), max(a, c), max(b, d)
    return a, b, c, d


def device_box(mapping, record):
    """The box of a primitive in device pixels, or None when it cannot be found.

    Space of row 0: the primitive's own user space, before its transform. The record holds the
    INVERSE of the primitive's transform; the forward transform is its inverse, and the pixel is
    `((world - min) * s + t)` with the mapping of the first 8 floats. This is what
    `Primitive.screenBox` does (SVG.lean line 3478: `p.transform.apply`, then
    `(w.1-m.minX)*m.sx+m.tx`). The box is widened by 5 stroke widths plus 1 for a stroked
    primitive (the Lean margin is `max 2 (miterLimit/2) * width + 1`; the miter limit is not in
    the record, 5 is larger than the default of 4 and keeps a stroke from being missed)."""
    sx, sy, tx, ty, min_x, min_y = mapping[:6]
    x0, y0, x1, y1 = local_box(record)
    pad = 5 * record["strokeWidth"] + 1 if record["stroke"][3] != 0 else 0
    corners = [(x0 - pad, y0 - pad), (x1 + pad, y0 - pad), (x0 - pad, y1 + pad), (x1 + pad, y1 + pad)]
    inv = record["inverse"]
    if inv is not None:
        a, b, c, d, e, f = inv
        det = a * d - b * c
        if det == 0 or not math.isfinite(det):
            return None
        # forward = the inverse of the stored matrix
        fa, fb, fc, fd = d / det, -b / det, -c / det, a / det
        fe = (c * f - d * e) / det
        ff = (b * e - a * f) / det
        pts = [(fa * x + fc * y + fe, fb * x + fd * y + ff) for x, y in corners]
    else:
        pts = corners
    pixels = [((x - min_x) * sx + tx, (y - min_y) * sy + ty) for x, y in pts]
    if not all(math.isfinite(v) for p in pixels for v in p):
        return None
    xs, ys = [p[0] for p in pixels], [p[1] for p in pixels]
    return min(xs), min(ys), max(xs), max(ys)


def scene_stats(data_bytes, tiles_bytes, width, height):
    """Everything the gate reads from one frame's data and tile sections."""
    data = array("f")
    data.frombytes(data_bytes[:len(data_bytes) // 4 * 4])
    mapping, records, rows_left = decode_records(data)
    invisible = sum(r["rows"] for r in records if r["opacity"] == 0)
    off_canvas = 0
    for r in records:
        box = device_box(mapping, r)
        if box is not None and (box[2] < 0 or box[0] > width or box[3] < 0 or box[1] > height):
            off_canvas += r["rows"]
    out = {"rows": len(data) // 4, "primitives": len(records), "rowsLeft": rows_left,
           "invisibleRows": invisible, "offCanvasRows": off_canvas}
    out.update(tile_stats(tiles_bytes))
    return out


def tile_stats(tiles_bytes):
    """Items listed in each tile. Words: tile size, tiles across, tiles down, then the offsets of
    the lists of the tiles (tiles + 1 values); the difference of two offsets is the item count
    (as in tools/ios/perf/scene-stats.py)."""
    words = struct.unpack("<%dI" % (len(tiles_bytes) // 4), tiles_bytes[:len(tiles_bytes) // 4 * 4])
    if len(words) < 4:
        return {"tileItemsMax": 0, "tileItemsP90": 0, "tiles": 0}
    across, down = words[1], words[2]
    count = across * down
    offsets = words[3:4 + count]
    items = [offsets[i + 1] - offsets[i] for i in range(count)]
    if not items:
        return {"tileItemsMax": 0, "tileItemsP90": 0, "tiles": 0}
    ordered = sorted(items)
    return {"tileItemsMax": max(items), "tileItemsP90": ordered[int(count * 0.9)], "tiles": count}


# --------------------------------------------------------------------------------------------
# The frame loop
# --------------------------------------------------------------------------------------------


def percentile(values, q):
    ordered = sorted(values)
    return ordered[min(len(ordered) - 1, int(len(ordered) * q))]


def why_counts(text):
    """The counts of a turn answer's `layoutWhy` (`reason:count` items, separated by spaces;
    a reason may contain `:`)."""
    counts = collections.Counter()
    for item in (text or "").split():
        reason, _, n = item.rpartition(":")
        if reason and n.isdigit():
            counts[reason] += int(n)
    return counts


def frame_class_name(value):
    """The class of a render call from the reply's `frameClass`: `layout`, `paint` or `same`, as
    `WebDocument.frameClass` names it. The engine of main up to fac0f6b14 gave the name; the engine
    of the phone branch and later gives an object of counts (`WebDocument.frameClassJson`: layout,
    kept, repaint, paint, keptChrome, keptFrame), from which the name follows by the same rule."""
    if isinstance(value, dict):
        if value.get("layout", 0) > 0:
            return "layout"
        if value.get("repaint", 0) > 0 or value.get("paint", 0) > 0:
            return "paint"
        return "same"
    return value


def stats_extra(head):
    """The bytes that `"stats": true` adds to a packet's head (`frameClass`, `layoutWhy`), so that
    the byte metrics are those of a packet without them. The engine writes JSON with no spaces."""
    extra = 0
    if "frameClass" in head:
        extra += len(',"frameClass":' + json.dumps(head["frameClass"], separators=(",", ":")))
    if "layoutWhy" in head:
        extra += len(',"layoutWhy":' + json.dumps(head["layoutWhy"], separators=(",", ":")))
    return extra


PLAN_MODULE = "L4Factoidal/FrameCost/ScrollPlan.olean"
PLAN_BUILD = "lake build L4Factoidal.FrameCost.ScrollPlan"


def plan_lean_path():
    """The directory of the oleans for the plan of a `scroll.keep` page:
    FRAME_BUDGET_PLAN_LEAN_PATH, else the lake build of formal/lean4."""
    return os.environ.get("FRAME_BUDGET_PLAN_LEAN_PATH") or str(REPO / "formal/lean4/.lake/build/lib/lean")


def plan_missing(page, lean_path=None):
    """None when the page can run. For a `scroll.keep` page whose plan module has no olean: one
    line that names the command that builds it. The gate then counts the page as not run."""
    scroll = page.get("scroll")
    if scroll is None or not scroll.get("keep"):
        return None
    lean_path = lean_path or plan_lean_path()
    if (Path(lean_path) / PLAN_MODULE).exists():
        return None
    return ("no %s under %s: run `%s` in formal/lean4 (or set FRAME_BUDGET_PLAN_LEAN_PATH)"
            % (PLAN_MODULE, lean_path, PLAN_BUILD))


def run_page(lib, page, root=REPO):
    """Run the frame loop of one page: the same calls in the same order as
    tools/ios/replay-frame-loop.py with a fixed `step` (script session start, a presentation turn
    when the clock reaches `nextWake`, one binary render request for each frame). Returns
    (metrics, reported, recording). `recording` is the document `callgrind-loop.py` reads.

    As the hosts do (tools/ios/BubblePopView.m), each presentation turn has `compositor: true`
    and each render request `timelineMs` (the script clock of the frame): on a page whose
    animations the engine composites (CSS animations of `transform` and `opacity` only), the
    render computes the animated values from the timeline and `nextWake` asks no turn for them
    (docs/designissues/2026-12-03-css-compositor.md). The recording keeps the session start and
    each frame's turn, so that callgrind-loop.py can rebuild the session before its window.

    A page may give `start` (fields added to the session start, as the iOS host adds
    `instructionsPerMs` and `dangerouslyPermitAudio`) and `actions` (a list of `{atMs, actions}`:
    WebDriver input sources, each sent as a script session `actions` call before the presentation
    turn of the first frame at or after `atMs`, as a touch reaches the engine on the phone). Then
    two metrics count the layouts that turns make (the turn answer's `layouts`):
    `quietPresentationLayouts`, those of the presentation turns from `quietFrom` ms to the first
    input, and `layoutsPerInputMax`, the most of one input call.

    A page may give `layoutWindows` ({metric: [from ms, to ms]}). Then each render request has
    `"stats": true` (not in the recording; the bytes it adds to the head are not counted), and each
    metric is the number of render calls in its window whose work is a layout (`frameClass`). The
    reasons of those layouts (`layoutWhy` of the render answer) and of the layouts of the turns in
    the window (the turn answer's `layoutWhy`, counted since the session start) are in
    `info["layoutReasons"]`.

    A page may give `scroll` ({"step": PX, "layers": bool}). Then frame k sends the scroll fields
    of the desktop host: `shell.scroll` k x PX x scale rows (the position before the frame) and
    `nativeScroll`, and with `layers` also `layers:true` (the page band of the desktop and Hub
    hosts). The recording keeps these fields, so the callgrind jobs measure scroll frames. Without
    `layers`, the run fails when no answer gives a `scrollPosition` above 0 (a band answer gives
    none)."""
    replay = replay_module()
    html_path = (Path(root) / page["html"]).resolve()
    document = html_path.read_bytes()
    if page.get("append"):
        # `append`: text put after the document (a style and a script that make one change), so
        # that a page of the tree is measured with a change and no copy of it is committed. The
        # callgrind drivers read the document from the recording's path: the whole text is
        # written to a file of the temporary directory, one for each page name.
        document += page["append"].encode()
        html_path = Path(tempfile.gettempdir()) / ("frame-budget-%s.html" % page["name"])
        html_path.write_bytes(document)
    pw, ph = (int(x) for x in page["points"].split("x"))
    scale = page["scale"]
    width, height = int(-(-pw * scale // 1)), int(-(-ph * scale // 1))
    zoom = int(round(scale * 100))
    step, frames_n = page["step"], page["frames"]
    samples = set(page["sampleFrames"])
    scroll = page.get("scroll")
    last_scroll = None
    keep, keep_lines = None, []
    if scroll is not None and scroll.get("keep"):
        # `keep` ({"bandFrames": N, "budgetMb": M}): a host that holds bands and does what
        # `L4Factoidal.FrameCost.ScrollPlan.plan` says (replay-frame-loop.py, KeepBands). The plan
        # runs from the olean of that module: FRAME_BUDGET_PLAN_LEAN_PATH, else the lake build.
        lean_path = plan_lean_path()
        missing = plan_missing(page, lean_path)
        if missing:
            raise RuntimeError("scroll keep: " + missing)
        keep = replay.KeepBands(lean_path, scroll["keep"].get("bandFrames", 2), 16384,
                                int(scroll["keep"].get("budgetMb", 64) * 1e6))

    session = lib.web_session_new()
    if not session:
        raise RuntimeError("engine did not start")
    start_request = {"op": "scriptSession", "action": "start", "engine": "bubblepop", "url": "about:blank",
                     "width": width, "height": height, "zoomUnit": zoom}
    start_request.update(page.get("start", {}))
    pending = sorted(page.get("actions", []), key=lambda x: x["atMs"])
    first_input = pending[0]["atMs"] if pending else None
    quiet_from = page.get("quietFrom")
    quiet_layouts, quiet_turns, input_layouts, input_instructions = 0, 0, [], []
    # for each frame with input: the layouts of its input calls and of its presentation turn
    input_frame_layouts = []
    start, _ = replay.query(lib, session, document, start_request, width, height)
    start = start or {}
    windows = page.get("layoutWindows") or {}
    # (frame time, frameClass, layoutWhy) of each render call; (frame time, counts) of each turn
    render_why, turn_why = [], []
    why_before = why_counts(start.get("layoutWhy"))
    if why_before:
        turn_why.append((0, why_before))
    script_session = start.get("session")
    commands = start.get("commands")
    clock = start.get("clock", 0) or 0
    initial_clock = clock
    wake = None
    animated = None
    turns = 0
    recorded, frames = [], []
    sampled = []
    for index in range(frames_n):
        now = index * step
        elapsed = now + initial_clock
        presentation_ms = 0.0
        turn_request = None
        inputs_now = []
        frame_layouts = 0
        while pending and script_session is not None and pending[0]["atMs"] <= now:
            act = pending.pop(0)
            input_request = {"op": "scriptSession", "action": "actions", "session": script_session,
                             "zoomUnit": zoom, "actions": act["actions"]}
            reply, input_ms = replay.query(lib, session, b"", input_request, width, height)
            reply = reply or {}
            if reply.get("error"):
                lib.web_session_free(session)
                raise RuntimeError("engine error in the input at %s ms: %s" % (act["atMs"], reply["error"]))
            inputs_now.append(input_request)
            presentation_ms += input_ms
            input_layouts.append(reply.get("layouts") or 0)
            frame_layouts += reply.get("layouts") or 0
            input_instructions.append(reply.get("instructions") or 0)
            why_now = why_counts(reply.get("layoutWhy"))
            if why_now - why_before:
                turn_why.append((now, why_now - why_before))
            why_before = why_now
            wake = reply.get("nextWake")
            clock = reply.get("clock", clock)
            if isinstance(reply.get("animated"), list):
                animated = reply["animated"]
            if isinstance(reply.get("commands"), list):
                commands = reply["commands"]
        if script_session is not None and (index == 0 or (wake is not None and elapsed >= wake)):
            advance = max(0, elapsed - clock)
            turn_request = {"op": "scriptSession", "action": "presentation", "session": script_session,
                            "ms": advance, "full": True, "zoomUnit": zoom, "compositor": True}
            turn, turn_ms = replay.query(lib, session, b"", turn_request, width, height)
            presentation_ms += turn_ms
            turn = turn or {}
            turns += 1
            if (quiet_from is not None and now >= quiet_from and not inputs_now and
                    (first_input is None or now < first_input)):
                quiet_turns += 1
                quiet_layouts += turn.get("layouts") or 0
            frame_layouts += turn.get("layouts") or 0
            why_now = why_counts(turn.get("layoutWhy"))
            if why_now - why_before:
                turn_why.append((now, why_now - why_before))
            why_before = why_now
            wake = turn.get("nextWake")
            clock = turn.get("clock", clock)
            if isinstance(turn.get("animated"), list):
                animated = turn["animated"]
            if isinstance(turn.get("commands"), list):
                commands = turn["commands"]
        # the fixed fields of the app's request (tools/ios/BubblePopView.m; test_render_request.py)
        request = {"cpu": False, "nativeAnimation": True, "layoutSections": True, "animationTime": now,
                   "checks": False, "zoomUnit": zoom}
        if animated is not None:
            request["animated"] = animated
        if commands is not None:
            request["commands"] = commands
        if script_session is not None:
            request["timelineMs"] = elapsed
        if scroll is not None:
            # the scroll fields of the desktop host (labs/demos/foafnaut/native-desktop/src/main.rs):
            # the position before the frame, in rows of the frame (CSS px x scale)
            request["shell"] = {"scroll": index * scroll["step"] * zoom // 100}
            request["nativeScroll"] = True
            # the Rust desktop host does not ask for the layout as sections
            request.pop("layoutSections", None)
            if scroll.get("layers"):
                request["layers"] = True
        asked = None
        if keep is not None:
            # the host holds bands: it calls the engine only when the plan asks for a band
            calls_now = []

            def call(req):
                packet_, ms_ = render_packet(lib, session, document, dict(req, stats=True) if windows else req,
                                             width, height)
                head_, sections_ = split_packet(packet_)
                calls_now.append((req, packet_, head_, sections_, ms_))
                return head_, [len(s) for s in sections_], ms_
            keep_lines.append(keep.frame(index, request, call, width))
            if not calls_now:
                frames.append({"dataBytes": 0, "tileBytes": 0, "packetBytes": 0, "renderMs": 0.0,
                               "presentationMs": presentation_ms})
                continue
            asked = calls_now[0]
            request = asked[0]
        entry = dict(request, turn=turn_request) if turn_request is not None else dict(request)
        if inputs_now:
            entry["inputs"] = inputs_now
            input_frame_layouts.append(frame_layouts)
        recorded.append(entry)
        if asked is not None:
            _, packet, head, sections, render_ms = asked
        else:
            live = dict(request, stats=True) if windows else request
            packet, render_ms = render_packet(lib, session, document, live, width, height)
            head, sections = split_packet(packet)
        if head.get("error") and index == 0:
            lib.web_session_free(session)
            raise RuntimeError("engine error in frame 0: %s" % head["error"])
        if scroll is not None:
            last_scroll = head.get("scrollPosition", last_scroll)
        if windows:
            render_why.append((now, frame_class_name(head.get("frameClass")), head.get("layoutWhy")))
        data_bytes = len(sections[head["dataSection"]]) if "dataSection" in head else 0
        tile_bytes = len(sections[head["tilesSection"]]) if "tilesSection" in head else 0
        frames.append({"dataBytes": data_bytes, "tileBytes": tile_bytes,
                       "packetBytes": len(packet) - (stats_extra(head) if windows else 0),
                       "renderMs": render_ms, "presentationMs": presentation_ms})
        if index in samples and "dataSection" in head:
            stats = scene_stats(sections[head["dataSection"]], sections[head["tilesSection"]],
                                head.get("width", width), head.get("height", height))
            stats["frame"] = index
            sampled.append(stats)
    lib.web_session_free(session)
    keep_summary = None
    if keep is not None:
        keep_summary = keep.summary(keep_lines)
        keep.close()
    # A band answer (`layers:true`) gives no scrollPosition: the host scrolls inside the band.
    if scroll is not None and not scroll.get("layers") and not last_scroll:
        raise RuntimeError("the page did not scroll: no render answer gave a scrollPosition above 0 "
                           "(is the page taller than the view?)")

    metrics = {
        "dataBytesMax": max(f["dataBytes"] for f in frames),
        "tileBytesMax": max(f["tileBytes"] for f in frames),
        "packetBytesMax": max(f["packetBytes"] for f in frames),
        "rowsMax": max(f["dataBytes"] for f in frames) // 16,
        "presentationTurns": turns,
        "turnsPerFrame": round(turns / len(frames), 4),
    }
    if keep_summary is not None:
        metrics["keptEngineCalls"] = keep_summary["engineCalls"]
        metrics["keptWaitFrames"] = keep_summary["waitFrames"]
        metrics["keptRenderFrames"] = keep_summary["renderFrames"]
        metrics["keptBandBytesMax"] = keep_summary["peakBandBytes"]
    notrun = {}
    if quiet_from is not None:
        metrics["quietPresentationLayouts"] = quiet_layouts
        metrics["quietPresentationTurns"] = quiet_turns
    if page.get("actions"):
        if input_layouts:
            metrics["layoutsPerInputMax"] = max(input_layouts)
            metrics["layoutsPerInputFrameMax"] = max(input_frame_layouts)
            metrics["inputInstructionsMax"] = max(input_instructions)
        else:
            notrun["layoutsPerInputMax"] = "no input was due within the frames"
    reasons = {}
    for name, (lo, hi) in windows.items():
        laid = [(t, why) for t, c, why in render_why if c == "layout" and lo <= t < hi]
        metrics[name] = len(laid)
        turns_in = collections.Counter()
        for t, counts in turn_why:
            if lo <= t < hi:
                turns_in.update(counts)
        reasons[name] = {"window": [lo, hi], "renderLayoutCalls": len(laid),
                         "render": dict(collections.Counter(why or "none" for _, why in laid).most_common()),
                         "turnLayouts": sum(turns_in.values()), "turn": dict(turns_in.most_common())}
    if sampled:
        metrics["invisibleRowsMax"] = max(s["invisibleRows"] for s in sampled)
        metrics["offCanvasRowsMax"] = max(s["offCanvasRows"] for s in sampled)
        metrics["tileItemsMax"] = max(s["tileItemsMax"] for s in sampled)
        metrics["tileItemsP90"] = max(s["tileItemsP90"] for s in sampled)
        metrics["sceneRowsNotDecoded"] = max(s["rowsLeft"] for s in sampled)
    else:
        for name in ("invisibleRowsMax", "offCanvasRowsMax", "tileItemsMax", "tileItemsP90"):
            notrun[name] = "no sample frame has a scene"
    steady = frames[3:] or frames
    engine = [f["renderMs"] + f["presentationMs"] for f in frames]
    reported = {
        "renderMsMedian": round(statistics.median(f["renderMs"] for f in steady), 2),
        "renderMsP95": round(percentile([f["renderMs"] for f in steady], 0.95), 2),
        "renderMsMax": round(max(f["renderMs"] for f in steady), 2),
        "turnMsMedian": round(statistics.median(f["presentationMs"] for f in steady), 2),
    }
    for limit in ENGINE_FRAMES:
        reported["framesAbove%sMs" % str(limit).replace(".", "_")] = sum(1 for t in engine if t > limit)
    recording = {"html": str(html_path), "width": width, "height": height, "start": start_request,
                 "requests": recorded}
    info = {"scriptSession": script_session is not None, "width": width, "height": height,
            "zoom": zoom, "sampled": sampled, "initialClock": initial_clock, "frames": len(frames),
            "turns": turns, "layoutReasons": reasons}
    return metrics, reported, notrun, recording, info


# --------------------------------------------------------------------------------------------
# Callgrind
# --------------------------------------------------------------------------------------------

_NUM = r"[0-9][0-9,]*"


def parse_annotate(text):
    """Parse the output of `callgrind_annotate --inclusive=yes --threshold=100`.
    Returns (total, rows): the program total of `Ir` and a list of (count, symbol) with the
    inclusive count of each function line. Lines of both annotate formats are read: a count
    (digits with commas, optionally followed by a percentage in parentheses) then the file and
    function text."""
    total = None
    rows = []
    for line in text.splitlines():
        m = re.match(r"^\s*(%s)\s+(?:\([ 0-9.,]+%%\)\s+)?PROGRAM TOTALS" % _NUM, line)
        if m:
            total = int(m.group(1).replace(",", ""))
            continue
        m = re.match(r"^\s*(%s)\s+(?:\([ 0-9.,]+%%\)\s+)?(?:\*\s+)?(\S.*)$" % _NUM, line)
        if m and total is not None:
            name = re.sub(r"\s*\[[^\]]*\]$", "", m.group(2).strip())   # the library path
            name = re.sub(r"^[^\s:]*:(?=\S)", "", name)                  # the file part (`???:`)
            rows.append((int(m.group(1).replace(",", "")), name))
    if total is None:
        m = re.search(r"Collected\s*:\s*(%s)" % _NUM, text)
        if m:
            total = int(m.group(1).replace(",", ""))
    return total, rows


def hot_share(total, rows, patterns):
    """For each pattern, the largest inclusive count among the symbols that contain it, as a
    percentage of `total` (sums nothing: rows overlap where one function calls another). None
    when no symbol matches the pattern; 0.0 is never produced for a missing symbol."""
    out = {}
    for pattern in patterns:
        best = 0
        for count, name in rows:
            if pattern in name and count > best:
                best = count
        # Recursive functions are listed more than once and can exceed the total: cap at 100.
        out[pattern] = min(100.0, round(100.0 * best / total, 2)) if total and best else 0.0
    return out


def run_callgrind(command, workdir, timeout=1800, threads=False):
    """Run `valgrind --tool=callgrind --instr-atstart=no COMMAND` in WORKDIR, where COMMAND is a
    driver that writes `ready` (its process id) after its warm-up, waits for `go`, writes `ran`
    and waits for `quit` (tools/ios/perf/callgrind-loop.py and tools/frame-budget/callgrind-turns.py).
    Instrumentation is turned on after the warm-up and off after the calls. Returns the path of
    the dump of the measured calls. Jobs are run one at a time by the caller. With `threads`,
    valgrind runs with `--separate-threads=yes` and the dump is that of the first thread (the
    driver's thread, which calls the engine): the sound render thread and other Lean tasks are
    not counted."""
    workdir = Path(workdir)
    workdir.mkdir(parents=True, exist_ok=True)
    for name in ("ready", "go", "ran", "quit"):
        (workdir / name).unlink(missing_ok=True)
    for old in workdir.glob("callgrind.out*"):
        old.unlink()
    log = open(workdir / "run.log", "w")
    proc = subprocess.Popen(
        ["valgrind", "--tool=callgrind", "--instr-atstart=no"] +
        (["--separate-threads=yes"] if threads else []) +
        ["--callgrind-out-file=%s" % (workdir / "callgrind.out")] + command,
        cwd=workdir, stdout=log, stderr=subprocess.STDOUT)
    try:
        deadline = time.time() + timeout
        while not (workdir / "ready").exists():
            if proc.poll() is not None or time.time() > deadline:
                raise RuntimeError("callgrind job did not reach the end of its warm-up; see %s" % (workdir / "run.log"))
            time.sleep(0.5)
        pid = (workdir / "ready").read_text().strip()
        subprocess.run(["callgrind_control", "-i", "on", pid], check=True, capture_output=True)
        (workdir / "go").write_text("")
        while not (workdir / "ran").exists():
            if proc.poll() is not None or time.time() > deadline:
                raise RuntimeError("callgrind job did not finish its calls; see %s" % (workdir / "run.log"))
            time.sleep(0.5)
        subprocess.run(["callgrind_control", "-d", pid], check=True, capture_output=True)
        subprocess.run(["callgrind_control", "-i", "off", pid], capture_output=True)
        (workdir / "quit").write_text("")
        proc.wait(timeout=120)
    finally:
        if proc.poll() is None:
            proc.kill()
        log.close()
    dump = workdir / ("callgrind.out.1-01" if threads else "callgrind.out.1")
    if not dump.exists():
        raise RuntimeError("callgrind wrote no dump of the measured calls in %s" % workdir)
    return dump


def annotate(dump):
    out = subprocess.run(["callgrind_annotate", "--inclusive=yes", "--threshold=100", str(dump)],
                         check=True, capture_output=True, text=True).stdout
    return parse_annotate(out)


def canvas_frame_metrics(lib_path, page, workdir):
    """The callgrind metric of a page with `compositeHost` ("layers" or "plain"): the instructions
    of one whole frame of the host's engine thread (the input calls that are due, the presentation
    turn and the render call), over the frames `canvasFrames` [first, last), with the request
    fields of the iOS and Android view hosts (driver tools/frame-budget/callgrind-canvas-frames.py).
    Issue https://github.com/danbri/factoidal-core/issues/1561: Particle Rex, about 72 M
    instructions a frame on the phones' path (layers on) before the repairs of 2026-12-09.
    Returns (metrics, notrun)."""
    names = ("instructionsPerCanvasFrame", "canvasAnswerBytesMax")
    if shutil.which("valgrind") is None or shutil.which("callgrind_annotate") is None:
        return {}, {k: "valgrind (callgrind) is not installed" for k in names}
    workdir = Path(workdir)
    workdir.mkdir(parents=True, exist_ok=True)
    page_path = workdir / "page.json"
    page_path.write_text(json.dumps(page))
    driver = HERE / "frame-budget" / "callgrind-canvas-frames.py"
    dump = run_callgrind([sys.executable, str(driver), str(Path(lib_path).resolve()), str(page_path)],
                         workdir / "frames", timeout=3600, threads=True)
    total, _ = annotate(dump)
    first, last = page["canvasFrames"]
    # run.log holds valgrind's lines too: the driver's summary is its last JSON object line
    summary = json.loads([line for line in (workdir / "frames" / "run.log").read_text().splitlines()
                          if line.startswith("{")][-1])
    metrics = {"instructionsPerCanvasFrame": total // (last - first),
               "canvasAnswerBytesMax": summary["answerBytesMax"]}
    notrun = {}
    want = last - first if page["compositeHost"] == "layers" else 0
    if summary["compositeFrames"] != want:
        raise RuntimeError("page %s: %d of %d frames were composite frames, expected %d" % (
            page["name"], summary["compositeFrames"], last - first, want))
    return metrics, notrun


def instruction_metrics(lib_path, recording, page, info, patterns, workdir):
    """The callgrind metrics of one page, three jobs one after the other.
    Returns (metrics, notrun)."""
    if shutil.which("valgrind") is None or shutil.which("callgrind_annotate") is None:
        reason = "valgrind (callgrind) is not installed"
        return {}, {k: reason for k in ("instructionsPerRenderCall", "instructionsPerRepeatedCall",
                                        "instructionsPerPresentationTurn")}
    workdir = Path(workdir)
    # The callgrind jobs run in WORKDIR: a relative library path would not resolve there, and the
    # job ends before its warm-up (seen 2026-12-03 with --lib labs/demos/...).
    lib_path = Path(lib_path).resolve()
    rec_path = workdir / "recording.json"
    workdir.mkdir(parents=True, exist_ok=True)
    rec_path.write_text(json.dumps(recording))
    first, last = page["profileFrames"]
    calls = 8
    metrics, notrun = {}, {}
    loop = REPO / "tools/ios/perf/callgrind-loop.py"
    # 1. Changed frames: calls over the window of recorded requests.
    dump = run_callgrind([sys.executable, str(loop), str(lib_path), str(rec_path), str(first), str(last),
                          str(calls)], workdir / "render")
    total, rows = annotate(dump)
    metrics["instructionsPerRenderCall"] = total // calls
    for pattern, share in hot_share(total, rows, patterns).items():
        metrics["hotShare." + pattern] = share
    # 2. The same request again and again.
    dump = run_callgrind([sys.executable, str(loop), str(lib_path), str(rec_path), str(first), str(first + 1),
                          str(calls)], workdir / "repeat")
    total, _ = annotate(dump)
    metrics["instructionsPerRepeatedCall"] = total // calls
    # 2b. Pages with `layersAsked`: the same repeated request with the composite fields of
    # BubblePopView (compositeLayers 1), as a percentage of 2. A page with no layer must cost the
    # same with layers asked (record docs/designissues/2026-12-03-gpu-compositor-layers.md,
    # section 11.6: the fallback field was 316% of layers off on status.html until f563c9f2a).
    if page.get("layersAsked"):
        asked = dict(recording, requests=[dict(r, compositeLayers=1, compositeHave=[], compositeShaders=1,
                                               layerLimits={"textureDimension": 8192})
                                          for r in recording["requests"]])
        asked_path = workdir / "recording-layers.json"
        asked_path.write_text(json.dumps(asked))
        dump = run_callgrind([sys.executable, str(loop), str(lib_path), str(asked_path), str(first),
                              str(first + 1), str(calls)], workdir / "repeat-layers")
        asked_total, _ = annotate(dump)
        off = metrics["instructionsPerRepeatedCall"]
        metrics["layersAskedPercent"] = round(100.0 * (asked_total // calls) / off, 1) if off else None
    # 3. Presentation turns.
    if info["scriptSession"] and info.get("turns", 1):
        turns = HERE / "frame-budget" / "callgrind-turns.py"
        dump = run_callgrind([sys.executable, str(turns), str(lib_path), recording["html"],
                              str(info["width"]), str(info["height"]), str(info["zoom"]),
                              str(first * page["step"]), str(page["step"]), str(calls)], workdir / "turns")
        total, _ = annotate(dump)
        metrics["instructionsPerPresentationTurn"] = total // calls
    else:
        metrics["instructionsPerPresentationTurn"] = None
        notrun["instructionsPerPresentationTurn"] = "the page needs no presentation turn"
    return metrics, notrun

# lean_mark_mt: a value made shared between threads (a forced Thunk.mk, a value set into a
# persistent IO.Ref, a task result): each later increment and decrement of every object in it is a
# locked operation. Lean 4.33 does those inline (no lean_inc_ref_cold), so callgrind counts each as
# one instruction and only the marks can be counted; CPU time shows the rest.
# lean_dec_ref_cold: a decrement of a shared object, AND the free of an unshared one (count 1).
DEFAULT_CALLS_WATCH = ["lean_nat_big_mod", "lean_float_to_string", "lean_mark_mt", "lean_dec_ref_cold"]


def call_counts(dump_text, names):
    """The calls of each function in `names` in a callgrind dump (the sum of the `calls=` lines
    whose callee is that function; a name matches the function name exactly). Callgrind writes a
    name once with its number (`cfn=(12) name`) and then the number alone (`cfn=(12)`); both are
    read. Counts are of calls made by the collected code: with `--toggle-collect`, the calls inside
    the engine call."""
    ids = {}
    counts = {name: 0 for name in names}
    callee = None
    for line in dump_text.splitlines():
        if line.startswith(("fn=", "cfn=")):
            key, _, rest = line.partition("=")
            m = re.match(r"\((\d+)\)(?:\s+(.*))?$", rest)
            if m:
                if m.group(2):
                    ids[m.group(1)] = m.group(2).strip()
                name = ids.get(m.group(1))
            else:
                name = rest.strip()
            callee = name if key == "cfn" else None
        elif line.startswith("calls=") and callee is not None:
            if callee in counts:
                counts[callee] += int(line[6:].split()[0])
            callee = None
    return counts


def layout_render_metrics(lib_path, recording, page, calls_watch, workdir, timeout=3600):
    """`instructionsLayoutRender` and `calls.NAME` (pages with `layoutRender`): the engine call of
    the first render call with a new layout at or after `layoutRender.fromMs`, on the calling
    thread only. valgrind runs with `--collect-atstart=no --toggle-collect=web_document_compile*`;
    the driver (tools/frame-budget/callgrind-layout-render.py) gates each render call from
    `fromMs`, and the counters are zeroed before it and dumped after it. Returns (metrics, notrun,
    detail); detail has the `animationTime` and `layoutWhy` of the measured call. The method of
    section 9.21 of docs/designissues/2026-12-03-bubblepopview-frame-path.md: the counts are of
    the calling thread only (no sound thread, no tile listing tasks)."""
    names = ["instructionsLayoutRender"] + ["calls." + c for c in calls_watch]
    if shutil.which("valgrind") is None or shutil.which("callgrind_control") is None:
        return {}, {k: "valgrind (callgrind) is not installed" for k in names}, {}
    workdir = Path(workdir)
    workdir.mkdir(parents=True, exist_ok=True)
    lib_path = Path(lib_path).resolve()
    rec_path = workdir / "recording.json"
    rec_path.write_text(json.dumps(recording))
    for old in list(workdir.glob("callgrind.out*")) + [workdir / x for x in ("ready", "go", "ran", "next", "done")]:
        old.unlink(missing_ok=True)
    driver = HERE / "frame-budget" / "callgrind-layout-render.py"
    log = open(workdir / "run.log", "w")
    proc = subprocess.Popen(
        ["valgrind", "--tool=callgrind", "--collect-atstart=no", "--toggle-collect=web_document_compile*",
         "--callgrind-out-file=%s" % (workdir / "callgrind.out"),
         sys.executable, str(driver), str(lib_path), str(rec_path), str(page["layoutRender"]["fromMs"])],
        cwd=workdir, stdout=log, stderr=subprocess.STDOUT,
        env=dict(os.environ, FOAFNAUT_AUDIO_SINK=os.environ.get("FOAFNAUT_AUDIO_SINK", "null")))
    deadline = time.time() + timeout
    dumps = 0
    last_kind = None
    try:
        while True:
            while not (workdir / "ready").exists() and not (workdir / "done").exists():
                if proc.poll() is not None or time.time() > deadline:
                    raise RuntimeError("layout render job ended early; see %s" % (workdir / "run.log"))
                time.sleep(0.2)
            if not (workdir / "ready").exists():
                break
            pid = (workdir / "ready").read_text().strip()
            (workdir / "ready").unlink()
            if not pid.isdigit():
                raise RuntimeError("layout render job: bad process id %r" % pid)
            subprocess.run(["callgrind_control", "-z", pid], check=True, capture_output=True)
            (workdir / "go").write_text("")
            while not (workdir / "ran").exists():
                if proc.poll() is not None or time.time() > deadline:
                    raise RuntimeError("layout render job did not finish its call; see %s" % (workdir / "run.log"))
                time.sleep(0.2)
            last_kind = (workdir / "ran").read_text().strip()
            (workdir / "ran").unlink()
            subprocess.run(["callgrind_control", "-d", pid], check=True, capture_output=True)
            dumps += 1
            (workdir / "next").write_text("")
        proc.wait(timeout=300)
    finally:
        if proc.poll() is None:
            proc.kill()
        log.close()
    if last_kind != "layout":
        reason = "no render call with a new layout from %d ms" % page["layoutRender"]["fromMs"]
        return {}, {k: reason for k in names}, {}
    dump = workdir / ("callgrind.out.%d" % dumps)
    if not dump.exists():
        raise RuntimeError("callgrind wrote no dump %s" % dump)
    text = dump.read_text(errors="replace")
    m = re.search(r"^summary:\s*(\d+)", text, re.M) or re.search(r"^totals:\s*(\d+)", text, re.M)
    metrics = {"instructionsLayoutRender": int(m.group(1)) if m else None}
    for name, count in call_counts(text, calls_watch).items():
        metrics["calls." + name] = count
    # the time and the reason of the measured call (the JSON lines that the driver printed)
    detail = {}
    for line in (workdir / "run.log").read_text(errors="replace").splitlines():
        if line.startswith("{"):
            try:
                detail.update(json.loads(line))
            except ValueError:
                pass
    return metrics, {}, {k: detail.get(k) for k in ("animationTime", "layoutWhy")}


DEFAULT_FIRST_TURN_CALLS_WATCH = ["lean_int_big_mod", "lp_l4factoidal_L4Factoidal_Rendering_CssValues_expandF",
                                  "lean_mark_mt", "lean_dec_ref_cold"]


def first_turn_metrics(lib_path, recording, calls_watch, workdir, timeout=3600):
    """`instructionsFirstTurn` and `firstTurnCalls.NAME` (pages with `"firstTurn": true`): the
    presentation turn of the first recorded request (the page's first second: script start, the
    first style and layout of every element) on the calling thread only, with
    tools/ios/perf/callgrind-gates.sh (gates session.new, session.start, turn 0, render 0; the
    turn is dump 3, thread 01). Issue 1398 (https://github.com/danbri/factoidal-core/issues/1398):
    on the page of the app the turn was 8,864 M (build 13), with 240,116 `lean_int_big_mod`
    (`%` of a script) and 850 shorthand expansions in each cascade. Returns (metrics, notrun)."""
    names = ["instructionsFirstTurn"] + ["firstTurnCalls." + c for c in calls_watch]
    if shutil.which("valgrind") is None or shutil.which("callgrind_control") is None:
        return {}, {k: "valgrind (callgrind) is not installed" for k in names}
    workdir = Path(workdir)
    workdir.mkdir(parents=True, exist_ok=True)
    rec_path = workdir / "recording.json"
    rec_path.write_text(json.dumps(recording))
    out = workdir / "gates"
    gates = REPO / "tools/ios/perf/callgrind-gates.sh"
    done = subprocess.run(["bash", str(gates), str(Path(lib_path).resolve()), str(rec_path), "0", str(out)],
                          capture_output=True, text=True, timeout=timeout)
    # labels.txt: one line "N LABEL" for each dump, N from 1
    lines = (out / "labels.txt").read_text().splitlines() if (out / "labels.txt").exists() else []
    labels = {label: n for n, label in (line.split(" ", 1) for line in lines if " " in line)}
    if done.returncode != 0 or "0.turn" not in labels:
        reason = "callgrind-gates.sh ended with %d and no turn 0 (%s)" % (done.returncode, out / "run.err")
        return {}, {k: reason for k in names}
    dump = out / ("callgrind.out.%s-01" % labels["0.turn"])
    text = dump.read_text(errors="replace")
    m = re.search(r"^summary:\s*(\d+)", text, re.M) or re.search(r"^totals:\s*(\d+)", text, re.M)
    metrics = {"instructionsFirstTurn": int(m.group(1)) if m else None}
    for name, count in call_counts(text, calls_watch).items():
        metrics["firstTurnCalls." + name] = count
    return metrics, {}


# --------------------------------------------------------------------------------------------
# Static counts (tools/lean-literal-parse-audit.py)
# --------------------------------------------------------------------------------------------


def parse_audit_counts(sites_line, conversions_line, floats_line):
    """The counts from the three `--count` lines of tools/lean-literal-parse-audit.py."""
    out = {}
    m = re.match(r"\s*(\d+) sites in", sites_line)
    out["literalParseSites"] = int(m.group(1)) if m else None
    m = re.match(r"\s*(\d+) calls of Float\.ofNat or Float\.ofInt", conversions_line)
    out["coreConversions"] = int(m.group(1)) if m else None
    m = re.search(r": (\d+) slow case, (\d+) parse,", floats_line)
    out["floatLiteralsSlowCase"] = int(m.group(1)) if m else None
    out["floatLiteralsParse"] = int(m.group(2)) if m else None
    return out


def static_counts(ir_dir):
    """Run the audit three times; returns (metrics, notrun)."""
    names = ("literalParseSites", "coreConversions", "floatLiteralsParse", "floatLiteralsSlowCase")
    if not ir_dir:
        return {}, {n: "no --ir directory given" for n in names}
    if not Path(ir_dir).is_dir():
        return {}, {n: "--ir directory does not exist: %s" % ir_dir for n in names}
    tool = REPO / "tools/lean-literal-parse-audit.py"
    lines = []
    for mode in ([], ["--conversions"], ["--float-literals"]):
        p = subprocess.run([sys.executable, str(tool)] + mode + ["--count", str(ir_dir)],
                           capture_output=True, text=True)
        if p.returncode != 0:
            reason = "audit exited %d: %s" % (p.returncode, p.stderr.strip()[:200])
            return {}, {n: reason for n in names}
        lines.append(p.stdout.strip().splitlines()[-1] if p.stdout.strip() else "")
    counts = parse_audit_counts(*lines)
    metrics = {k: v for k, v in counts.items() if v is not None}
    notrun = {k: "audit output not understood: %r" % lines for k, v in counts.items() if v is None}
    return metrics, notrun


# --------------------------------------------------------------------------------------------
# Budgets
# --------------------------------------------------------------------------------------------

UNITS = (("hotShare.", "% of render call"), ("instructions", "instructions"),
         ("Bytes", "bytes"), ("Rows", "rows"), ("rowsMax", "rows"), ("tileItems", "items in a tile"),
         ("presentationTurns", "turns"), ("turnsPerFrame", "turns per frame"),
         ("PresentationTurns", "turns"), ("Layouts", "layouts"), ("layoutsPer", "layouts"),
         ("layoutRenderCalls", "layout render calls"),
         ("literalParseSites", "sites"), ("coreConversions", "sites"),
         ("floatLiterals", "sites"), ("layersAsked", "% of layers off"), ("calls.", "calls"),
         ("TurnCalls.", "calls"), ("Kernels", "kernels"), ("WholeStyles", "whole-document cascades"))


def unit_of(metric):
    for key, unit in UNITS:
        if key in metric:
            return unit
    return ""


def fmt(metric, value):
    if value is None:
        return "-"
    if isinstance(value, float) and not value.is_integer():
        text = ("%.4g" % value) if abs(value) < 1000 else "{:,.0f}".format(value)
    else:
        text = "{:,}".format(int(value))
    unit = unit_of(metric)
    if unit.startswith("%"):
        return text + unit
    return "%s %s" % (text, unit) if unit else text


def flatten(measure):
    """{(group, metric): (value, notrun reason)} for every gated metric of a `measure` result."""
    out = {}
    for group, body in [(name, p) for name, p in measure.get("pages", {}).items()] + \
            [("engine", measure.get("engine", {}))]:
        for metric, value in body.get("metrics", {}).items():
            out[(group, metric)] = (value, None)
        for metric, reason in body.get("notRun", {}).items():
            out.setdefault((group, metric), (None, reason))
    return out


def check(value, budget):
    """The status of one metric against its budget entry: PASS, FAIL, XFAIL, STALE or NOT RUN.

    - no value: NOT RUN
    - value above `max`: FAIL (a regression, whatever `xfail` says)
    - `xfail` set and value above `target`: XFAIL
    - `xfail` set and value at or below `target`: STALE (fails: remove `xfail`, lower `max`)
    - otherwise PASS"""
    if value is None:
        return "NOT RUN"
    if value > budget["max"]:
        return "FAIL"
    target = budget.get("target")
    if budget.get("xfail"):
        return "XFAIL" if target is None or value > target else "STALE"
    return "PASS"


def evaluate(measure, budgets, require_all=False):
    """Compare a measure result with budgets. Returns (lines, exit_code). Each line is
    (status, page, metric, value, reason, budget). Exit 0 only when no line is FAIL or STALE
    (and, with `require_all`, none is NOT RUN)."""
    values = flatten(measure)
    lines = []
    groups = dict(budgets.get("pages", {}))
    groups["engine"] = budgets.get("engine", {})
    for group in sorted(groups, key=lambda g: (g == "engine", g)):
        for metric, budget in groups[group].items():
            value, reason = values.get((group, metric), (None, "not measured"))
            status = check(value, budget)
            lines.append((status, group, metric, value, reason, budget))
    bad = {"FAIL", "STALE"} | ({"NOT RUN"} if require_all else set())
    code = 1 if any(l[0] in bad for l in lines) else 0
    return lines, code


def format_line(line):
    status, group, metric, value, reason, budget = line
    if status == "NOT RUN":
        return "%-7s  %s  %s  (%s)" % (status, group, metric, reason or "not measured")
    text = "%-7s  %s  %s  %s  (max %s, target %s)" % (
        status, group, metric, fmt(metric, value), fmt(metric, budget["max"]),
        "none" if budget.get("target") is None else fmt(metric, budget["target"]))
    if budget.get("xfail") and status in ("XFAIL", "STALE"):
        text += "  " + budget["xfail"]
    if status == "STALE":
        text += "  (at or below target: remove xfail and lower max)"
    if status == "FAIL" and budget.get("finding"):
        text += "  (finding %s)" % budget["finding"]
    return text


def round_up(value):
    """`max` for a measured value: value plus 5 percent, rounded up (to a whole number for a
    count, to 2 decimals for a share or a ratio)."""
    raised = value * 1.05
    if isinstance(value, int) or float(value).is_integer() and abs(value) >= 100:
        return int(math.ceil(raised - 1e-9))
    return math.ceil(raised * 100 - 1e-9) / 100


def ratchet(measure, budgets):
    """A copy of `budgets` in which `max` is the measured value plus 5 percent where that is
    below the current `max`, and `xfail` is cleared where the value is at or below `target`.
    Returns (new budgets, list of change descriptions)."""
    values = flatten(measure)
    new = json.loads(json.dumps(budgets))
    changes = []
    groups = dict(new.get("pages", {}))
    groups["engine"] = new.get("engine", {})
    for group, entries in groups.items():
        for metric, budget in entries.items():
            value = values.get((group, metric), (None, None))[0]
            if value is None:
                continue
            target = budget.get("target")
            if budget.get("xfail") and target is not None and value <= target:
                changes.append("%s %s: value %s is at or below target %s; xfail cleared" % (group, metric, value, target))
                budget["xfail"] = None
            wanted = round_up(value)
            if wanted < budget["max"]:
                changes.append("%s %s: max %s -> %s" % (group, metric, budget["max"], wanted))
                budget["max"] = wanted
    return new, changes


# Metrics that `compare` gates, and the relative increase that fails it.
GATED_TOLERANCE = {"instructions": 0.03}
DEFAULT_TOLERANCE = 0.05


def tolerance_of(metric):
    for key, tol in GATED_TOLERANCE.items():
        if metric.startswith(key):
            return tol
    return DEFAULT_TOLERANCE


def compare_measures(a, b):
    """One line for each metric of both results; a metric of B more than 5 percent above A (3
    percent for instruction counts) is a regression. `hotShare` values are shown, not gated (a
    share rises when the total falls). Returns (lines, regressions)."""
    va, vb = flatten(a), flatten(b)
    lines, regressions = [], []
    for key in sorted(set(va) | set(vb), key=lambda k: (k[0] == "engine", k)):
        x, y = va.get(key, (None, None))[0], vb.get(key, (None, None))[0]
        group, metric = key
        if x is None and y is None:
            continue                       # not measured on either side (no --instructions, no --ir)
        if x is None or y is None:
            lines.append("%s  %s  A %s  B %s  (not compared)" % (group, metric, fmt(metric, x), fmt(metric, y)))
            continue
        ratio = (y / x) if x else (1.0 if y == 0 else float("inf"))
        gated = not metric.startswith("hotShare.")
        bad = gated and y > x * (1 + tolerance_of(metric)) + (0 if x else 0) and y > x
        lines.append("%s  %s  A %s  B %s  ratio %s%s" % (
            group, metric, fmt(metric, x), fmt(metric, y), "%.3f" % ratio if ratio != float("inf") else "inf",
            "  REGRESSION" if bad else ""))
        if bad:
            regressions.append(key)
    return lines, regressions


def load_average():
    try:
        return os.getloadavg()[0]
    except OSError:
        return None


# --------------------------------------------------------------------------------------------
# Key turns in a page text control (pages with `keys`; issue 1518)
# --------------------------------------------------------------------------------------------

KEY_METRICS = ("keyWholeStyles", "keyLayoutsMax", "keyCommandsGrowth")


def key_session(replay, lib, page):
    """A script session on the page of a `keys` page, its text control focused, as the phone
    hosts do it (`frame_loop.rs`): the Settings page that the view host asks the engine for
    (`desktopSettingsPage` with the page's `settings` fields), a session start in a viewport
    tall enough for the control, a touch tap on the control (WebDriver pointer actions, element
    reference `path:`), then a presentation turn at the viewport that the soft keyboard leaves
    (`keys.surface`, `keys.zoomUnit`). Returns (call, script session id, surface)."""
    keys = page["keys"]
    session = lib.web_session_new()
    zoom = keys.get("zoomUnit", 191)
    surface = tuple(keys.get("surface", [720, 905]))
    tall = (surface[0], keys.get("startHeight", 6000))

    def call(html, request, size=surface):
        answer, _ = replay.query(lib, session, html, request, *size)
        if answer is None:
            raise RuntimeError("no answer to %s %s" % (request.get("op"), request.get("action", "")))
        return answer

    html = call(b"", dict({"op": "desktopSettingsPage"}, **keys["settings"]), (1, 1))["source"]
    spec = importlib.util.spec_from_file_location("page_text_input", REPO / "tools/ios/test_page_text_input.py")
    texts = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(texts)
    layout = keys.get("layout", {})
    script = call(html.encode(), {"op": "scriptSession", "action": "start", "engine": "bubblepop",
                                  "url": keys.get("url", "foafnaut://settings"), "width": tall[0],
                                  "height": tall[1], "zoomUnit": zoom, "instructionsPerMs": 7000,
                                  "layout": layout}, tall)["session"]
    call(b"", {"op": "scriptSession", "action": "presentation", "session": script, "ms": 0, "full": True,
               "zoomUnit": zoom, "compositor": True}, tall)
    ref = texts.element_ref(html, keys["field"])
    tapped = call(b"", {"op": "scriptSession", "action": "actions", "session": script, "zoomUnit": zoom,
                        "actions": [{"type": "pointer", "id": "touch1", "parameters": {"pointerType": "touch"},
                                     "actions": [{"type": "pointerMove", "x": 0, "y": 0,
                                                  "origin": {"element-6066-11e4-a52e-4f735466cecf": ref}},
                                                 {"type": "pointerDown", "button": 0},
                                                 {"type": "pointerUp", "button": 0}]}]}, tall)
    if not tapped.get("textEntry"):
        raise RuntimeError("the tap on #%s gave no text entry" % keys["field"])
    call(b"", {"op": "scriptSession", "action": "presentation", "session": script, "ms": 16, "full": False,
               "zoomUnit": zoom})
    return call, script, surface


def key_metrics(lib, page):
    """The counts and times of the key turns of a `keys` page: one `key` request for each code
    point of `keys.text`, as UIKit's insertText and Android's commitText give it. Returns
    (metrics, reported, notRun). Gated counts: `keyWholeStyles` (key turns that styled the whole
    document; each one is a cascade of every element) and `keyLayoutsMax` (the most layouts of one
    key turn). Times are reported only."""
    replay = replay_module()
    call, script, _ = key_session(replay, lib, page)
    whole, layouts, times, last, counts = 0, [], [], {}, []
    for ch in page["keys"]["text"]:
        t = time.perf_counter()
        last = call(b"", {"op": "scriptSession", "action": "key", "session": script, "text": ch})
        times.append((time.perf_counter() - t) * 1e3)
        whole += int(last.get("wholeStyles", 0) or 0)
        layouts.append(int(last.get("layouts", 0) or 0))
        counts.append(int(last.get("commandCount", 0) or 0))
    values = [c.get("value") for c in last.get("commands") or [] if c.get("op") == "setValue"]
    if page["keys"]["text"] not in values:
        reason = "the typed text did not reach the control's value"
        return {}, {}, {m: reason for m in KEY_METRICS}
    # the commands that a frame replays after the last key, less those after key 3: a list that
    # grows with each typed key makes each frame's replay cost grow with the text (issue 1518)
    third = counts[2] if len(counts) >= 3 else counts[0]
    metrics = {"keyWholeStyles": whole, "keyLayoutsMax": max(layouts), "keyCommandsGrowth": counts[-1] - third}
    reported = {"keyMsMedian": round(statistics.median(times), 2), "keyMsMax": round(max(times), 2),
                "keys": len(times), "keyWholeWhy": last.get("wholeWhy", ""),
                "keyCommandsAtKey3": third, "keyCommandsAtLastKey": counts[-1]}
    return metrics, reported, {}


def key_instruction_metrics(lib_path, page, workdir):
    """`instructionsPerKeyTurn`: callgrind over the key turns of a `keys` page after 3 warm-up
    keys (driver tools/frame-budget/callgrind-keys.py). Returns (metrics, notRun)."""
    if shutil.which("valgrind") is None or shutil.which("callgrind_annotate") is None:
        return {}, {"instructionsPerKeyTurn": "valgrind (callgrind) is not installed"}
    workdir = Path(workdir)
    workdir.mkdir(parents=True, exist_ok=True)
    page_path = workdir / "page.json"
    page_path.write_text(json.dumps(page))
    driver = HERE / "frame-budget" / "callgrind-keys.py"
    dump = run_callgrind([sys.executable, str(driver), str(Path(lib_path).resolve()), str(page_path)],
                         workdir / "keys")
    total, _ = annotate(dump)
    return {"instructionsPerKeyTurn": total // len(page["keys"]["text"])}, {}


def replay_metrics(lib_path, page, root=REPO):
    """A page with `replay` (a list of arguments of tools/ios/replay-frame-loop.py): the run of that
    tool with `--composite`, as a phone host sends its frames (layers on), and the metrics of its
    composite summary. Issue https://github.com/danbri/factoidal-core/issues/1495: on the moto g06 a
    scroll frame waited for a scroll tile's sections (285 to 572 ms), because the frame that drew
    the tile took them with `Task.get` or made them in the frame.
      scrollTileWaitFrames  frames after the first that made or waited for a drawn tile (budget 0)
      scrollFallbackFrames  frames that fell back to the plain path (budget 0)
    The render times are reported, not gated (they follow the load of the machine)."""
    pw, ph = (int(x) for x in page["points"].split("x"))
    with tempfile.TemporaryDirectory(prefix="frame-budget-replay-") as work:
        out = Path(work) / "summary.json"
        command = [sys.executable, str(Path(root) / "tools/ios/replay-frame-loop.py"), "--lib", str(lib_path),
                   "--html", str(Path(root) / page["html"]), "--points", "%dx%d" % (pw, ph),
                   "--scale", str(page["scale"]), "--frames", str(page["frames"]),
                   "--composite", "--composite-summary", str(out)] + [str(a) for a in page["replay"]]
        run = subprocess.run(command, capture_output=True, text=True, timeout=1800)
        if run.returncode != 0 or not out.exists():
            raise RuntimeError("replay of page %s failed (exit %d): %s"
                               % (page["name"], run.returncode, run.stderr[-2000:]))
        summary = json.loads(out.read_text())
    metrics = {"scrollTileWaitFrames": summary.get("tileWaitFrames", 0),
               "scrollFallbackFrames": summary.get("fallbackFrames", 0)}
    reported = {"renderMsCompositeMedian": summary.get("renderMsCompositeMedian"),
                "renderMsCompositeMax": summary.get("renderMsCompositeMax"),
                "tileDeferredFrames": summary.get("tileDeferredFrames"),
                "fallbackReasons": summary.get("fallbackReasons")}
    return metrics, reported, {}

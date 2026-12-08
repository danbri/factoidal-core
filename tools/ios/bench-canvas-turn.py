#!/usr/bin/env python3
"""Time the script turns of the offline page (Particle Rex, `foafnaut://offline`) through the engine
requests of the iOS view host, and hash the rendered frames, so that a change to the Canvas 2D raster
can be measured and checked for the same pixels (issue
https://github.com/danbri/factoidal-core/issues/1502).

    python3 tools/ios/bench-canvas-turn.py --lib LIB [--turns 120] [--scale 3] [--frames 1000,2000]

Prints one JSON line: the turn times in ms (median, p95, max; wall clock, and CPU time of the calling
thread, which the load of other processes changes less), the number of turns, and the SHA-256 of
the CPU frame pixels at each `--frames` time. The page time steps by 16 ms; a turn runs at the page's
`nextWake`, as in `test_offline_page_draws.py`. A time is measured with `uptime` load in the record.
"""
import argparse
import hashlib
import json
import statistics
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from test_offline_page_draws import Engine, OFFLINE  # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lib", required=True)
    ap.add_argument("--turns", type=int, default=120)
    ap.add_argument("--scale", type=int, default=3)
    ap.add_argument("--frames", default="1000,3000")
    ap.add_argument("--page", help="another copy of the page's index.html (for a run with a part of the game cut out)")
    ap.add_argument("--skip", type=int, default=10, help="turns left out of the times (start)")
    ap.add_argument("--gpu-canvas", action="store_true",
                    help="first a render request of a host that draws canvases on its GPU (gpuCanvas, contract 9.12): "
                         "the turns keep the canvas draws and do not raster them; the frame hashes are of the CPU "
                         "raster of the kept draws (Canvas.realize). The game uses Math.random, so two runs give "
                         "different hashes; the byte check of the kept draws is in PageCanvas/Tests.lean")
    args = ap.parse_args()
    frames = sorted(int(x) for x in args.frames.split(",") if x)
    width, height = 402 * args.scale, 874 * args.scale
    zoom = args.scale * 100
    source = Path(args.page).read_bytes() if args.page else (OFFLINE / "index.html").read_bytes()
    url = "foafnaut://offline"
    engine = Engine(args.lib, width, height)
    layout = {"url": url, "liberal": True, "zoomUnit": zoom, "resources": []}
    engine.bundled_fonts(source, layout)
    start = engine.call(source, {"op": "scriptSession", "action": "start", "url": url,
                                 "engine": "bubblepop", "width": width, "height": height,
                                 "zoomUnit": zoom, "layout": layout, "instructionsPerMs": 1e12})
    session = start.get("session")
    commands, animated = start.get("commands"), start.get("animated")
    clock = start.get("clock", 0) or 0
    initial, wake, full_sent = clock, start.get("nextWake"), False
    if args.gpu_canvas:
        engine.render(source, dict(layout, op="render", compositeLayers=1, compositeCanvas=True, gpuCanvas=True,
                                   compositeHave=[], compositeShaders=0, zoomUnit=zoom, timelineMs=initial,
                                   animationTime=0, checks=False))
    times, cpu, hashes, errors = [], [], {}, list(start.get("errors") or [])
    t = 0
    while len(times) < args.turns + args.skip or (frames and t <= frames[-1]):
        elapsed = t + initial
        if t == 0 or (wake is not None and elapsed >= wake):
            a, ca = time.perf_counter(), time.thread_time()
            turn = engine.call(b"", {"op": "scriptSession", "action": "presentation", "session": session,
                                     "ms": max(0, elapsed - clock), "zoomUnit": zoom,
                                     "full": not full_sent, "compositor": True})
            times.append((time.perf_counter() - a) * 1000)
            cpu.append((time.thread_time() - ca) * 1000)
            errors += turn.get("errors") or []
            if isinstance(turn.get("commands"), list) and (turn.get("changed") is True or not full_sent):
                commands = turn["commands"]
            full_sent = True
            wake, clock = turn.get("nextWake"), turn.get("clock", clock)
            if isinstance(turn.get("animated"), list):
                animated = turn["animated"]
        due = [f for f in frames if f <= t and f not in hashes]
        if due:
            req = dict(layout, op="render", cpu=True, nativeAnimation=True, layoutSections=True,
                       animationTime=t, checks=False, zoomUnit=zoom, timelineMs=t + initial)
            if commands is not None:
                req["commands"] = commands
            if animated is not None:
                req["animated"] = animated
            head, sections = engine.render(source, req)
            px = sections[head["pixelsSection"]] if "pixelsSection" in head else b""
            hashes[due[0]] = hashlib.sha256(px).hexdigest()[:16]
        t += 16
    engine.close()
    timed = sorted(times[args.skip:args.skip + args.turns])
    cpud = sorted(cpu[args.skip:args.skip + args.turns])
    p95 = timed[min(len(timed) - 1, int(0.95 * len(timed)))]
    print(json.dumps({"turns": len(timed), "medianMs": round(statistics.median(timed), 2),
                      "p95Ms": round(p95, 2), "maxMs": round(timed[-1], 2),
                      "cpuMedianMs": round(statistics.median(cpud), 2),
                      "cpuP95Ms": round(cpud[min(len(cpud) - 1, int(0.95 * len(cpud)))], 2), "frames": hashes,
                      "errors": errors[:3], "load": open("/proc/loadavg").read().split()[0]}))


if __name__ == "__main__":
    main()

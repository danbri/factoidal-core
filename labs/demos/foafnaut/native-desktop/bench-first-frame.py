#!/usr/bin/env python3
"""Measure interleaved desktop startup and optional desktop input during rendering."""

import argparse
from collections import deque
import fcntl
import hashlib
import json
import math
import os
from pathlib import Path
import selectors
import signal
import statistics
import subprocess
import sys
import time


def stop_and_reap(process):
    # Each child has its own process group. It may still have a live window.
    for sig in (signal.SIGTERM, signal.SIGKILL):
        try:
            os.killpg(process.pid, sig)
        except ProcessLookupError:
            pass
        deadline = time.monotonic() + 1
        while time.monotonic() < deadline:
            pid, status, usage = os.wait4(process.pid, os.WNOHANG)
            if pid:
                process.returncode = os.waitstatus_to_exitcode(status)
                return usage.ru_maxrss
            time.sleep(0.01)
    raise RuntimeError(f"child {process.pid} did not stop")


SWATCH_COLOURS = ((176, 48, 48), (32, 80, 160))
PIXEL_POLL_SECONDS = 0.01


def x11_window(pid):
    windows = subprocess.check_output(
        ["xdotool", "search", "--onlyvisible", "--pid", str(pid)], text=True, timeout=3
    ).splitlines()
    if len(windows) != 1:
        raise RuntimeError(f"expected one visible window from {pid}, got {windows}")
    return windows[0]


def x11_swatch(window):
    # The fixture's swatch covers this point with or without browser chrome.
    return subprocess.check_output(
        ["import", "-window", window, "-crop", "1x1+30+140", "-depth", "8", "rgb:-"],
        timeout=3,
    )


def x11_click(window):
    started = time.perf_counter()
    subprocess.run(
        ["xdotool", "mousemove", "--window", window, "30", "60", "click", "1"],
        check=True, timeout=3,
    )
    return started


def mac_input_probe(path, host):
    from ctypes import CDLL, POINTER, c_double, c_int, c_ubyte

    library = CDLL(str(path))
    library.probe_click.argtypes = c_int, c_double
    library.probe_swatch.argtypes = c_int, c_double, POINTER(c_ubyte)
    # These AppKit window points include the title bar and the Deno browser chrome.
    button_y, swatch_y = (95, 175) if host == "deno" else (58, 98)

    def swatch(pid):
        pixel = (c_ubyte * 3)()
        return bytes(pixel) if library.probe_swatch(pid, swatch_y, pixel) else b""

    def click(pid):
        started = time.perf_counter()
        if not library.probe_click(pid, button_y):
            raise RuntimeError("the Foafnaut benchmark window must stay in front")
        return started

    def window_pid(pid):
        return pid

    return window_pid, swatch, click


def measure_window(command, environment, frame_type, timeout, expected_engine=None,
                   clicks=0, frames=0, mac_probe=None):
    find_window, read_swatch, send_click = mac_probe or (x11_window, x11_swatch, x11_click)
    tail = deque(maxlen=24)
    started = time.perf_counter()
    process = subprocess.Popen(
        command, env=environment, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT, start_new_session=True,
    )
    pending = b""
    result = None
    engine_witness = None
    window = None
    frame_times = []
    pointer_latencies = []
    click_started = None
    next_poll = math.inf
    last_pixel = None
    deadline = started + timeout
    try:
        with selectors.DefaultSelector() as selector:
            selector.register(process.stdout, selectors.EVENT_READ)
            while result is None or len(pointer_latencies) < clicks or len(frame_times) < frames:
                remaining = deadline - time.perf_counter()
                if remaining <= 0:
                    break
                now = time.perf_counter()
                if now >= next_poll:
                    last_pixel = read_swatch(window)
                    sampled = time.perf_counter()
                    colour_index = (len(pointer_latencies) + int(click_started is not None)) % 2
                    colour = SWATCH_COLOURS[colour_index]
                    if len(last_pixel) == 3 and sum((a - b) ** 2 for a, b in zip(last_pixel, colour)) <= 12:
                        if click_started is not None:
                            pointer_latencies.append((sampled - click_started) * 1000)
                            if len(pointer_latencies) == clicks:
                                next_poll = math.inf
                                continue
                        click_started = send_click(window)
                    next_poll = time.perf_counter() + PIXEL_POLL_SECONDS
                if not selector.select(min(remaining, next_poll - now)):
                    continue
                chunk = os.read(process.stdout.fileno(), 65536)
                received = time.perf_counter()
                if not chunk:
                    break
                *lines, pending = (pending + chunk).split(b"\n")
                for line in lines:
                    tail.append(line.decode(errors="replace"))
                    if not line.startswith(b"{"):
                        continue
                    try:
                        record = json.loads(line)
                    except ValueError:
                        continue
                    if record.get("type") == frame_type:
                        if isinstance(record.get("engine"), dict):
                            engine_witness = record["engine"]
                        if record.get("presented") is not True:
                            continue
                        if result is None:
                            if mac_probe and (record["width"], record["height"]) != (960, 480):
                                raise RuntimeError("the Mac input fixture needs a 2× Retina window")
                            result = {
                                "spawnToPresentReportMs": (received - started) * 1000,
                                "firstFrameMs": record["totalMs"],
                                "width": record["width"],
                                "height": record["height"],
                            }
                            if not clicks and not frames:
                                break
                        else:
                            frame_times.append(record["totalMs"])
                            if len(frame_times) == frames and len(pointer_latencies) == clicks:
                                break
                            # Start only after the animated fixture has presented extra frames.
                            if clicks and window is None and len(frame_times) >= 3:
                                window = find_window(process.pid)
                                next_poll = time.perf_counter()
    finally:
        peak_rss = stop_and_reap(process)
        process.stdout.close()
    if result is None:
        raise RuntimeError(f"no successful {frame_type} report from {command[0]}:\n" + "\n".join(tail))
    if len(pointer_latencies) != clicks:
        raise RuntimeError(
            f"got {len(pointer_latencies)} of {clicks} visible swatch changes from {command[0]}, last pixel {list(last_pixel or b'')}:\n"
            + "\n".join(tail)
        )
    if len(frame_times) < frames:
        raise RuntimeError(f"got {len(frame_times)} of {frames} requested frames from {command[0]}")
    if expected_engine is not None and (
        not engine_witness or engine_witness.get("backend") != "native"
        or engine_witness.get("sha256") != expected_engine
    ):
        raise RuntimeError(f"Deno did not attest the matching native engine: {engine_witness}")
    result["peakRssMiB"] = peak_rss / (1048576 if sys.platform == "darwin" else 1024)
    if clicks or frames:
        result["frameTimesMs"] = frame_times
    if clicks:
        result["clickCommandToObservedPixelMs"] = pointer_latencies
    return result


def summary(samples):
    ordered = sorted(samples)
    count = len(ordered)

    def percentile(q):
        return ordered[math.ceil(q * count) - 1]

    mean = statistics.mean(ordered)
    return {
        "n": count,
        "p50": percentile(0.50),
        "p95": percentile(0.95),
        "p99": percentile(0.99) if count >= 100 else None,
        "max": ordered[-1],
        "cv": statistics.pstdev(ordered) / mean if mean else None,
    }


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for label in ("rust", "deno", "engine", "window-library", "fixture"):
        parser.add_argument(f"--{label}", type=Path, required=True)
    parser.add_argument("--runs", type=int, default=5)
    parser.add_argument("--timeout", type=float, default=30)
    parser.add_argument("--frames", type=int, default=0,
                        help="collect at least this many frames after the first present")
    parser.add_argument("--clicks", "--x11-clicks", type=int, default=0,
                        help="click the active input-latency fixture this many times per launch")
    parser.add_argument("--mac-probe", type=Path,
                        help="use the compiled Mac input probe in place of X11")
    args = parser.parse_args()
    if args.runs < 1 or args.timeout <= 0 or min(args.clicks, args.frames) < 0:
        parser.error("runs and timeout must be positive, clicks and frames cannot be negative")
    if args.mac_probe and (sys.platform != "darwin" or not args.clicks):
        parser.error("--mac-probe requires macOS and --clicks")
    if args.clicks and not args.mac_probe and not os.environ.get("DISPLAY"):
        parser.error("--clicks needs an X11 display or --mac-probe")
    rust, deno, engine, window, fixture = (
        str(path.resolve(strict=True)) for path in
        (args.rust, args.deno, args.engine, args.window_library, args.fixture)
    )
    commands = {
        "deno": [
            deno, "--native-engine", engine, "--html", fixture,
            "--window-size", "480x240", "--no-splash", "--no-state",
            "--no-spare-engine-worker", "--log-all",
        ],
        "rust": [rust, engine, "--window", window, "--file", fixture],
    }
    engine_sha = digest(Path(engine))
    kinds = {"deno": "native-html-frame", "rust": "foafnaut-native-frame"}
    environment = {**os.environ, "FOAFNAUT_NATIVE_PERF": "1", "FOAFNAUT_AUDIO_SINK": "null"}
    observations = {name: [] for name in commands}
    dimensions = set()
    mac_probes = {
        host: mac_input_probe(args.mac_probe.resolve(strict=True), host)
        for host in commands
    } if args.mac_probe else {}
    with open("/tmp/foafnaut-timing.lock", "a+b") as lock:
        fcntl.flock(lock.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        before = os.getloadavg()
        for index in range(args.runs + 1):
            for name in commands:
                result = measure_window(
                    commands[name], environment, kinds[name], args.timeout,
                    expected_engine=engine_sha if name == "deno" else None,
                    clicks=args.clicks, frames=args.frames, mac_probe=mac_probes.get(name),
                )
                if index:
                    observations[name].append(result)
                    dimensions.add((result["width"], result["height"]))
        after = os.getloadavg()
    if len(dimensions) != 1:
        raise RuntimeError(f"frame dimensions differ: {sorted(dimensions)}")
    result_summaries = {}
    for name, rows in observations.items():
        metrics = {
            metric: summary([row[metric] for row in rows])
            for metric in ("spawnToPresentReportMs", "firstFrameMs", "peakRssMiB")
        }
        for metric in ("frameTimesMs", "clickCommandToObservedPixelMs"):
            if metric in rows[0]:
                metrics[metric] = {
                    "pooled": summary([sample for row in rows for sample in row[metric]]),
                    "perRunP95": summary([summary(row[metric])["p95"] for row in rows]),
                }
        result_summaries[name] = metrics
    print(json.dumps({
        "engineSha256": engine_sha,
        "fixtureSha256": digest(Path(fixture)),
        "windowBackingPixels": next(iter(dimensions)),
        "loadBefore": before,
        "loadAfter": after,
        "commands": commands,
        "runs": observations,
        "summary": result_summaries,
    }, indent=2))


if __name__ == "__main__":
    main()

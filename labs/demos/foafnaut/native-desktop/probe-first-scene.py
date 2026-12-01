#!/usr/bin/env python3
"""Measure a cold native scene while a controlled response is held on loopback."""

import argparse
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import os
from pathlib import Path
import struct
import subprocess
import threading
import time
import zlib


# The sealed fixture's public-looking address is assigned only to its loopback.
ADDRESS = "93.184.216.34"
CASES = {"baseline": None, "image": "/swatch.png", "css": "/style.css", "import": "/extra.css"}
FRAME_PLAN = "native GPU: requesting frame plan"


def swatch():
    def chunk(name, data):
        return struct.pack("!I", len(data)) + name + data + struct.pack("!I", zlib.crc32(name + data))

    return b"\x89PNG\r\n\x1a\n" + b"".join((
        chunk(b"IHDR", struct.pack("!2I5B", 1, 1, 8, 2, 0, 0, 0)),
        chunk(b"IDAT", zlib.compress(b"\x00\x20\x50\xa0")),
        chunk(b"IEND", b""),
    ))


def resources():
    return {
        "/index.html": ("text/html; charset=utf-8", b"""
<!doctype html><title>Delayed resource probe</title>
<link rel="stylesheet" href="/style.css">
<p>First scene, before image bytes</p>
<img src="/swatch.png" width="32" height="32" alt="Delayed blue swatch">
"""),
        "/style.css": ("text/css; charset=utf-8", b'@import "/extra.css"; p { color: #203040; }'),
        "/extra.css": ("text/css; charset=utf-8", b'p { background-color: #c0d0e0; }'),
        "/swatch.png": ("image/png", swatch()),
    }


def probe(bundle, case, hold_seconds, headless, expect_progressive=False):
    documents = resources()
    request_seen = threading.Event()
    release = threading.Event()
    scene_seen = threading.Event()
    image_presented = threading.Event()
    requested = []
    trace = []
    marks = {}
    delayed = CASES[case]

    class Handler(BaseHTTPRequestHandler):
        def log_message(self, *_):
            pass

        def do_GET(self):
            reply = documents.get(self.path)
            if reply is None:
                self.send_error(404)
                return
            mime, body = reply
            requested.append(self.path)
            if self.path == delayed:
                marks["request"] = time.monotonic()
                request_seen.set()
                if not release.wait(20):
                    self.send_error(504)
                    return
            self.send_response(200)
            self.send_header("Content-Type", mime)
            self.send_header("Content-Length", len(body))
            self.end_headers()
            self.wfile.write(body)

    with ThreadingHTTPServer((ADDRESS, 0), Handler) as server:
        threading.Thread(target=server.serve_forever, daemon=True).start()
        url = f"http://{ADDRESS}:{server.server_port}/index.html"
        args = [bundle / "foafnaut-native-desktop", bundle / "libweb-render.so"]
        if headless:
            args.extend(["--check-url", url])
        else:
            args.extend(["--window", bundle / "libnative-window.so", "--browser", url])
        env = {**os.environ, "FOAFNAUT_NATIVE_GPU_TRACE": "1", "FOAFNAUT_NO_STATE": "1"}
        env.pop("FOAFNAUT_NATIVE_BOOTSTRAP_URL", None)
        if expect_progressive:
            env["FOAFNAUT_NATIVE_PERF"] = "1"
        started = time.monotonic()
        try:
            with subprocess.Popen(args, env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, text=True) as host:
                def read_trace():
                    for line in host.stdout:
                        trace.append(line)
                        evidence = not (headless or expect_progressive) and line.rstrip() == FRAME_PLAN
                        if (headless or expect_progressive) and line.startswith("{"):
                            try:
                                report = json.loads(line)
                            except json.JSONDecodeError:
                                continue
                            if report.get("url") != url:
                                continue
                            if headless:
                                evidence = report.get("sceneFloats", 0) > 0
                                if evidence:
                                    marks["payload"] = report
                            elif report.get("type") == "foafnaut-native-frame" and report.get("presented") is True:
                                evidence = True
                                if not scene_seen.is_set():
                                    marks["firstFrame"] = report
                                if report.get("images", 0) > 0 and not image_presented.is_set():
                                    marks["imageFrame"] = report
                                    marks["imageScene"] = time.monotonic()
                                    image_presented.set()
                        if evidence and not scene_seen.is_set():
                            marks["scene"] = time.monotonic()
                            scene_seen.set()

                reader = threading.Thread(target=read_trace, daemon=True)
                reader.start()
                try:
                    if delayed is not None:
                        if not request_seen.wait(12):
                            raise RuntimeError(f"{case} did not request {delayed}")
                        # The server cannot write response headers or body before this gate.
                        scene_seen.wait(hold_seconds)
                        marks["release"] = time.monotonic()
                        release.set()
                    if not scene_seen.wait(12):
                        raise RuntimeError(f"{case} did not produce its first scene evidence")
                    if headless and host.wait(timeout=5) != 0:
                        raise RuntimeError(f"{case} headless check returned a failure")
                    if expect_progressive:
                        if marks["firstFrame"].get("images") != 0:
                            raise RuntimeError(f"{case} presented its first scene with images already held")
                        if delayed is not None and (marks["scene"] < marks["release"]) != (case == "image"):
                            raise RuntimeError(f"{case} first presentation was on the wrong side of release")
                        if not image_presented.wait(12):
                            raise RuntimeError(f"{case} never presented a frame with the held image")
                        if marks["imageFrame"]["frame"] <= marks["firstFrame"]["frame"]:
                            raise RuntimeError(f"{case} did not present a separate image frame")
                        if case == "image" and marks["imageScene"] <= marks["release"]:
                            raise RuntimeError("the image frame preceded the response release")
                finally:
                    release.set()
                    if host.poll() is None:
                        host.terminate()
                        try:
                            host.wait(timeout=3)
                        except subprocess.TimeoutExpired:
                            host.kill()
                    reader.join(timeout=3)
        except (RuntimeError, subprocess.SubprocessError) as error:
            raise RuntimeError(f"{error}\n{''.join(trace)}") from error
        finally:
            server.shutdown()

    receipt = {
        "case": case, "requests": requested,
        "evidence": ("headless-scene" if headless else
                     "presented-target-window-frames" if expect_progressive else "first-gpu-frame-plan-call"),
        "sceneMs": round((marks["scene"] - started) * 1000, 1),
    }
    if delayed is not None:
        receipt.update(
            heldRequest=delayed,
            requestMs=round((marks["request"] - started) * 1000, 1),
            releaseMs=round((marks["release"] - started) * 1000, 1),
            sceneBeforeRelease=marks["scene"] < marks["release"],
        )
    if headless:
        receipt.update({key: marks["payload"][key] for key in ("sceneFloats", "stylesheets", "images")})
    if expect_progressive:
        receipt.update(
            firstFrame=marks["firstFrame"]["frame"],
            firstFrameImages=marks["firstFrame"]["images"],
            imageFrame=marks["imageFrame"]["frame"],
            imageFrameImages=marks["imageFrame"]["images"],
            imageSceneMs=round((marks["imageScene"] - started) * 1000, 1),
        )
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path)
    parser.add_argument("--case", choices=CASES, action="append", help="default runs all cases")
    parser.add_argument("--headless", action="store_true", help="measure the single-shot scene instead of a window plan call")
    parser.add_argument("--expect-progressive", action="store_true",
                        help="require a presented fallback and a later presented image frame")
    parser.add_argument("--hold-seconds", type=float, default=1.2)
    args = parser.parse_args()
    if {device.name for device in Path("/sys/class/net").iterdir()} != {"lo"}:
        parser.error("use the sealed fixture network namespace with only loopback")
    if not 0 < args.hold_seconds <= 5:
        parser.error("--hold-seconds must be in (0, 5]")
    if args.headless and args.expect_progressive:
        parser.error("--expect-progressive requires an actual window")
    for case in args.case or CASES:
        receipt = probe(args.bundle.resolve(), case, args.hold_seconds, args.headless, args.expect_progressive)
        print(json.dumps(receipt), flush=True)


if __name__ == "__main__":
    main()

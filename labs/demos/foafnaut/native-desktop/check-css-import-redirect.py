#!/usr/bin/env python3
"""Check stylesheet redirect bases through native --check-url and a loopback HTTP peer."""

import argparse
from collections import Counter
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
from pathlib import Path
import struct
import subprocess
import threading
import zlib


PAGE = b"""<!doctype html><style>@import '/requested/a.css';</style><p>Redirect fixture</p>"""
PARENT = b"""@import 'nested/b.css'; p{background-image:url(parent.png)}"""
CHILD = b"""@import '/requested/a.css'; @import '/bundle/a.css';
@font-face{font-family:Fixture;src:url(face.woff2)}
p{font-family:Fixture;background-image:url(child.png)}"""


def png_chunk(kind, data):
    return struct.pack(">I", len(data)) + kind + data + struct.pack(">I", zlib.crc32(kind + data))


PNG = (b"\x89PNG\r\n\x1a\n" + png_chunk(b"IHDR", struct.pack(">IIBBBBB", 1, 1, 8, 2, 0, 0, 0))
       + png_chunk(b"IDAT", zlib.compress(b"\x00\x22\x66\xaa")) + png_chunk(b"IEND", b""))
REDIRECTS = {"/requested/a.css": "/bundle/a.css", "/bundle/nested/b.css": "/assets/b.css"}
ROUTES = {
    "/page": ("text/html", PAGE),
    "/bundle/a.css": ("text/css", PARENT),
    "/assets/b.css": ("text/css", CHILD),
    "/bundle/parent.png": ("image/png", PNG),
    "/assets/child.png": ("image/png", PNG),
    # The request establishes its base. Font decoding is covered by separate fixtures.
    "/assets/face.woff2": ("font/woff2", b""),
}


class Fixture(BaseHTTPRequestHandler):
    def log_message(self, *_):
        return

    def do_GET(self):
        self.server.calls.append(self.path)
        if self.path in REDIRECTS:
            self.send_response(302)
            self.send_header("Location", REDIRECTS[self.path])
            body = b""
        elif self.path in ROUTES:
            mime, body = ROUTES[self.path]
            self.send_response(200)
            self.send_header("Content-Type", mime)
        else:
            self.send_response(404)
            body = b""
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("host", type=Path)
    parser.add_argument("engine", type=Path)
    args = parser.parse_args()
    with ThreadingHTTPServer(("127.0.0.1", 0), Fixture) as server:
        server.calls = []
        thread = threading.Thread(target=server.serve_forever)
        thread.start()
        try:
            url = f"http://127.0.0.1:{server.server_port}/page"
            run = subprocess.run([args.host.resolve(), args.engine.resolve(), "--check-url", url],
                                 capture_output=True, check=True, text=True, timeout=20)
            result = json.loads(run.stdout)
        finally:
            server.shutdown()
            thread.join()
        actual = Counter(server.calls)
    expected = Counter([*ROUTES, *REDIRECTS])
    if actual != expected:
        raise RuntimeError(f"missing requests {expected - actual}; extra requests {actual - expected}")
    if result.get("images") != 2 or not result.get("sceneFloats"):
        raise RuntimeError(f"redirect fixture drew without both images: {result}")
    print(json.dumps({"requests": dict(actual), "images": result["images"],
                      "sceneFloats": result["sceneFloats"]}, sort_keys=True))


if __name__ == "__main__":
    main()

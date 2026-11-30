#!/usr/bin/env python3
"""Serve the controlled navigation fixture using the supplied TLS certificate."""

import argparse
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
import ssl
import time

from https_acceptance import CONTROL_ATTACHMENT, history_page, long_link_page


class FixtureHandler(SimpleHTTPRequestHandler):
    def __init__(self, *args, history_marker=None, **kwargs):
        self.history_marker = history_marker
        super().__init__(*args, **kwargs)

    def do_GET(self):
        if self.path == "/controls-download":
            self.send_response(200)
            self.send_header("Content-Type", "application/octet-stream")
            self.send_header("Content-Disposition", 'attachment; filename="controlled.bin"')
            self.send_header("Content-Length", str(len(CONTROL_ATTACHMENT)))
            self.end_headers()
            self.wfile.write(CONTROL_ATTACHMENT)
        elif self.path == "/long-links.html":
            page = long_link_page((Path(self.directory) / "long-links.html").read_text(encoding="utf-8"))
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(page)))
            self.end_headers()
            self.wfile.write(page)
        elif self.path in ("/history-second.html", "/history-second.html?hold") and self.history_marker is not None:
            if self.path.endswith("?hold"):
                release = self.history_marker.with_name("history-response-release")
                deadline = time.monotonic() + 10
                while not release.exists() and time.monotonic() < deadline:
                    time.sleep(0.05)
            refreshed = self.history_marker.is_file()
            page = history_page(refreshed)
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Cache-Control", "no-store")
            self.send_header("Content-Length", str(len(page)))
            self.end_headers()
            self.wfile.write(page)
        else:
            super().do_GET()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("address")
    parser.add_argument("certificate")
    parser.add_argument("key")
    parser.add_argument("--history-marker", type=Path)
    args = parser.parse_args()
    directory = Path(__file__).resolve().parent / "fixtures" / "https-acceptance"
    handler = partial(FixtureHandler, directory=directory, history_marker=args.history_marker)
    context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
    context.load_cert_chain(args.certificate, args.key)
    with ThreadingHTTPServer((args.address, 8443), handler) as server:
        server.socket = context.wrap_socket(server.socket, server_side=True)
        print("Ready", flush=True)
        server.serve_forever()


if __name__ == "__main__":
    main()

"""Loopback transport for the offline Foafnaut demo. No external RPC or keys."""
import os
import secrets
import select
import sys
import subprocess
from http.server import BaseHTTPRequestHandler, HTTPServer
from pathlib import Path

BINARY = Path(__file__).resolve().parents[1] / ".lake/build/bin/sepolia-screen"


class Transport(BaseHTTPRequestHandler):
    timeout = 5

    def log_message(self, *args):
        pass  # No request or form logs.

    def handle_form(self):
        origin = self.server.origin
        if (self.headers.get_all("Host") != [origin.removeprefix("http://")]
                or self.headers.get_all("Origin", [origin]) != [origin]
                or "Transfer-Encoding" in self.headers):
            return self.send_error(403)
        line = self.command + " " + self.path
        if self.command == "POST":
            lengths = self.headers.get_all("Content-Length", [])
            if (len(lengths) != 1 or not lengths[0].isascii() or not lengths[0].isdigit()
                    or len(lengths[0]) > 3 or int(lengths[0]) > 256
                    or self.headers.get_content_type() != "application/x-www-form-urlencoded"):
                return self.send_error(400)
            body = self.rfile.read(int(lengths[0]))
            if len(body) != int(lengths[0]) or not body.isascii():
                return self.send_error(400)
            line += " " + body.decode("ascii")
        elif self.path not in ("/", "/evidence"):
            return self.send_error(404)
        if len(line) > 256 or not line.isascii() or not line.isprintable():
            return self.send_error(400)
        worker = self.server.worker
        worker.stdin.write((secrets.token_hex(16) + " " + line + "\n").encode("ascii"))
        worker.stdin.flush()
        if not select.select([worker.stdout], [], [], 120)[0]:
            worker.kill()
            worker.wait()
            return self.send_error(504)
        page = worker.stdout.readline(16384)
        if not page.endswith(b"\n"):
            return self.send_error(503)
        self.send_response(200)
        self.send_header("Content-Type", "text/html; charset=utf-8")
        self.send_header("Content-Length", str(len(page)))
        self.send_header("Cache-Control", "no-store")
        self.send_header("Referrer-Policy", "no-referrer")
        self.send_header("X-Frame-Options", "DENY")
        self.send_header("Content-Security-Policy",
                         "default-src 'none'; style-src 'unsafe-inline'; form-action 'self'; "
                         "frame-ancestors 'none'; base-uri 'none'")
        self.end_headers()
        self.wfile.write(page)

    do_GET = do_POST = handle_form


if __name__ == "__main__":
    options = sys.argv[1:]
    if options:
        if options != ["--terminal-fixture"]:
            sys.exit("expected no arguments or --terminal-fixture")
        if not (sys.platform.startswith("linux") and sys.stdin.isatty() and sys.stderr.isatty()):
            sys.exit("Offline rehearsal requires a Linux terminal")
        try:
            os.close(os.open("/dev/tty", os.O_RDONLY))
        except OSError:
            sys.exit("No controlling terminal")
        print("OFFLINE REHEARSAL · Published fixtures only. No network wallet.", file=sys.stderr)
    with HTTPServer(("127.0.0.1", 0), Transport) as httpd, subprocess.Popen(
        [str(BINARY), *options], stdin=subprocess.PIPE, stdout=subprocess.PIPE
    ) as worker:
        httpd.worker = worker
        httpd.origin = f"http://127.0.0.1:{httpd.server_port}"
        print(httpd.origin + "/", flush=True)
        try:
            while worker.poll() is None:
                httpd.timeout = 1
                httpd.handle_request()
        except KeyboardInterrupt:
            pass
        finally:
            if worker.poll() is None:
                worker.terminate()

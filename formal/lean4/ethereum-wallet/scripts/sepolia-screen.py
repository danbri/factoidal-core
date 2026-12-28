"""Loopback transport for the offline Foafnaut demo. No external RPC or keys."""
import os
import secrets
import select
import signal
import sys
import subprocess
from http.server import BaseHTTPRequestHandler, HTTPServer
from pathlib import Path

BINARY = Path(__file__).resolve().parents[1] / ".lake/build/bin/sepolia-screen"
IDLE_SECONDS = 300
REPLY_SECONDS = 120


def stop_session(signum, _frame):
    # BaseException unwinds HTTPServer even during a slow socket or pipe read.
    if signum == signal.SIGALRM:
        raise SystemExit("Offline rehearsal expired. Restart to try again.")
    raise SystemExit(128 + signum)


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
        if self.server.terminal:
            signal.alarm(REPLY_SECONDS)
        worker.stdin.write((secrets.token_hex(16) + " " + line + "\n").encode("ascii"))
        worker.stdin.flush()
        if not select.select([worker.stdout], [], [], REPLY_SECONDS)[0]:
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
        if self.server.terminal:
            signal.alarm(IDLE_SECONDS)

    do_GET = do_POST = handle_form


def main(options):
    if options:
        if options != ["--terminal-fixture"]:
            sys.exit("expected no arguments or --terminal-fixture")
        if not (sys.platform.startswith("linux") and sys.stdin.isatty() and sys.stderr.isatty()):
            sys.exit("Offline rehearsal requires a Linux terminal")
        try:
            os.close(os.open("/dev/tty", os.O_RDONLY))
        except OSError:
            sys.exit("No controlling terminal")
        import resource
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        print("OFFLINE REHEARSAL · Published fixtures only. No network wallet.", file=sys.stderr)
        print(f"Session closes after {IDLE_SECONDS}s idle or {REPLY_SECONDS}s awaiting a reply.",
              file=sys.stderr)
    with HTTPServer(("127.0.0.1", 0), Transport) as httpd, subprocess.Popen(
        [str(BINARY), *options], stdin=subprocess.PIPE, stdout=subprocess.PIPE
    ) as worker:
        try:
            httpd.worker = worker
            httpd.terminal = bool(options)
            if options:
                for sig in (signal.SIGTERM, signal.SIGHUP, signal.SIGALRM):
                    signal.signal(sig, stop_session)
                signal.alarm(IDLE_SECONDS)
            httpd.origin = f"http://127.0.0.1:{httpd.server_port}"
            print(httpd.origin + "/", flush=True)
            while worker.poll() is None:
                httpd.timeout = 1
                httpd.handle_request()
        except KeyboardInterrupt:
            pass
        finally:
            if options:
                signal.alarm(0)
                for sig in (signal.SIGTERM, signal.SIGHUP, signal.SIGINT):
                    signal.signal(sig, signal.SIG_IGN)
            if worker.poll() is None:
                worker.terminate()
                try:
                    worker.wait(timeout=2)
                except subprocess.TimeoutExpired:
                    worker.kill()
                    worker.wait()


if __name__ == "__main__":
    main(sys.argv[1:])

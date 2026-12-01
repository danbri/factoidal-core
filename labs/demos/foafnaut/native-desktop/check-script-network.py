#!/usr/bin/env python3
"""Exercise the native --check-url path against local HTTP peers."""

import argparse
from collections import Counter
from contextlib import contextmanager
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
from pathlib import Path
import subprocess
import threading


def page(cross_origin):
    return f"""<!doctype html><p>Network fixture</p>
<script>
const abandoned = new XMLHttpRequest();
abandoned.open('GET', '/must-not-request');
abandoned.send();
abandoned.abort();
const sync = new XMLHttpRequest();
sync.open('GET', '/sync', false);
sync.send();
console.log('sync:' + sync.responseText);
const post = new XMLHttpRequest();
post.open('POST', '/echo');
post.onload = () => console.log('xhr:' + post.responseText);
post.send('sent via xhr');
fetch('/redirect').then(r => r.arrayBuffer()).then(a =>
    console.log('bytes:' + Array.from(new Uint8Array(a)).join(',')));
fetch('{cross_origin}/cors').then(() => console.log('cors:unexpected'),
    () => console.log('cors:denied'));
fetch('{cross_origin}/preflight', {{
    method: 'POST', headers: {{'X-BubbleWrap-Fixture': 'yes'}}, body: 'preflight body'
}}).then(r => r.text()).then(body => console.log('preflight:' + body));
</script>""".encode()


POLICY_PAGE = b"""<!doctype html><p>CSP fixture</p><script>
fetch('/blocked-by-csp').then(() => console.log('csp:unexpected'),
    () => console.log('csp:denied'));
</script>"""


WORKER_PAGE = b"""<!doctype html><p>Worker fixture</p><script>
const worker = new Worker('/worker.js');
worker.onmessage = ev => console.log(ev.data);
worker.postMessage('hello');
new Worker('/worker-terminated.js').terminate();
const protectedWorker = new Worker('/worker-protected.js');
protectedWorker.onmessage = ev => console.log(ev.data);
const redirected = new Worker('/worker-redirect.js');
redirected.onerror = ev => { console.log('worker:redirect-denied'); ev.preventDefault(); };
const wrongType = new Worker('/worker-wrong-type.js');
wrongType.onerror = ev => { console.log('worker:mime-denied'); ev.preventDefault(); };
</script>"""


WORKER_CSP_PAGE = b"""<!doctype html><p>Worker CSP fixture</p><script>
const blocked = new Worker('/worker-page-csp.js');
blocked.onerror = ev => { console.log('worker:page-csp'); ev.preventDefault(); };
fetch('/worker-csp-tick').then(r => r.text()).then(() => console.log('worker:csp-tick'));
</script>"""


WORKER_IMPORT_ISOLATION_PAGE = b"""<!doctype html><p>Worker import isolation</p><script>
const first = new Worker('/worker-cache.js');
first.onmessage = () => {
    const second = new Worker('/worker-confined.js');
    second.onmessage = ev => console.log(ev.data);
};
</script>"""


CLASSIC_IMPORT_PAGE = b"""<!doctype html><p>Classic worker imports</p><script>
const worker = new Worker('/classic/worker.js');
worker.onmessage = ev => console.log(ev.data);
worker.postMessage('hello');
const blocked = new Worker('/classic/sandboxed.js');
blocked.onerror = ev => { console.log('classic:sandbox-denied'); ev.preventDefault(); };
</script>"""


def frame_page(cross_origin):
    return f"""<!doctype html><head><meta name="referrer" content="origin"></head>
<body><p>Frame admission fixture</p><script>
const cross = document.createElement('iframe');
window.addEventListener('message', event => {{
    if (event.data === 'allowed') {{
        console.log('frame:cross:' + (event.origin === '{cross_origin}') + ':' +
                    (cross.contentDocument === null));
    }} else {{
        console.log('frame:unexpected:' + event.data);
    }}
}});
const same = document.createElement('iframe');
same.onload = () => {{
    const marker = same.contentDocument?.getElementById('admitted');
    if (marker) console.log('frame:same:' + marker.textContent);
}};
same.src = '/frames/same';
document.body.appendChild(same);
cross.setAttribute('referrerpolicy', 'no-referrer');
cross.src = '/frames/redirect';
document.body.appendChild(cross);
for (const path of ['/frames/xfo-denied', '/frames/ancestors-denied']) {{
    const rejected = document.createElement('iframe');
    rejected.src = '{cross_origin}' + path;
    document.body.appendChild(rejected);
}}
</script>""".encode()


def frame_container_policy_page(cross_origin):
    return f"""<!doctype html><head>
<meta http-equiv="Content-Security-Policy" content="frame-src 'self'">
</head><body><p>Container policy fixture</p>
<iframe src="{cross_origin}/frames/must-not-request"></iframe>
<iframe src="/frames/blocked-redirect"></iframe>
<script>console.log('frame:container');</script>""".encode()


class Fixture(BaseHTTPRequestHandler):
    def log_message(self, *_):
        return

    def reply(self, status, body=b"", mime="text/plain", fields=()):
        self.send_response(status)
        self.send_header("Content-Type", mime)
        self.send_header("Content-Length", str(len(body)))
        for name, value in fields:
            self.send_header(name, value)
        self.end_headers()
        if body:
            self.wfile.write(body)

    def seen(self):
        self.server.calls.append((self.command, self.path))

    def do_GET(self):
        self.seen()
        if self.path == "/page":
            self.reply(200, page(self.server.cross_origin), "text/html")
        elif self.path == "/module-page":
            self.reply(200, b'<p>Module fixture</p><script type="module" src="/module.js"></script>',
                       "text/html")
        elif self.path == "/module.js":
            self.reply(200, b"console.log('module:loaded');", "text/javascript")
        elif self.path == "/policy":
            self.reply(200, POLICY_PAGE, "text/html",
                       (("Content-Security-Policy", "script-src 'unsafe-inline'"),
                        ("Content-Security-Policy", "connect-src 'none'")))
        elif self.path == "/worker-page":
            self.reply(200, WORKER_PAGE, "text/html")
        elif self.path == "/worker-import-isolation":
            self.reply(200, WORKER_IMPORT_ISOLATION_PAGE, "text/html")
        elif self.path == "/worker-cache.js":
            self.reply(200, b"postMessage('cached');", "text/javascript")
        elif self.path == "/worker-confined.js":
            self.reply(200, b"""try {
              importScripts('/worker-cache.js');
              postMessage('worker:cache-bypass');
            } catch (error) { postMessage('worker:isolated:' + error.name); }
            """, "text/javascript", (("Content-Security-Policy", "script-src 'none'"),))
        elif self.path == "/worker-csp-page":
            self.reply(200, WORKER_CSP_PAGE, "text/html",
                       (("Content-Security-Policy", "worker-src 'none'"),))
        elif self.path == "/worker-csp-tick":
            self.reply(200, b"tick")
        elif self.path == "/worker.js":
            self.reply(302, fields=(("Location", "/worker-final/entry.js"),))
        elif self.path == "/worker-final/entry.js":
            self.reply(200, b"""onmessage = ev => {
              fetch('runtime').then(r => r.text()).then(text =>
                postMessage('worker:' + typeof document + ':' + location.pathname + ':' + ev.data + ':' + text));
            };""", "text/javascript")
        elif self.path == "/worker-final/runtime":
            self.reply(200, b"runtime")
        elif self.path == "/worker-protected.js":
            self.reply(200, b"""fetch('/worker-blocked-runtime').then(
              () => postMessage('worker:csp-unexpected'),
              () => postMessage('worker:response-csp'));
            """, "text/javascript", (("Content-Security-Policy", "connect-src 'none'"),))
        elif self.path == "/worker-redirect.js":
            self.reply(302, fields=(("Location", self.server.cross_origin + "/worker-external.js"),))
        elif self.path == "/worker-wrong-type.js":
            self.reply(200, b"postMessage('worker:mime-unexpected');", "text/plain",
                       (("X-Content-Type-Options", "nosniff"),))
        elif self.path == "/classic-import-page":
            self.reply(200, CLASSIC_IMPORT_PAGE, "text/html")
        elif self.path == "/classic/sandboxed.js":
            self.reply(200, b"postMessage('classic:sandbox-unexpected');", "text/javascript",
                       (("Content-Security-Policy", "sandbox allow-scripts"),))
        elif self.path == "/classic/worker.js":
            self.reply(200, b"""importScripts('startup.js');
              onmessage = ev => {
                importScripts('runtime.js');
                try {
                  importScripts('redirect.js');
                  postMessage('classic:redirect-unexpected');
                } catch (error) { postMessage('classic:redirect:' + error.name); }
                postMessage('classic:' + ev.data + ':' + startup + ':' + runtime);
              };
            """, "text/javascript", (("Content-Security-Policy", "script-src 'self'"),
                                   ("Referrer-Policy", "no-referrer")))
        elif self.path in ("/classic/startup.js", "/classic/runtime.js"):
            if self.headers.get("Referer") is not None:
                self.reply(400)
            elif self.path == "/classic/startup.js":
                self.reply(200, b"var startup = 'start';", "text/javascript")
            else:
                self.reply(200, b"var runtime = 'run';", "text/javascript")
        elif self.path == "/classic/redirect.js":
            self.reply(302, fields=(("Location", self.server.cross_origin + "/classic-external.js"),))
        elif self.path == "/frames/page":
            self.reply(200, frame_page(self.server.cross_origin), "text/html")
        elif self.path == "/frames/container":
            self.reply(200, frame_container_policy_page(self.server.cross_origin), "text/html")
        elif self.path == "/frames/same":
            self.reply(200, b"""<!doctype html><head>
              <meta http-equiv="Content-Security-Policy" content="script-src 'none'">
              </head><body><p id="admitted">marker</p>
              <script>parent.postMessage('meta policy bypass', '*');</script></body>""", "text/html",
                       (("X-Frame-Options", "SAMEORIGIN"),))
        elif self.path in ("/frames/redirect", "/frames/blocked-redirect"):
            suffix = "/frames/allow" if self.path == "/frames/redirect" else "/frames/must-not-request"
            self.reply(302, fields=(("Location", self.server.cross_origin + suffix),))
        elif self.path == "/frames/allow":
            if self.headers.get("Referer") is not None:
                self.reply(400)
            else:
                self.reply(200, b"<script>parent.postMessage('allowed', '*');</script>", "text/html",
                           (("Content-Security-Policy", "frame-ancestors " + self.server.allowed_ancestor),
                            ("X-Frame-Options", "DENY")))
        elif self.path == "/frames/xfo-denied":
            self.reply(200, b"<script>parent.postMessage('XFO bypass', '*');</script>", "text/html",
                       (("X-Frame-Options", "DENY"),))
        elif self.path == "/frames/ancestors-denied":
            self.reply(200, b"<script>parent.postMessage('frame-ancestors bypass', '*');</script>", "text/html",
                       (("Content-Security-Policy", "frame-ancestors 'none'"),))
        elif self.path == "/redirect":
            self.reply(302, fields=(("Location", "/binary"),))
        elif self.path == "/binary":
            self.reply(200, bytes([0, 255, 42]), "application/octet-stream")
        elif self.path == "/sync":
            self.reply(200, b"reply")
        elif self.path == "/cors":
            self.reply(200, b"no Access-Control-Allow-Origin")
        else:
            self.reply(404)

    def do_OPTIONS(self):
        self.seen()
        self.reply(204, fields=(
            ("Access-Control-Allow-Origin", self.headers["Origin"]),
            ("Access-Control-Allow-Methods", "POST"),
            ("Access-Control-Allow-Headers", "X-BubbleWrap-Fixture"),
        ))

    def do_POST(self):
        self.seen()
        body = self.rfile.read(int(self.headers["Content-Length"]))
        fields = ()
        if self.path == "/preflight":
            if self.headers["X-BubbleWrap-Fixture"] != "yes":
                self.reply(400)
                return
            fields = (("Access-Control-Allow-Origin", self.headers["Origin"]),)
        self.reply(200, body, fields=fields)


@contextmanager
def peer():
    with ThreadingHTTPServer(("127.0.0.1", 0), Fixture) as server:
        server.calls = []
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            yield server, f"http://127.0.0.1:{server.server_port}"
        finally:
            server.shutdown()
            thread.join()


def check(host, engine, url, logs):
    reply = subprocess.run([host, engine, "--check-url", url], check=True,
                           stdout=subprocess.PIPE, text=True, timeout=20)
    result = json.loads(reply.stdout)
    if not (result["scriptRan"] and result["errors"] == []
            and Counter(result["logs"]) == Counter(logs) and result["sceneFloats"] > 0):
        raise RuntimeError(f"{url} yielded unexpected script results: {result}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("host", type=Path)
    parser.add_argument("engine", type=Path)
    parser.add_argument("--worker-scripts", action="store_true",
                        help="also qualify the Lean dedicated worker entry feature")
    parser.add_argument("--worker-imports", action="store_true",
                        help="also qualify same-origin classic worker dependency loading")
    parser.add_argument("--frames", action="store_true",
                        help="qualify external iframe admission on an engine that can attach frames")
    args = parser.parse_args()
    with peer() as (other, cross_origin), peer() as (local, origin):
        local.cross_origin = cross_origin
        other.allowed_ancestor = origin
        check(args.host, args.engine, origin + "/page",
              ["sync:reply", "xhr:sent via xhr", "bytes:0,255,42", "cors:denied",
               "preflight:preflight body"])
        check(args.host, args.engine, origin + "/policy", ["csp:denied"])
        check(args.host, args.engine, origin + "/module-page", ["module:loaded"])
        expected = [
            ("GET", "/page"), ("GET", "/sync"), ("POST", "/echo"),
            ("GET", "/redirect"), ("GET", "/binary"), ("GET", "/policy"),
            ("GET", "/module-page"), ("GET", "/module.js"),
        ]
        if args.worker_scripts or args.worker_imports:
            check(args.host, args.engine, origin + "/worker-page",
                  ["worker:undefined:/worker-final/entry.js:hello:runtime", "worker:response-csp",
                   "worker:redirect-denied", "worker:mime-denied"])
            check(args.host, args.engine, origin + "/worker-csp-page", ["worker:page-csp", "worker:csp-tick"])
            check(args.host, args.engine, origin + "/worker-import-isolation",
                  ["worker:isolated:NetworkError"])
            expected.extend(("GET", path) for path in (
                "/worker-page", "/worker.js", "/worker-final/entry.js", "/worker-final/runtime", "/worker-protected.js",
                "/worker-redirect.js", "/worker-wrong-type.js", "/worker-csp-page",
                "/worker-csp-tick", "/worker-import-isolation", "/worker-cache.js",
                "/worker-confined.js"))
        if args.worker_imports:
            check(args.host, args.engine, origin + "/classic-import-page",
                  ["classic:redirect:NetworkError", "classic:hello:start:run", "classic:sandbox-denied"])
            expected.extend(("GET", path) for path in (
                "/classic-import-page", "/classic/worker.js", "/classic/sandboxed.js", "/classic/startup.js",
                "/classic/runtime.js", "/classic/redirect.js"))
        other_expected = [("GET", "/cors"), ("OPTIONS", "/preflight"), ("POST", "/preflight")]
        if args.frames:
            check(args.host, args.engine, origin + "/frames/page", ["frame:same:marker", "frame:cross:true:true"])
            check(args.host, args.engine, origin + "/frames/container", ["frame:container"])
            expected.extend(("GET", path) for path in (
                "/frames/page", "/frames/same", "/frames/redirect", "/frames/container", "/frames/blocked-redirect"))
            other_expected.extend(("GET", path) for path in (
                "/frames/allow", "/frames/xfo-denied", "/frames/ancestors-denied"))
        if (Counter(local.calls) != Counter(expected)
                or other.calls[:3] != other_expected[:3]
                or Counter(other.calls[3:]) != Counter(other_expected[3:])):
            raise RuntimeError(f"unexpected fixture requests: {local.calls}, {other.calls}")
        print(json.dumps({"pageRequests": local.calls, "crossOriginRequests": other.calls}))


if __name__ == "__main__":
    main()

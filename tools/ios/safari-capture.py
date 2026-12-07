#!/usr/bin/env python3
"""Mobile Safari producer of a reference capture for tools/layout-diff.py (issue 1473).

Runs on the Mac. Python 3 standard library only. Writes only under --out.

    python3 tools/ios/safari-capture.py --snapshots REALPAGES_DIR --out CAPTURE_DIR \
        [--target simulator|device] [--udid UDID] [--device-name "iPhone 17 Pro"] \
        [--only id,id] [--text 100,85,130,200] [--port 8765] [--address ADDR] [--no-webdriver]

REALPAGES_DIR: danbri/factoidal-builds third_party/realpages (the page snapshots, realpages ZIP
format), plus any extra snapshot the page set names (tools/layout-diff/pages.json).

How a page is served. This script serves every snapshot over HTTP from the Mac, so Safari and
Foafnaut read the same bytes: http://ADDR:PORT/<page id>/__h/<host>/<path>. In HTML and CSS
bodies, absolute URLs of the hosts in the snapshot (https://host/, http://host/, //host/) are
written as such local URLs; a root-relative request (/x) is resolved against the page of its
Referer. A URL that is not in the snapshot gets 404. ADDR is 127.0.0.1 for the simulator (it
reaches the Mac's loopback) and the Mac's LAN address for a device (--address, default from
`ipconfig getifaddr en0`; the phone and the Mac must be on one network).

Text size: the document URL gets __ldtext=N; the server adds
`<style>html{-webkit-text-size-adjust:N%!important}</style>` at the start of <head>. That is the
property Safari's own text size control changes on iOS.

Boxes and picture. With WebDriver (safaridriver, a session with capabilities platformName iOS,
browserName Safari and safari:useSimulator true, or safari:deviceUDID for a device), the script
navigates, waits for the load and 1.5 s, runs tools/layout-diff/boxes.js and takes the WebDriver
screenshot (the web content area). Without a WebDriver session it falls back to
`xcrun simctl openurl` and `xcrun simctl io screenshot` (simulator only): the picture then holds
the status bar and Safari's own bars, and there are no boxes; boxes.json says so.

One-time Mac steps for WebDriver (the script prints them when no session starts):
  1. sudo safaridriver --enable
  2. Safari > Settings > Advanced > "Show features for web developers"; then
     Develop > "Allow Remote Automation".
  On the phone: Settings > Apps > Safari > Advanced > Remote Automation (and Web Inspector).
"""
import argparse, http.server, json, os, re, socketserver, subprocess, sys, threading, time, urllib.error
import urllib.parse, urllib.request, zipfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
BOXES = open(os.path.join(ROOT, "tools", "layout-diff", "boxes.js"), encoding="utf-8").read()
MAC_STEPS = """WebDriver gave no session. One-time steps on the Mac:
  1. sudo safaridriver --enable
  2. Safari > Settings > Advanced > "Show features for web developers";
     then Develop > "Allow Remote Automation".
  On a device also: Settings > Apps > Safari > Advanced > Remote Automation (and Web Inspector),
  and the phone and the Mac on one network.
Falling back to simulator screenshots with no boxes."""


# ---- snapshots and the server ------------------------------------------------------------

class Snapshot:
    def __init__(self, path):
        self.zip = zipfile.ZipFile(path)
        m = json.loads(self.zip.read("manifest.json"))
        self.url = m["url"]
        self.exact, self.loose, self.hosts = {}, {}, set()
        for e in m["entries"]:
            self.exact.setdefault(self.key(e["url"]), e)
            self.loose.setdefault(self.key(e["url"], True), e)
            try:
                self.hosts.add(urllib.parse.urlsplit(e["url"]).netloc)
            except ValueError:
                pass

    @staticmethod
    def key(u, sort=False):
        s = urllib.parse.urlsplit(u)
        q = s.query
        if sort:
            q = urllib.parse.urlencode(sorted(urllib.parse.parse_qsl(q, keep_blank_values=True)))
        return urllib.parse.urlunsplit((s.scheme, s.netloc, s.path or "/", q, ""))

    def lookup(self, url):
        for u in (url, url.replace("https://", "http://", 1) if url.startswith("https://") else url.replace("http://", "https://", 1)):
            e = self.exact.get(self.key(u)) or self.loose.get(self.key(u, True))
            if e:
                return e
        return None

    def body(self, e):
        return self.zip.read(e["body"]) if e.get("body") else b""


def make_handler(snaps, base):
    """base: the scheme and authority the browser uses for this server."""

    def local(page, host):
        return f"{base}/{page}/__h/{host}/"

    def rewrite(text, page, snap):
        for host in sorted(snap.hosts, key=len, reverse=True):
            for prefix in (f"https://{host}/", f"http://{host}/", f"//{host}/"):
                text = text.replace(prefix, local(page, host))
                text = text.replace(prefix.replace("/", "\\/"), local(page, host).replace("/", "\\/"))
        return text

    class H(http.server.BaseHTTPRequestHandler):
        def log_message(self, *a):
            pass

        def do_GET(self):
            path = self.path
            m = re.match(r"^/([^/]+)/__h/([^/]+)(/.*)?$", path)
            if not m:
                ref = self.headers.get("Referer", "")
                rm = re.match(r"^[a-z]+://[^/]+/([^/]+)/__h/([^/]+)/", ref)
                if not rm:
                    return self.send_error(404)
                m = re.match(r"^/([^/]+)/__h/([^/]+)(/.*)?$", f"/{rm.group(1)}/__h/{rm.group(2)}{path}")
            page, host, rest = m.group(1), m.group(2), m.group(3) or "/"
            snap = snaps.get(page)
            if snap is None:
                return self.send_error(404)
            s = urllib.parse.urlsplit(rest)
            qs = urllib.parse.parse_qsl(s.query, keep_blank_values=True)
            text_size = next((v for k, v in qs if k == "__ldtext"), None)
            query = urllib.parse.urlencode([(k, v) for k, v in qs if k != "__ldtext"])
            e = snap.lookup(urllib.parse.urlunsplit(("https", host, s.path, query, "")))
            hops = 0
            while e and 300 <= e["status"] < 400 and hops < 10:
                loc = next((v for k, v in e["headers"] if k.lower() == "location"), None)
                if not loc:
                    break
                target = urllib.parse.urljoin(e["url"], loc)
                e = snap.lookup(target)
                hops += 1
            if not e:
                return self.send_error(404, "not in the snapshot")
            headers = [(k, v) for k, v in e["headers"]
                       if k.lower() not in ("content-encoding", "content-length", "transfer-encoding", "set-cookie",
                                            "content-security-policy", "strict-transport-security", "location")]
            ctype = next((v for k, v in headers if k.lower() == "content-type"), "")
            body = snap.body(e)
            if "html" in ctype or "css" in ctype or "javascript" in ctype:
                charset = (re.search(r"charset=([\w-]+)", ctype) or [None, "utf-8"])[1]
                try:
                    text = body.decode(charset, errors="surrogateescape")
                    text = rewrite(text, page, snap)
                    if "html" in ctype and text_size:
                        style = f"<style>html{{-webkit-text-size-adjust:{int(text_size)}% !important}}</style>"
                        hm = re.search(r"<head[^>]*>", text, re.I)
                        text = text[:hm.end()] + style + text[hm.end():] if hm else style + text
                    body = text.encode(charset, errors="surrogateescape")
                except LookupError:
                    pass
            self.send_response(e["status"] if e["status"] < 300 or e["status"] >= 400 else 200)
            for k, v in headers:
                self.send_header(k, v)
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(body)

    return H


class Server(socketserver.ThreadingMixIn, http.server.HTTPServer):
    daemon_threads = True
    allow_reuse_address = True


# ---- WebDriver -------------------------------------------------------------------------

class WebDriver:
    def __init__(self, port):
        self.base = f"http://127.0.0.1:{port}"
        self.session = None

    def call(self, method, path, body=None, timeout=120):
        data = None if body is None else json.dumps(body).encode()
        req = urllib.request.Request(self.base + path, data=data, method=method, headers={"Content-Type": "application/json"})
        with urllib.request.urlopen(req, timeout=timeout) as r:
            return json.loads(r.read() or b"{}").get("value")

    def start(self, caps):
        v = self.call("POST", "/session", {"capabilities": {"alwaysMatch": caps}}, timeout=300)
        self.session = v["sessionId"]

    def s(self, method, path, body=None):
        return self.call(method, f"/session/{self.session}{path}", body)

    def stop(self):
        if self.session:
            try:
                self.call("DELETE", f"/session/{self.session}")
            except Exception:
                pass


def simctl(*args, check=True):
    return subprocess.run(["xcrun", "simctl", *args], capture_output=True, text=True, check=check)


def simulator_udid(name):
    devs = json.loads(simctl("list", "devices", "available", "-j").stdout)["devices"]
    for runtime, ds in sorted(devs.items(), reverse=True):
        for d in ds:
            if d["name"] == name:
                return d["udid"]
    raise SystemExit(f"no available simulator named {name!r} (xcrun simctl list devices)")


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--snapshots", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--pages", default=os.path.join(ROOT, "tools", "layout-diff", "pages.json"))
    ap.add_argument("--target", choices=["simulator", "device"], default="simulator")
    ap.add_argument("--udid", help="device or simulator UDID (default: the simulator named --device-name)")
    ap.add_argument("--device-name", default="iPhone 17 Pro")
    ap.add_argument("--only")
    ap.add_argument("--text", default="100,85,130,200", help="text sizes in percent, for pages whose variants list them")
    ap.add_argument("--port", type=int, default=8765)
    ap.add_argument("--driver-port", type=int, default=4723)
    ap.add_argument("--address", help="address the browser uses for this server (device: the Mac's LAN address)")
    ap.add_argument("--no-webdriver", action="store_true")
    ap.add_argument("--settle", type=float, default=1.5)
    a = ap.parse_args()

    manifest = json.load(open(a.pages))
    only = set(a.only.split(",")) if a.only else None
    pages = [p for p in manifest["pages"] if "snapshot" in p and (not only or p["id"] in only)]
    snaps = {}
    for p in pages:
        path = os.path.join(a.snapshots, p["snapshot"])
        if os.path.exists(path):
            snaps[p["id"]] = Snapshot(path)
        else:
            print(json.dumps({"page": p["id"], "error": f"no snapshot {path}"}))
    if a.address:
        address = a.address
    elif a.target == "device":
        address = subprocess.run(["ipconfig", "getifaddr", "en0"], capture_output=True, text=True).stdout.strip()
        if not address:
            raise SystemExit("no LAN address on en0; give --address")
    else:
        address = "127.0.0.1"
    base = f"http://{address}:{a.port}"
    server = Server(("0.0.0.0" if a.target == "device" else "127.0.0.1", a.port), make_handler(snaps, base))
    threading.Thread(target=server.serve_forever, daemon=True).start()

    udid = a.udid
    if a.target == "simulator":
        udid = udid or simulator_udid(a.device_name)
        simctl("boot", udid, check=False)
        simctl("bootstatus", udid, "-b", check=False)
    elif not udid:
        raise SystemExit("--target device needs --udid")

    driver, proc = None, None
    if not a.no_webdriver:
        proc = subprocess.Popen(["safaridriver", "-p", str(a.driver_port)], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        time.sleep(2)
        driver = WebDriver(a.driver_port)
        caps = {"platformName": "iOS", "browserName": "Safari"}
        if a.target == "simulator":
            caps.update({"safari:useSimulator": True, "safari:deviceUDID": udid})
        else:
            caps.update({"safari:deviceUDID": udid})
        try:
            driver.start(caps)
        except Exception as e:
            print(f"safaridriver: {e}", file=sys.stderr)
            print(MAC_STEPS, file=sys.stderr)
            driver = None
            if a.target == "device":
                # Fall back to the simulator: it reaches the server at the Mac's LAN address too.
                udid = simulator_udid(a.device_name)
                simctl("boot", udid, check=False)
                simctl("bootstatus", udid, "-b", check=False)
                a.target = "simulator"

    texts = [int(t) for t in a.text.split(",")]
    failures = 0
    try:
        for p in pages:
            if p["id"] not in snaps:
                failures += 1
                continue
            host = urllib.parse.urlsplit(snaps[p["id"]].url).netloc
            s = urllib.parse.urlsplit(snaps[p["id"]].url)
            for t in texts:
                name = f"safari-t{t}"
                if f"phone-t{t}" not in p.get("variants", ["phone-t100"]):
                    continue
                q = s.query + ("&" if s.query else "") + f"__ldtext={t}"
                url = f"{base}/{p['id']}/__h/{host}{s.path or '/'}?{q}"
                d = os.path.join(a.out, p["id"], name)
                os.makedirs(d, exist_ok=True)
                t0 = time.time()
                rec = {"renderer": f"safari ({a.target} {udid})", "page": p["id"], "url": p["url"], "served": url,
                       "variant": name, "text": t, "textMethod": "-webkit-text-size-adjust in a <style> at the start of <head>"}
                try:
                    if driver:
                        driver.s("POST", "/url", {"url": url})
                        time.sleep(a.settle)
                        boxes = json.loads(driver.s("POST", "/execute/sync", {"script": "return (" + BOXES.strip().rstrip(";") + "\n);", "args": []}))
                        driver.s("POST", "/execute/sync", {"script": "window.scrollTo(0,0)", "args": []})
                        time.sleep(0.3)
                        import base64
                        png = base64.b64decode(driver.s("GET", "/screenshot"))
                        open(os.path.join(d, "screenshot.png"), "wb").write(png)
                        dpr = driver.s("POST", "/execute/sync", {"script": "return window.devicePixelRatio", "args": []})
                        rec.update({"viewport": {"width": boxes["innerWidth"], "height": boxes["innerHeight"]}, "scale": dpr,
                                    "screenshot": "WebDriver screenshot (web content area)", **boxes})
                    else:
                        simctl("openurl", udid, url)
                        time.sleep(4 + a.settle)
                        simctl("io", udid, "screenshot", os.path.join(d, "screenshot.png"))
                        rec.update({"elements": [], "error": "no WebDriver session: no boxes",
                                    "screenshot": "simctl io screenshot: whole screen, with the status bar and Safari's bars"})
                    json.dump(rec, open(os.path.join(d, "boxes.json"), "w"), ensure_ascii=False)
                    print(json.dumps({"page": p["id"], "variant": name, "ms": int((time.time() - t0) * 1000),
                                      "elements": len(rec.get("elements", []))}))
                except Exception as e:
                    failures += 1
                    print(json.dumps({"page": p["id"], "variant": name, "error": str(e)[:300]}))
    finally:
        if driver:
            driver.stop()
        if proc:
            proc.terminate()
        server.shutdown()
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())

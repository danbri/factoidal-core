#!/usr/bin/env python3
"""The start page and its feeds through the engine library (owner, 2026-12-08, verbatim: "Also we
need a start page - i can't watch that animation every time we browse. Maybe rss feeds widget in
new tabs page?"). Design record: docs/designissues/2026-12-08-foafnaut-start-page-feeds.md.

    python3 tools/ios/test_start_page_feeds.py --lib labs/demos/foafnaut/.build/web-render/engines/libweb-render.so

The engine requests are those of the view host of iOS and Android (`tools/ios/view-host`) and of
the desktop browser: `appStartPage`, `shellCommitFocus`, `stateProfile` (`feedAdd`, `feedsDue`,
`feedsSettle`, `newTabPage`), `feedSync` with the wires answered here from fixtures (no network),
`shellRoute` with the Settings form, `desktopSettingsPage`. Checks: the start page is the new tab
page (the bundled ident page only with the launch option), the start keeps the focus on a phone,
an RSS 2.0 feed and an Atom 1.0 feed give their newest items, a 404 and a document that is not a
feed give a one-line state, the new tab page made from the profile's cache shows the items at once,
and a later failure keeps the cached items. In Tor mode (`tor: true`) a feed fetch and a pod sync
make no wire and give their reason; a page that holds the person's input (a focused field, a typed
value) is not replaced (`scriptSession` `replaceCheck`).
Prints "N pass, M fail (out of T)"; exit 0 when every check passes.
"""
import argparse
import base64
import ctypes
import json
import sys

RSS = """<?xml version="1.0" encoding="UTF-8"?>
<rss version="2.0"><channel><title>Fixture RSS</title><link>https://rss.test/</link>
<item><title>Older item</title><link>https://rss.test/older</link><pubDate>Fri, 04 Dec 2026 09:00:00 +0000</pubDate></item>
<item><title>Newest &amp; best</title><link>/newest</link><pubDate>Mon, 07 Dec 2026 09:00:00 +0000</pubDate></item>
</channel></rss>"""

ATOM = """<?xml version="1.0" encoding="utf-8"?>
<feed xmlns="http://www.w3.org/2005/Atom"><title>Fixture Atom</title>
<entry><title type="html">An &lt;em&gt;Atom&lt;/em&gt; entry</title><link href="https://atom.test/1"/>
<updated>2026-12-08T10:00:00Z</updated></entry></feed>"""

results = []


def check(what, ok, detail=""):
    results.append(bool(ok))
    print(("PASS " if ok else "FAIL ") + what + ("" if ok or not detail else "  " + str(detail)[:600]), flush=True)


class Engine:
    def __init__(self, path):
        lib = ctypes.CDLL(path)
        lib.web_session_new.restype = ctypes.c_void_p
        lib.web_session_call.restype = ctypes.c_void_p
        lib.web_session_call.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p,
                                         ctypes.c_uint32, ctypes.c_uint32]
        lib.web_render_free.argtypes = [ctypes.c_void_p]
        self.lib = lib
        self.session = lib.web_session_new()

    def call(self, request, html=b"", size=(1, 1)):
        p = self.lib.web_session_call(self.session, html, json.dumps(request).encode(), size[0], size[1])
        if not p:
            return {}
        text = ctypes.string_at(p).decode()
        self.lib.web_render_free(p)
        return json.loads(text)


class Profile:
    """The profile of a host in small: the snapshot in memory (`profile.rs`)."""

    def __init__(self, engine):
        self.engine, self.snapshot = engine, ""

    def transact(self, request, now=0):
        answer = self.engine.call(dict(request, op="stateProfile", snapshot=self.snapshot, now=now))
        if "snapshot" in answer:
            self.snapshot = answer.pop("snapshot")
        return answer


# The servers of the fixtures: a name resolves to a public address; each URL gives an answer.
SERVED = {
    "https://rss.test/feed": (200, "application/rss+xml", RSS),
    "https://atom.test/feed": (200, "application/atom+xml", ATOM),
    "https://gone.test/feed": (404, "text/html", "<p>Not found</p>"),
    "https://page.test/feed": (200, "text/html", "<html><body>a page</body></html>"),
}

RSS1 = """<?xml version="1.0"?><rdf:RDF xmlns:rdf="http://www.w3.org/1999/02/22-rdf-syntax-ns#"
xmlns="http://purl.org/rss/1.0/"><channel rdf:about="https://rss1.test/"><title>RSS 1.0</title></channel>
<item rdf:about="https://rss1.test/a"><title>An RSS 1.0 item</title><link>https://rss1.test/a</link></item></rdf:RDF>"""


def carry(wire):
    if wire.get("resolve"):
        return {"id": wire["id"], "addresses": ["93.184.215.14"]}
    status, kind, body = SERVED.get(wire["url"], (404, "text/plain", ""))
    return {"id": wire["id"], "status": status, "statusText": "", "headers": [["Content-Type", kind]],
            "bodyBase64": base64.b64encode(body.encode()).decode()}


def fetch(engine, feeds, tor=False):
    """`native-core` `feeds::run_sync` in small: the wires of `feedSync`, answered from SERVED."""
    answer = engine.call({"op": "feedSync", "action": "begin", "feeds": feeds, "tor": tor})
    wires = []
    for _ in range(200):
        if "done" in answer:
            return answer["done"], wires
        wires.append(answer["wire"])
        answer = engine.call({"op": "feedSync", "action": "reply", "sync": answer["sync"],
                              "reply": carry(answer["wire"]), "tor": tor})
    raise SystemExit("feedSync did not end")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lib", required=True, help="the engine library (libweb-render.so)")
    args = parser.parse_args()
    engine = Engine(args.lib)

    start = engine.call({"op": "appStartPage", "startBundled": False, "bundled": "first"})
    check("the browser starts on the new tab page", start == {"page": "newtab", "url": "foafnaut://newtab"}, start)
    measured = engine.call({"op": "appStartPage", "startBundled": True, "bundled": "first"})
    check("the launch option of the measured phone runs starts on the bundled ident page",
          measured == {"page": "app", "url": "foafnaut://app/first"}, measured)
    phone = engine.call({"op": "shellCommitFocus", "url": "foafnaut://newtab", "appStart": True, "screenKeyboard": True})
    desk = engine.call({"op": "shellCommitFocus", "url": "foafnaut://newtab"})
    check("at app start a phone keeps the focus on the page; a new tab focuses the address field",
          phone.get("focus") == "page" and desk.get("focus") == "address", (phone, desk))

    profile = Profile(engine)
    first = profile.transact({"action": "newTabPage"})
    source = first.get("source", "")
    check("the new tab page links the ident animation and has the feeds section",
          first.get("url") == "foafnaut://newtab" and 'href="foafnaut://app/first">Foafnaut ident</a>' in source
          and '<div class="card" id="feeds"><h2>Feeds</h2>' in source, source[:300])
    check("before a fetch each default feed shows a state line",
          "W3C News: not loaded yet" in source and "Hacker News: not loaded yet" in source)

    # The list: remove the defaults (no network in this test), add the fixtures.
    for url in ("https://www.w3.org/news/feed/", "https://hnrss.org/frontpage"):
        profile.transact({"action": "feedRemove", "argument": url}, now=1000)
    for url in SERVED:
        profile.transact({"action": "feedAdd", "argument": url}, now=1000)
    bad = profile.engine.call({"op": "stateProfile", "action": "feedAdd", "argument": "file:///etc/passwd",
                               "snapshot": profile.snapshot})
    check("a feed address that is not http or https is refused", "error" in bad or "snapshot" not in bad, bad)
    due = profile.transact({"action": "feedsDue"}, now=2000)
    check("the four feeds are due", due.get("feeds") == list(SERVED), due)

    done, wires = fetch(engine, due["feeds"])
    by_url = {r["url"]: r for r in done["results"]}
    rss = by_url.get("https://rss.test/feed", {})
    check("RSS 2.0: newest item first, relative link resolved",
          [i.get("name") for i in rss.get("items", [])] == ["Newest & best", "Older item"]
          and rss["items"][0].get("url") == "https://rss.test/newest"
          and rss["items"][0].get("datePublished") == "2026-12-07", rss)
    atom = by_url.get("https://atom.test/feed", {})
    check("Atom 1.0: an html title is text", [i.get("name") for i in atom.get("items", [])] == ["An Atom entry"], atom)
    check("a 404 is a failure with its status", by_url.get("https://gone.test/feed", {}).get("error") == "HTTP 404", by_url)
    check("an HTML page is not a feed",
          by_url.get("https://page.test/feed", {}).get("error") == "not a feed: neither RSS 2.0 nor Atom 1.0", by_url)
    check("each feed is a lookup, then a GET marked as a navigation, with no cookie",
          sum(1 for w in wires if w.get("resolve")) == 4
          and all(w.get("method") == "GET" and ["Sec-Fetch-Mode", "navigate"] in w.get("headers", [])
                  and not any(h[0].lower() == "cookie" for h in w.get("headers", []))
                  for w in wires if not w.get("resolve")), wires)

    profile.transact({"action": "feedsSettle", "result": done}, now=3000)
    page = profile.transact({"action": "newTabPage"}).get("source", "")
    check("the new tab page from the cache shows the items, title as a link, with source and date",
          '<a href="https://rss.test/newest">Newest &amp; best</a> <span class="src">rss.test, 2026-12-07</span>' in page
          or '<a href="https://rss.test/newest">Newest &amp; best</a> <span class="src">Fixture RSS, 2026-12-07</span>' in page,
          page[page.find('id="feeds"'):][:800])
    check("a failed feed shows a one-line state", "gone.test: not reachable (HTTP 404)" in page, page[page.find('id="feeds"'):][:1200])
    later = profile.transact({"action": "feedsDue"}, now=4000)
    check("after a fetch nothing is due for 30 minutes", later.get("feeds") == [] and 0 < later.get("waitMs", 0) <= 1800000, later)

    SERVED["https://rss.test/feed"] = (503, "text/plain", "")
    done2, _ = fetch(engine, ["https://rss.test/feed"])
    profile.transact({"action": "feedsSettle", "result": done2}, now=1900000)
    page2 = profile.transact({"action": "newTabPage"}).get("source", "")
    check("a later failure keeps the last good items and shows the reason",
          "Newest &amp; best" in page2 and "Fixture RSS: not reachable (HTTP 503)" in page2,
          page2[page2.find('id="feeds"'):][:800])

    # Tor mode (issue 1524): the carrier of feeds and pod syncs has no Tor route, so Lean makes
    # no wire for a feed or a pod sync while the host's Tor mode is on.
    done_tor, wires_tor = fetch(engine, ["https://rss.test/feed", "https://atom.test/feed"], tor=True)
    check("Tor mode: a feed fetch makes no wire, and each feed is refused with its reason",
          wires_tor == [] and [r.get("error") for r in done_tor["results"]]
          == ["not fetched while Tor is on", "not fetched while Tor is on"], (wires_tor, done_tor))
    started = engine.call({"op": "feedSync", "action": "begin", "feeds": ["https://rss.test/feed"]})
    late = engine.call({"op": "feedSync", "action": "reply", "sync": started.get("sync"), "tor": True,
                        "reply": carry(started.get("wire", {}))})
    check("Tor turned on during a fetch: the next step makes no wire",
          "wire" in started and "wire" not in late and "done" in late, late)
    profile.transact({"action": "feedsSettle", "result": done_tor}, now=3700000)
    page_tor = profile.transact({"action": "newTabPage"}).get("source", "")
    check("the new tab page says that a feed was not fetched while Tor is on, and keeps the items",
          "Fixture RSS: not fetched while Tor is on" in page_tor and "Newest &amp; best" in page_tor,
          page_tor[page_tor.find('id="feeds"'):][:800])
    copy = json.dumps({"format": "foafnaut-pod-1", "pod": "https://pod.test/me/", "loaded": True})
    pod_begin = engine.call({"op": "podSync", "action": "begin", "pod": copy, "job": "load", "token": "tok",
                             "tor": True})
    pod_direct = engine.call({"op": "podSync", "action": "begin", "pod": copy, "job": "load", "token": "tok"})
    check("Tor mode: a pod sync makes no wire and ends with its reason; direct mode makes a wire",
          "wire" not in pod_begin and (pod_begin.get("done") or {}).get("reach") == "not made while Tor is on"
          and "wire" in pod_direct, (pod_begin, json.dumps(pod_direct)[:200]))

    # The page is not replaced while it holds the person's input (issue 1524): the host asks
    # `scriptSession` `replaceCheck` before it draws the new tab page again after a fetch.
    size = (1200, 3000)

    def session_on(source):
        answer = engine.call({"op": "scriptSession", "action": "start", "engine": "bubblepop",
                              "url": "foafnaut://newtab", "width": size[0], "height": size[1],
                              "zoomUnit": 100, "instructionsPerMs": 7000}, source.encode(), size)
        script = answer.get("session")
        engine.call({"op": "scriptSession", "action": "presentation", "session": script, "ms": 0,
                     "full": True, "zoomUnit": 100, "compositor": True}, b"", size)
        return script

    def tap(script, x, y):
        out = None
        for step in ("pointerDown", "pointerUp"):
            out = engine.call({"op": "scriptSession", "action": "actions", "session": script, "zoomUnit": 100,
                               "actions": [{"type": "pointer", "id": "mouse1", "parameters": {"pointerType": "mouse"},
                                            "actions": [{"type": "pointerMove", "x": x, "y": y, "origin": "viewport"},
                                                        {"type": step, "button": 0}]}]}, b"", size)
        return out

    def replace(script):
        return engine.call({"op": "scriptSession", "action": "replaceCheck", "session": script}, b"", size)

    script = session_on(page_tor)
    check("a new tab page with no input may be replaced", replace(script).get("replace") is True, replace(script))
    def find_field(script):
        for y in range(0, 1500, 10):
            for x in range(20, size[0], 60):
                if (tap(script, x, y) or {}).get("textEntry", {}).get("type") == "text":
                    return (x, y)
        return None

    def blur(script):
        # A tap on the page outside any control or link ends the text entry.
        for (x, y) in [(5, 5), (size[0] - 5, 5), (5, size[1] - 5), (size[0] - 5, size[1] - 5)]:
            out = tap(script, x, y) or {}
            if "textEntry" not in out and not out.get("navigate"):
                return (x, y)
        return None

    field = find_field(script)
    check("a text field of the new tab page takes the focus", field is not None)
    held = replace(script)
    check("while a text field has the focus the page is not replaced",
          held.get("replace") is False and held.get("reason") == "the page holds the person's input", held)
    for ch in "rdf":
        engine.call({"op": "scriptSession", "action": "key", "session": script, "text": ch}, b"", size)
    left = blur(script)
    check("after the focus leaves, a typed value still holds the page",
          left is not None and replace(script).get("replace") is False, (left, replace(script)))
    empty = session_on(page_tor)
    focused = field is not None and "textEntry" in (tap(empty, *field) or {})
    left = blur(empty)
    check("a field that had the focus but holds no text does not hold the page",
          focused and left is not None and replace(empty).get("replace") is True, (focused, left, replace(empty)))

    form = engine.call({"op": "shellRoute", "document": "foafnaut://settings", "base": "foafnaut://settings",
                        "storageRootForm": True, "activated": True,
                        "form": {"url": "foafnaut://settings?feed=https%3A%2F%2Fnew.test%2Frss", "method": "get"}})
    check("the Settings form adds a feed through the profile",
          form.get("preference") == {"action": "feedAdd", "argument": "https://new.test/rss", "refreshSettings": True}, form)
    other = engine.call({"op": "shellRoute", "document": "https://evil.test/", "base": "https://evil.test/",
                         "storageRootForm": True, "activated": True,
                         "form": {"url": "foafnaut://settings?feed=https%3A%2F%2Fnew.test%2Frss", "method": "get"}})
    check("a form of another page does not change the list", "preference" not in other, other)
    read = profile.transact({"action": "desktopSettingsRead"})
    settings = engine.call({"op": "desktopSettingsPage", "profile": True, "storageRootForm": True,
                            "feeds": read.get("feeds", []), "platform": "ios"}).get("source", "")
    check("Settings has a Feeds section with each feed and an Add field",
          "<h2>Feeds</h2>" in settings and 'name="unfeed" value="https://gone.test/feed"' in settings
          and 'name="feed"' in settings, settings[settings.find("<h2>Feeds"):][:400])

    # Expected failure, https://github.com/danbri/factoidal-core/issues/1524: RSS 1.0 is refused.
    # The suite fails when it starts to pass, so the check becomes a real one.
    SERVED["https://rss1.test/feed"] = (200, "application/rdf+xml", RSS1)
    done3, _ = fetch(engine, ["https://rss1.test/feed"])
    rss1 = done3["results"][0]
    read_rss1 = [i.get("name") for i in rss1.get("items", [])] == ["An RSS 1.0 item"]
    check("xfail (issue 1524): RSS 1.0 is not read yet", not read_rss1, "unexpected pass: make it a real check")

    print(f"{sum(results)} pass, {len(results) - sum(results)} fail (out of {len(results)})")
    sys.exit(0 if all(results) else 1)


if __name__ == "__main__":
    main()

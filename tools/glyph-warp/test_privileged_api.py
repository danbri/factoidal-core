#!/usr/bin/env python3
"""The page global `foafnaut` (`foafnaut.glyphWarp`, WebApi op 230) exists only in a top-level
document whose address is foafnaut://..., and the built-in page foafnaut://warp stops drawing when
its motion is off (issue https://github.com/danbri/factoidal-core/issues/1562; invariants of
https://github.com/danbri/factoidal/issues/1120, record docs/designissues/2026-12-09-showcase-pages.md,
section "Glyph warp").

Cases (each prints PASS or FAIL):
  top level        a foafnaut:// document has `foafnaut`, the call works, the turn is changed
  warped pixels    the render of that page differs from the same page with no script session
  web page         an https:// document has no `foafnaut` ('foafnaut' in window is false)
  look-alike       https://evil.test/foafnaut://warp and FOAFNAUT://warp have no `foafnaut`
  frame of a web   a web page's frame whose document the host gives as foafnaut://warp (as if a
    page          host loaded it) has no `foafnaut` (its message to the page says "undefined")
  frame of ours    a frame inside a foafnaut:// page (srcdoc, sandboxed) has no `foafnaut`
  window.open      a web page that opens foafnaut://warp gets no `foafnaut` through the window
  warp page        foafnaut://warp from the engine (op builtinPage) runs, asks for frames while
    animates       its motion is on, and a turn changes the warp
  warp page        after Space (motion off) no turn asks for a frame (nextWake null, frames 0)
    stops          and no turn is changed: the host draws nothing while nothing moves

Usage, from the repository root, after labs/demos/foafnaut/build-web-render.sh --native:
    python3 tools/glyph-warp/test_privileged_api.py --lib labs/demos/foafnaut/.build/web-render/engines/libweb-render.so
Prints "N pass, M fail (out of K)"; exit code 1 on a fail.
"""
import argparse
import base64
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools/ios"))
import test_offline_page_draws as host  # noqa: E402

W, H = 800, 600
results = []


def check(what, ok, detail=""):
    results.append(bool(ok))
    print(("PASS " if ok else "FAIL ") + what + (f" ({detail})" if detail else ""), flush=True)


PROBE = b"""<!doctype html><html><body><p style="font-size:40px">Probe text for the warp</p><script>
console.log('typeof ' + typeof foafnaut);
console.log('in ' + ('foafnaut' in window));
try { foafnaut.glyphWarp({x: 120, y: 40, radius: 90, strength: 0.9}); console.log('call ok'); }
catch (e) { console.log('call threw ' + e.name); }
window.addEventListener('message', function (e) { console.log('frame says ' + e.data); });
</script></body></html>"""

FRAME_REPORT = ("<script>try { parent.postMessage(typeof foafnaut, '*'); } catch (e) {}"
                "try { opener && opener.postMessage(typeof foafnaut, '*'); } catch (e) {}</script>")


def start(engine, source, url, **extra):
    request = {"op": "scriptSession", "action": "start", "engine": "bubblepop", "url": url,
               "navigations": True, "width": W, "height": H}
    request.update(extra)
    return engine.call(source, request)


def turn(engine, sid, ms, **extra):
    request = {"op": "scriptSession", "action": "presentation", "session": sid, "ms": ms, "full": True}
    request.update(extra)
    return engine.call(b"", request)


def logs_of(*answers):
    return [line for a in answers for line in (a.get("logs") or [])]


def has(lines, text):
    return any(text in line for line in lines)


def pixels(engine, source, url, commands):
    head, sections = engine.render(source, {"op": "render", "url": url, "cpu": True, "checks": False,
                                            "liberal": True, "commands": commands})
    return sections[head["pixelsSection"]] if "pixelsSection" in head else b""


def run(lib):
    # top level, and its pixels
    e = host.Engine(lib, W, H)
    try:
        e.bundled_fonts(PROBE, {"url": "foafnaut://warp", "liberal": True})
        a = start(e, PROBE, "foafnaut://warp")
        t = turn(e, a.get("session", 0), 20)
        lines = logs_of(a, t)
        check("top level: foafnaut:// document has foafnaut and the call works",
              has(lines, "typeof object") and has(lines, "call ok"), "; ".join(lines[:4]))
        check("top level: the turn that set the warp is changed", a.get("changed") is True or t.get("changed") is True)
        warped = pixels(e, PROBE, "foafnaut://warp", a.get("commands") or [])
    finally:
        e.close()
    e = host.Engine(lib, W, H)
    try:
        e.bundled_fonts(PROBE, {"url": "foafnaut://warp", "liberal": True})
        plain = pixels(e, PROBE, "foafnaut://warp", [])
    finally:
        e.close()
    diff = sum(1 for i in range(0, min(len(plain), len(warped)), 4) if plain[i:i + 3] != warped[i:i + 3])
    check("warped pixels: the page's warp changes the picture", len(plain) > 0 and len(plain) == len(warped) and diff > 50,
          f"{diff} pixels differ")

    # web pages and look-alike addresses
    for url, what in [("https://example.test/", "web page"), ("https://evil.test/foafnaut://warp", "look-alike path"),
                      ("FOAFNAUT://warp", "look-alike case"), ("about:blank", "about:blank")]:
        e = host.Engine(lib, W, H)
        try:
            a = start(e, PROBE, url)
            lines = logs_of(a)
            check(f"{what}: {url} has no foafnaut",
                  has(lines, "typeof undefined") and has(lines, "in false") and has(lines, "call threw"),
                  "; ".join(lines[:3]))
        finally:
            e.close()

    # a web page's frame whose document the host gives as foafnaut://warp
    e = host.Engine(lib, W, H)
    try:
        page = b'<!doctype html><iframe src="https://frame.test/f.html"></iframe>' + PROBE[len(b"<!doctype html>"):]
        a = start(e, page, "https://example.test/")
        sid = a.get("session", 0)
        nav = (a.get("navigations") or [{}])[0]
        node = nav.get("nodeId")
        frame_doc = (WARP_SOURCE + FRAME_REPORT).encode()
        f = e.call(b"", {"op": "scriptSession", "action": "frame", "session": sid, "node": node,
                         "url": "foafnaut://warp", "bytesBase64": base64.b64encode(frame_doc).decode(),
                         "contentType": "text/html"}) if node is not None else {}
        t = turn(e, sid, 50)
        lines = logs_of(a, f, t)
        check("frame of a web page: a frame given foafnaut://warp has no foafnaut",
              node is not None and has(lines, "frame says undefined") and not has(lines, "frame says object"),
              "; ".join(x for x in lines if "frame" in x)[:200] or f"navigations {a.get('navigations')}")
    finally:
        e.close()

    # a frame inside a foafnaut:// page
    e = host.Engine(lib, W, H)
    try:
        srcdoc = FRAME_REPORT.replace('"', "&quot;").replace("'", "&#39;")
        page = (b'<!doctype html><iframe sandbox="allow-scripts" srcdoc="' + srcdoc.encode() + b'"></iframe>'
                + PROBE[len(b"<!doctype html>"):])
        a = start(e, page, "foafnaut://warp")
        t = turn(e, a.get("session", 0), 50)
        lines = logs_of(a, t)
        check("frame of ours: a sandboxed frame inside a foafnaut:// page has no foafnaut",
              has(lines, "frame says undefined") and not has(lines, "frame says object"),
              "; ".join(x for x in lines if "frame" in x)[:200])
    finally:
        e.close()

    # window.open from a web page
    e = host.Engine(lib, W, H)
    try:
        page = b"""<!doctype html><script>
var w = null; try { w = window.open('foafnaut://warp'); } catch (e) { console.log('open threw ' + e.name); }
var v = 'none'; try { v = w === null ? 'null' : typeof w.foafnaut; } catch (e) { v = 'threw ' + e.name; }
console.log('opened ' + v);
</script>"""
        a = start(e, page, "https://example.test/", allowPopups=True)
        lines = logs_of(a)
        check("window.open: a web page reaches no foafnaut through the window it opens",
              has(lines, "opened ") and not has(lines, "opened object"), "; ".join(lines[:3]))
    finally:
        e.close()

    # the built-in page: animates, then stops
    e = host.Engine(lib, W, H)
    try:
        b = e.call(b"", {"op": "builtinPage", "name": "warp"})
        src = (b.get("source") or "").encode()
        check("warp page: the engine serves foafnaut://warp", b.get("url") == "foafnaut://warp" and len(src) > 1000)
        a = start(e, src, "foafnaut://warp")
        sid = a.get("session", 0)
        moving = [turn(e, sid, 17) for _ in range(6)]
        check("warp page animates: frames asked and the warp changes while the motion is on",
              all(m.get("nextWake") is not None for m in moving) and sum(1 for m in moving if m.get("changed")) >= 3,
              f"changed {[m.get('changed') for m in moving]}, errors {logs_of(a)[:2]} {(a.get('errors') or [])[:2]}")
        key = {"op": "scriptSession", "action": "actions", "session": sid,
               "actions": [{"type": "key", "id": "k", "actions": [{"type": "keyDown", "value": " "},
                                                                 {"type": "keyUp", "value": " "}]}]}
        k = e.call(b"", key)
        after = [turn(e, sid, 17) for _ in range(2)]
        still = [turn(e, sid, 100) for _ in range(4)]
        check("warp page stops: after Space no frame is asked and no turn is changed",
              all(s.get("nextWake") is None and not s.get("changed") and (s.get("frames") or 0) == 0 for s in still),
              f"key error {k.get('error')}, after {[(s.get('changed'), s.get('nextWake')) for s in after]}, "
              f"still {[(s.get('changed'), s.get('nextWake'), s.get('frames')) for s in still]}")
    finally:
        e.close()


WARP_SOURCE = (ROOT / "labs/demos/foafnaut/builtin/warp.html").read_text()


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--lib", required=True)
    args = ap.parse_args()
    run(args.lib)
    passed = sum(results)
    print(f"{passed} pass, {len(results) - passed} fail (out of {len(results)})")
    return 0 if passed == len(results) else 1


if __name__ == "__main__":
    sys.exit(main())

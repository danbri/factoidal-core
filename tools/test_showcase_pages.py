#!/usr/bin/env python3
"""Each showcase page that the engine holds draws, with no script error (issue
https://github.com/danbri/factoidal-core/issues/1562, portfolio of what Foafnaut can do).

    python3 tools/test_showcase_pages.py --lib labs/demos/foafnaut/.build/web-render/engines/libweb-render.so [--png DIR]

For each name of `WebShowcase.names` (read from `labs/demos/foafnaut/WebShowcase.lean`), the test
asks the engine for the page (op `showcasePage`, as every host does), then runs it as the phone
view host does (`tools/ios/test_offline_page_draws.py`: `inspect`, the bundled fonts,
`scriptSession` start and presentation turns, a CPU render) at 402 x 874 CSS px, scale 1, for
1.5 s of page time. Checks for each page: the engine gives a source; no script error; the frame
is not one colour (more than MIN_SHARE of its pixels are not the most common colour). It also
checks that every `foafnaut://showcase/NAME` link of `pages/newtab.html` names a held page, and that
the engine refuses a name it does not hold.

A library with no `showcasePage` op (older than this test) fails the test: the pages are then not
held by that engine.
"""
import argparse
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LAB = ROOT / "labs/demos/foafnaut"
sys.path.insert(0, str(ROOT / "tools/ios"))
import test_offline_page_draws as host  # noqa: E402

MIN_SHARE = 0.02
SECONDS_MS = 1500


def held_names():
    text = (LAB / "WebShowcase.lean").read_text()
    names = re.findall(r'^\s*[\[ ]\("([a-z0-9-]+)", include_str "pages/', text, re.M)
    block = re.search(r'def names : List String := htmlPages\.map \(·\.1\) \+\+ \[([^\]]*)\]', text)
    if not names or block is None:
        raise SystemExit("cannot read the page names of WebShowcase.lean")
    return names + re.findall(r'"([a-z0-9-]+)"', block.group(1))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lib", required=True, help="the engine library (libweb-render.so)")
    ap.add_argument("--png", help="folder for the frames")
    ap.add_argument("--only", action="append", help="check only this page name (repeatable)")
    args = ap.parse_args()
    out = Path(args.png) if args.png else None
    if out is not None:
        out.mkdir(parents=True, exist_ok=True)
    names = held_names()

    links = re.findall(r'href="foafnaut://showcase/([^"]*)"', (LAB / "pages/newtab.html").read_text())
    host.check("the new tab page links showcase pages", len(links) >= 8, f"{len(links)} links")
    missing = [n for n in links if n not in names]
    host.check("every showcase link of the new tab page names a held page", not missing, ", ".join(missing))

    engine = host.Engine(args.lib, 402, 874)
    try:
        refused = engine.call(b"", {"op": "showcasePage", "url": "foafnaut://showcase/no-such-page"})
        host.check("the engine refuses a showcase name that it does not hold", "error" in refused, json.dumps(refused)[:160])
        sources = {}
        for name in names:
            if args.only and name not in args.only:
                continue
            url = "foafnaut://showcase/" + name
            reply = engine.call(b"", {"op": "showcasePage", "url": url})
            ok = isinstance(reply.get("source"), str) and reply.get("url") == url
            host.check(f"{name}: the engine gives the page", ok, reply.get("error") or "")
            if ok:
                sources[name] = reply["source"]
    finally:
        engine.close()

    for name, source in sources.items():
        url = "foafnaut://showcase/" + name
        logs, errors, share, _, error = host.run_page(
            args.lib, source.encode(), None, url, SECONDS_MS, scale=1,
            out=out / f"{name}.png" if out else None)
        host.check(f"{name}: no script error", not errors and not error, "; ".join(errors[:3]) or error or "")
        host.check(f"{name}: the frame is not one colour", share > MIN_SHARE,
                   f"{share * 100:.2f}% of pixels apart from the most common colour, minimum {MIN_SHARE * 100:.0f}%")
        if name == "xforms":
            # the XForms model's totals after the scripted steps (WebShowcase.xformsSteps):
            # 2 x 4.50 + 3 x 12.00 + 0 x 30.00 = 45, and shipping 0 from 40
            host.check("xforms: the engine's model recalculates the total", "45" in source and "not valid" in source,
                       "total 45 and the refused -1")
        if name == "books-xslt4":
            host.check("books-xslt4: the XSLT 4.0 stylesheet ran", "<html" in source.lower() and "<xsl:stylesheet" not in source and "XSLT 4" in source,
                       f"{len(source)} characters")

    passed = sum(host.results)
    print(f"{passed} pass, {len(host.results) - passed} fail (out of {len(host.results)})")
    return 0 if all(host.results) else 1


if __name__ == "__main__":
    sys.exit(main())

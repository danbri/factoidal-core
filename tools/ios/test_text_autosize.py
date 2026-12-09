#!/usr/bin/env python3
"""Text autosizing of a page with no viewport `meta` element on the iPhone, through the native
engine with the fonts that the app bundles (issue https://github.com/danbri/factoidal-core/issues/1568).

    python3 tools/ios/test_text_autosize.py --lib labs/demos/foafnaut/.build/web-render/engines/libweb-render.so
    python3 tools/ios/test_text_autosize.py --lib LIB --page pg11-images.html   # the real e-text

The view host's requests: `bundledFonts` and the font bytes (`test_offline_page_draws.Engine`), then
`selectedText` with `selection: "all"` on the frame of an iPhone 17 Pro (402 x 874 pt, scale 3,
zoom unit 300) with `platform: "ios"` and `boringMode: true`, as `document_runtime.layout_facts`
sends them. The text comes back one line for each line of the layout.

Checks (owner's measurements on the iPhone, 2026-12-09: comfortable at about 17 pt and 38
characters for each line, first readable at 15 pt and 46):
- a page with the CSS of the Project Gutenberg e-texts (body margins 10%) and no viewport `meta`:
  the median line of its long paragraph has 34 to 50 characters (before: about 110);
- the same page with `text-size-adjust: none`: more than 90 characters (not autosized);
- the same page with a viewport `meta` of `width=device-width`: the same as with Boring mode off
  (not autosized).
Exit 0 when every check passes.
"""
import argparse
import statistics
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from test_offline_page_draws import Engine  # noqa: E402

WORDS = "The reader turned the page and found more words waiting there. "
GUTENBERG_CSS = ("body{text-align:justify}@media screen{body{margin-left:10%;margin-right:10%}}"
                 "h2{font-size:175%;text-align:center}")


def page(extra="", head=""):
    return ("<!doctype html><html><head>" + head + "<style>" + GUTENBERG_CSS + extra +
            "</style></head><body><h2>CHAPTER ONE</h2><p>" + WORDS * 40 + "</p></body></html>")


def line_lengths(lib, source, boring=True, points=(402, 874), scale=3):
    width, height = points[0] * scale, points[1] * scale
    engine = Engine(lib, width, height)
    try:
        request = {"url": "https://example.test/book.html", "liberal": True, "zoomUnit": scale * 100,
                   "platform": "ios", "boringMode": boring}
        engine.bundled_fonts(source, request)
        answer = engine.call(source, dict(request, op="selectedText", selection="all", commands=[]))
    finally:
        engine.close()
    lines = [line.strip() for line in answer.get("text", "").split("\n")]
    return [len(line) for line in lines if len(line) > 0]


def body_median(lengths):
    # The paragraph's lines: all but the last of the long run (the heading is short).
    long = [n for n in lengths if n > 12]
    return statistics.median(long[:-1]) if len(long) > 2 else 0


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lib", required=True)
    parser.add_argument("--page", help="an HTML file to measure too (printed, not checked)")
    args = parser.parse_args()
    results = []

    def check(what, ok, detail):
        results.append(bool(ok))
        print(("PASS " if ok else "FAIL ") + what + f" ({detail})", flush=True)

    source = page().encode()
    autosized = body_median(line_lengths(args.lib, source))
    check("no viewport meta, Boring mode on: 34 to 50 characters for each line", 34 <= autosized <= 50,
          f"median {autosized}")
    none = body_median(line_lengths(args.lib, page("body{text-size-adjust:none}").encode()))
    check("text-size-adjust: none keeps the text of the 980 px layout", none > 90, f"median {none}")
    meta = page(head="<meta name=viewport content='width=device-width'>").encode()
    with_meta = body_median(line_lengths(args.lib, meta))
    boring_off = body_median(line_lengths(args.lib, meta, boring=False))
    check("a page with a viewport meta is not autosized", with_meta == boring_off,
          f"median {with_meta} on, {boring_off} with Boring mode off")
    if args.page:
        lengths = line_lengths(args.lib, Path(args.page).read_bytes())
        print(f"PAGE {args.page}: {len(lengths)} lines on the first screen, median {body_median(lengths)} characters")
    print(f"{sum(results)} pass, {len(results) - sum(results)} fail (out of {len(results)})")
    return 0 if all(results) else 1


if __name__ == "__main__":
    sys.exit(main())

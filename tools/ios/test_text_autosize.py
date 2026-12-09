#!/usr/bin/env python3
"""Text autosizing of a page with no viewport `meta` element on the iPhone, through the native
engine with the fonts that the app bundles (issue https://github.com/danbri/factoidal-core/issues/1568).

    python3 tools/ios/test_text_autosize.py --lib labs/demos/foafnaut/.build/web-render/engines/libweb-render.so
    python3 tools/ios/test_text_autosize.py --lib LIB --page pg11-images.html   # the real e-text

The view host's requests: `bundledFonts` and the font bytes (`test_offline_page_draws.Engine`), then
`findInPage` for a long passage on the frame of an iPhone 17 Pro (402 x 874 pt, scale 3,
zoom unit 300) with `platform: "ios"` and `boringMode: true`, as `document_runtime.layout_facts`
sends them. The match has one rectangle for each line it covers.

Checks (owner's measurements on the iPhone, 2026-12-09: comfortable at about 17 pt and 38
characters for each line, first readable at 15 pt and 46):
- a page with the CSS of the Project Gutenberg e-texts (body margins 10%) and no viewport `meta`:
  a line of its long paragraph has 34 to 50 characters (before: about 110);
- the same page with `text-size-adjust: none`: more than 90 characters (not autosized);
- the same page with a viewport `meta` of `width=device-width`: the same as with Boring mode off
  (not autosized).
Exit 0 when every check passes.
"""
import argparse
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


def chars_per_line(lib, source, query, boring=True, points=(402, 874), scale=3):
    """Characters for each line of the passage `query` (a soft-wrapped run of text): the match of
    `findInPage` has one rectangle for each line it covers; the widest is a full line."""
    width, height = points[0] * scale, points[1] * scale
    engine = Engine(lib, width, height)
    try:
        request = {"url": "https://example.test/book.html", "liberal": True, "zoomUnit": scale * 100,
                   "textScalePercent": scale * 100, "platform": "ios", "boringMode": boring}
        engine.bundled_fonts(source, request)
        answer = engine.call(source, dict(request, op="findInPage", find={"query": query}, commands=[]))
    finally:
        engine.close()
    widths = [r[2] for r in answer.get("rects", []) if r[2] > 0]
    if answer.get("count", 0) < 1 or len(widths) < 2:
        return 0
    return round(len(query) * max(widths) / sum(widths), 1)


PASSAGE = (WORDS * 12).strip()
ALICE = ("Alice was beginning to get very tired of sitting by her sister on the bank, and of having "
         "nothing to do: once or twice she had peeped into the book her sister was reading, but it had "
         "no pictures or conversations in it,")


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
    autosized = chars_per_line(args.lib, source, PASSAGE)
    check("no viewport meta, Boring mode on: 34 to 50 characters for each line", 34 <= autosized <= 50,
          f"{autosized}")
    none = chars_per_line(args.lib, page("body{text-size-adjust:none}").encode(), PASSAGE)
    check("text-size-adjust: none keeps the text of the 980 px layout", none > 90, f"{none}")
    meta = page(head="<meta name=viewport content='width=device-width'>").encode()
    with_meta = chars_per_line(args.lib, meta, PASSAGE)
    boring_off = chars_per_line(args.lib, meta, PASSAGE, boring=False)
    check("a page with a viewport meta is not autosized", with_meta == boring_off,
          f"{with_meta} on, {boring_off} with Boring mode off")
    if args.page:
        on = chars_per_line(args.lib, Path(args.page).read_bytes(), ALICE)
        off = chars_per_line(args.lib, Path(args.page).read_bytes(), ALICE, boring=False)
        print(f"PAGE {args.page}: first paragraph of chapter I, {on} characters for each line "
              f"(Boring mode off: {off})")
    print(f"{sum(results)} pass, {len(results) - sum(results)} fail (out of {len(results)})")
    return 0 if all(results) else 1


if __name__ == "__main__":
    sys.exit(main())

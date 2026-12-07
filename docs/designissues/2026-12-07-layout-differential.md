# Layout differential against WebKit and Chromium (issue 1473)

Issue: https://github.com/danbri/factoidal-core/issues/1473 (layout and usability round on iOS).
Owner, 2026-12-07, verbatim: "Layout engine is not yet fully conventional vs webkit et al, can we
make a round of differential tests and strive for near pixel perfect renders as a capability even
if we are able to do things differently?"; "Differential tests: you can use mobile safari in
emulator or on my phone, ideally"; "Remember our collection of realworld sites"; "Render with
different font sizes"; "First option in Settings should be: Boring mode: on. This will try to
replicate common/default browser experience especially webkit on ios, Tor/Firefox in deaktop."

Coordinator's reading, not the owner's words: near pixel perfect is a capability measured against
WebKit and Chromium on a page set; a difference that we choose is recorded as a choice, not
counted as a defect.

## 1. The tool

`tools/layout-diff.py` compares two capture directories (format: `tools/layout-diff/CAPTURE.md`):
per page and variant, the element boxes (the same script, `tools/layout-diff/boxes.js`, runs in
every renderer: `getBoundingClientRect` of each element) and the first screen's pixels. Producers:

- Chromium on Linux: `tools/layout-diff/chrome-capture.mjs` (Playwright's Chromium, every request
  answered from the page snapshot, fonts limited to `third_party/fonts` with the faces Foafnaut
  uses for the generic families).
- Mobile Safari on the Mac: `tools/ios/safari-capture.py` (simulator or the phone, WebDriver
  through `safaridriver`; the snapshots served from the Mac).
- Foafnaut: `tools/layout-diff/ours-capture.ts` (the native engine, as
  `tests/browser-wpt/reftest-render.ts` draws a page; boxes from `boxes.js` run on BubblePopJS),
  driven by `layout-diff.py run`.

Measures: box agreement (x, y, width and height within 4 CSS px), size agreement (width and
height within 4 CSS px, any position), pixel difference (share of pixels whose largest channel
differs by more than 32), the longest row of such pixels, and the real-page survey's layout
similarity (`realpages/visual.ts`). Each mismatch gets a class; an origin is a mismatch that is not
explained by another (a size difference whose children agree in size, a hidden or absent element
whose parent is not hidden or absent).

Page set: `tools/layout-diff/pages.json`: the 51 snapshots of the real-page corpus
(danbri/factoidal-builds `third_party/realpages`), the W3C home page and the W3C Japanese
accessibility page (snapshots of 2026-12-07, factoidal-builds branch
`wip/1473-layout-snapshots`), and four lab pages. Variants: phone 390x844 CSS px at scale 3 with
mobile emulation at text sizes 85, 100, 130 and 200 percent (text sizes on 12 pages), desktop
1280x800 at scale 1.

Text size. Chromium and Safari: `html{-webkit-text-size-adjust:N%}`, the property that Safari's
text size control sets on iOS; Chromium honours it with mobile emulation only. Foafnaut: its text
zoom, `textScalePercent` N*scale at `zoomUnit` scale*100.

## 2. Measurement traps found while building it

- Chromium lays out the content of a closed `details` element when a script reads its geometry
  (`content-visibility: hidden`), so those boxes are not 0x0 there; they are not drawn. `boxes.js`
  marks them (`closedDetails`) and the comparison leaves them out. Of the 4,249 elements of 11 pages
  that Chromium drew with a box and Foafnaut gave 0x0, 3,766 were such content (most of them
  MDN's sidebar).
- One BubblePopJS turn has a step budget: a walk of 4,000 elements in one turn stopped with
  "halted: step budget exhausted". The walk measures 150 elements in each task.
- A snapshot made behind the container's proxy recorded 127.0.0.1 as the server address;
  `replay.ts` resolves the name to it and the engine refuses a special-purpose address, so no
  style sheet loaded. `snapshot.mjs` keeps only public addresses and takes the DNS answer
  otherwise.

## 3. Defect classes (ranked by measured size), and what changed

See section 4 for the numbers before and after.

1. Viewport `meta` (phone). 25 of the 53 pages have `<meta name="viewport" content="width=1120">`
   (MediaWiki desktop skins) or no viewport `meta` (Gutenberg, Aozora, a W3C personal page).
   Mobile Safari and Chromium lay these out at 1120 or 980 CSS px and scale to the screen
   (WebKit `Source/WebCore/page/ViewportConfiguration.cpp`, `webpageParameters`: 980). Foafnaut
   laid every page out at 390. Change: `WebDocument.viewportRequest` (request field
   `viewportMeta: true`, sent by a phone host; the hook for the Boring mode setting).
   Not yet: `innerWidth` and `matchMedia` in page scripts still see the window width; the window
   hosts do not send the field yet.
2. Line height `normal`. This engine uses 1.2 em; Chromium and WebKit use the font's ascent,
   descent and line gap, each rounded to whole pixels (WebKit `FontMetrics::lineSpacing`). For
   Noto Sans that is 1.362 em: Hacker News's 13.33 px text has 18 px lines in Chromium and 16 px
   here, which is most of the vertical drift on text pages. Not changed in this round: the
   computed style does not tell `normal` from the number 1.2 (`lineHeightFactor`), and the change
   moves every line of every page and many `#guard`s.
3. Text widths. Leaf inline boxes differ by 1 to 8 px in width on most pages (same font file in
   both renderers): shaping, kerning or hinting. Not analysed in this round.
4. Table rows and row groups read 0x0 in `getBoundingClientRect` (the table layout makes boxes for
   cells only). Change: `WebDocument.readAnswer` op 17 gives a row or row group the union of the
   boxes of its subtree (CSS 2.1 §17.5).
5. Flow-relative border shorthands (`border-inline-start`, `border-block-end`, `border-block`,
   ...) drew nothing: the shorthand was kept whole and mapped to a physical side shorthand after
   the cascade, which nothing expands. W3C's table of contents rule and menu dividers. Change:
   `Style.declarationsOf` expands them to their flow-relative longhands (CSS Logical 1 §4.4).
6. The overlap the owner saw on the phone on https://www.w3.org/ja/mission/accessibility/ (menu
   items drawn over each other) does not occur on Linux with the snapshot of 2026-12-07, with or
   without page scripts, at 390 CSS px or 1280. The page's menu depends on `main.js`, which runs
   only when `matchMedia(link.media)` holds for the `advanced.css` media list, and on
   `[data-trigger=sub-nav][aria-expanded=false] + *`. On the phone the cause can be a style sheet
   that was not loaded while `main.js` ran (it sets each submenu's `style` to "" and they are
   positioned absolutely), for example the special-purpose address refusal of section 2 or a
   network failure. Next step: the Safari capture and our capture of the same snapshot on the phone.

## 4. Numbers

Filled in by the run of section 5.

## 5. How to run

```sh
node tools/layout-diff/chrome-capture.mjs --snapshots REALPAGES --out CAP-CHROME
python3 tools/layout-diff.py run --native-engine LIB --snapshots REALPAGES --out OUT --ref CAP-CHROME
# OUT/diff/summary.md
```

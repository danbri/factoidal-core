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
   Later the same day (section 6): the decision is `WebScripts.viewportMetaOn` (the request field,
   or an iOS host with Boring mode on, which the host passes as the facts `platform` and
   `boringMode`), and page scripts see the layout width (`innerWidth`, `matchMedia`).
2. Line height `normal` (https://github.com/danbri/factoidal-core/issues/1485). This engine uses 1.2 em; Chromium and WebKit use the font's ascent,
   descent and line gap, each rounded to whole pixels (WebKit `FontMetrics::lineSpacing`). For
   Noto Sans that is 1.362 em: Hacker News's 13.33 px text has 18 px lines in Chromium and 16 px
   here, which is most of the vertical drift on text pages. Changed later the same day: section 6.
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

Reference: Chromium 158.0.8127.88 (Playwright build), captures of 2026-12-07 with the closed-details
mark. Page set S: the 27 pages of the set with at most about 1,400 elements (`S` below), 69 page
and variant pairs. Before: the newest released Linux engine of `main` on 2026-12-07 (it has none of
the three changes; it was not built from 270d80e0 itself). After: branch `wip/1473-layout-diff`
commit 99a650235 (the three changes of section 3). Tolerance 4 CSS px; pixel threshold 32.

Means by variant, before then after:

- phone 390x844 at scale 3, text 100%: box agreement 12.8% then 23.7%; size agreement 45.1% then
  63.0%; pixel difference 21.0% then 14.5% (27 pages).
- desktop 1280x800: box 26.1% then 26.1%; size 62.0% then 63.0%; pixels 10.7% then 10.7%.
- phone, text 85%: size 57.4% then 66.7%; 130%: 51.2% then 57.6%; 200%: 32.4% then 32.3%
  (5 pages each). At 200% the size agreement is lowest on every page: the text-size defect class
  (line height, section 3 item 2, and text widths, item 3) grows with the text size.

The pixel difference of two pages went up (hub-osm-wiki 8.2% to 16.6%, hub-wikibooks-pancake 10.8%
to 18.4%) while their size agreement went up (34.5% to 69.3%, 29.5% to 80.7%): they are now laid
out at 1120 CSS px as in Chromium, and their first screens hold different content because the
vertical drift of section 3 item 2 is now larger in CSS px.

S = m-stub-enm, hub-se-frankenstein-1, w3c-maxf, nature-telemetry, infobomb,
hub-postgres-tutorial, w3c-home, w3c-ja-a11y, hub-rust-book, hub-ws-fr-dormeur,
hub-python-tutorial, m-stub, hub-gutenberg-fr-candide, hub-ws-zh-jingyesi, hn,
hub-wikibooks-pancake, hub-wikisource-raven, hub-wikiquote-lovelace, hub-ws-de-erlkoenig, wp-stub,
hub-osm-wiki, news-bbc, hub-gutenberg-11 and four lab pages. The other 30 corpus pages
(4,000 to 25,000 elements) take 2 to 8 minutes each on this engine at scale 3; their run was
stopped by a container restart and is not in these numbers.

| Page | Variant | Box agreement % before, after | Size agreement % before, after | Pixel diff % before, after |
|---|---|---|---|---|
| hn | desktop-t100 | 3.1, 3.5 | 60.8, 65.4 | 8.9, 8.9 |
| hn | phone-t100 | 3.2, 3.4 | 84.8, 92.9 | 17.9, 17.9 |
| hn | phone-t130 | 0.4, 0.4 | 72.3, 80.3 | 18.2, 18.2 |
| hn | phone-t200 | 0.0, 0.0 | 17.9, 17.9 | 24.2, 24.2 |
| hn | phone-t85 | 1.6, 1.6 | 73.2, 81.2 | 17.8, 17.8 |
| hub-gutenberg-11 | desktop-t100 | 0.0, 0.0 | 41.3, 41.3 | 11.9, 11.9 |
| hub-gutenberg-11 | phone-t100 | 0.0, 0.7 | 19.5, 56.2 | 25.6, 12.3 |
| hub-gutenberg-11 | phone-t130 | 0.0, 0.0 | 0.0, 23.5 | 23.6, 16.1 |
| hub-gutenberg-11 | phone-t200 | 0.0, 0.0 | 0.0, 1.5 | 26.8, 21.9 |
| hub-gutenberg-11 | phone-t85 | 0.0, 0.3 | 11.5, 49.0 | 30.8, 6.7 |
| hub-gutenberg-fr-candide | desktop-t100 | 0.1, 0.1 | 20.9, 24.7 | 6.1, 6.1 |
| hub-gutenberg-fr-candide | phone-t100 | 0.0, 0.9 | 7.8, 33.2 | 10.1, 8.9 |
| hub-osm-wiki | desktop-t100 | 1.0, 1.0 | 25.7, 29.1 | 2.8, 2.8 |
| hub-osm-wiki | phone-t100 | 1.1, 1.6 | 34.5, 69.3 | 8.2, 16.6 |
| hub-postgres-tutorial | desktop-t100 | 0.0, 0.0 | 58.4, 61.9 | 14.1, 14.1 |
| hub-postgres-tutorial | phone-t100 | 26.5, 27.2 | 62.6, 63.9 | 14.3, 14.3 |
| hub-python-tutorial | desktop-t100 | 2.6, 2.6 | 41.6, 41.6 | 18.0, 18.0 |
| hub-python-tutorial | phone-t100 | 8.8, 8.8 | 39.0, 39.0 | 15.6, 15.6 |
| hub-rust-book | desktop-t100 | 0.0, 0.0 | 2.3, 2.3 | 13.5, 13.5 |
| hub-rust-book | phone-t100 | 1.7, 1.7 | 17.2, 17.2 | 19.5, 19.5 |
| hub-se-frankenstein-1 | desktop-t100 | 91.7, 91.7 | 97.2, 97.2 | 5.8, 5.8 |
| hub-se-frankenstein-1 | phone-t100 | 16.7, 16.7 | 27.8, 27.8 | 9.8, 9.8 |
| hub-wikibooks-pancake | desktop-t100 | 0.2, 0.2 | 82.5, 82.5 | 10.7, 10.7 |
| hub-wikibooks-pancake | phone-t100 | 0.0, 0.2 | 29.5, 80.7 | 10.8, 18.4 |
| hub-wikiquote-lovelace | desktop-t100 | 45.5, 45.5 | 70.4, 70.4 | 11.8, 11.8 |
| hub-wikiquote-lovelace | phone-t100 | 0.0, 64.1 | 40.7, 74.7 | 35.1, 19.2 |
| hub-wikisource-raven | desktop-t100 | 55.2, 55.7 | 88.3, 88.9 | 10.5, 10.5 |
| hub-wikisource-raven | phone-t100 | 0.0, 61.7 | 40.2, 86.7 | 10.8, 4.9 |
| hub-ws-de-erlkoenig | desktop-t100 | 35.2, 36.9 | 75.9, 79.4 | 61.8, 61.8 |
| hub-ws-de-erlkoenig | phone-t100 | 0.0, 40.7 | 33.3, 75.4 | 67.7, 58.5 |
| hub-ws-fr-dormeur | desktop-t100 | 60.8, 60.8 | 75.3, 75.9 | 5.3, 5.3 |
| hub-ws-fr-dormeur | phone-t100 | 0.0, 36.8 | 25.4, 59.1 | 41.6, 5.0 |
| hub-ws-zh-jingyesi | desktop-t100 | 18.4, 18.4 | 85.4, 87.6 | 5.1, 5.1 |
| hub-ws-zh-jingyesi | phone-t100 | 0.0, 11.8 | 31.0, 77.5 | 8.7, 4.5 |
| infobomb | desktop-t100 | 91.7, 91.7 | 94.5, 94.5 | 3.4, 3.4 |
| infobomb | phone-t100 | 6.4, 6.4 | 90.9, 90.9 | 8.4, 8.4 |
| lab-search | desktop-t100 | 3.5, 3.5 | 55.9, 62.2 | 5.8, 5.8 |
| lab-search | phone-t100 | 0.8, 0.8 | 0.8, 0.8 | 13.1, 13.1 |
| lab-showcase-lettering | desktop-t100 | 84.4, 84.4 | 89.6, 89.6 | 1.6, 1.6 |
| lab-showcase-lettering | phone-t100 | 70.1, 92.2 | 71.4, 93.5 | 26.9, 3.1 |
| lab-status | desktop-t100 | 54.9, 54.9 | 78.4, 78.4 | 7.2, 7.2 |
| lab-status | phone-t100 | 96.1, 100.0 | 96.1, 100.0 | 12.9, 7.4 |
| lab-svg-gallery | desktop-t100 | 100.0, 100.0 | 100.0, 100.0 | 0.2, 0.2 |
| lab-svg-gallery | phone-t100 | 72.2, 100.0 | 72.2, 100.0 | 48.1, 0.6 |
| m-stub | desktop-t100 | 25.3, 25.3 | 73.6, 73.6 | 12.2, 12.2 |
| m-stub | phone-t100 | 10.4, 10.4 | 78.1, 78.5 | 20.6, 20.6 |
| m-stub | phone-t130 | 10.7, 10.7 | 75.9, 76.3 | 21.5, 21.5 |
| m-stub | phone-t200 | 9.8, 9.8 | 69.9, 69.9 | 20.8, 20.8 |
| m-stub | phone-t85 | 10.8, 10.8 | 75.5, 76.0 | 20.4, 20.4 |
| m-stub-enm | desktop-t100 | 0.0, 0.0 | 0.0, 0.0 | 16.0, 16.0 |
| m-stub-enm | phone-t100 | 0.0, 0.0 | 0.0, 0.0 | 19.5, 9.7 |
| nature-telemetry | desktop-t100 | 4.2, 4.2 | 44.4, 44.4 | 10.6, 10.6 |
| nature-telemetry | phone-t100 | 2.8, 2.8 | 40.3, 40.3 | 31.0, 31.0 |
| news-bbc | desktop-t100 | 0.4, 0.4 | 76.5, 76.5 | 7.8, 7.8 |
| news-bbc | phone-t100 | 1.6, 1.6 | 68.2, 68.2 | 23.5, 23.5 |
| w3c-home | desktop-t100 | 1.5, 1.5 | 45.5, 45.5 | 9.5, 9.6 |
| w3c-home | phone-t100 | 8.9, 8.9 | 51.7, 52.8 | 21.1, 21.1 |
| w3c-home | phone-t130 | 8.9, 8.9 | 48.3, 48.3 | 19.1, 19.1 |
| w3c-home | phone-t200 | 7.8, 7.8 | 33.0, 31.8 | 17.2, 17.2 |
| w3c-home | phone-t85 | 8.9, 8.9 | 55.6, 55.6 | 20.6, 20.6 |
| w3c-ja-a11y | desktop-t100 | 3.9, 3.4 | 64.6, 64.6 | 5.4, 5.2 |
| w3c-ja-a11y | phone-t100 | 18.6, 18.6 | 66.5, 66.0 | 9.6, 9.5 |
| w3c-ja-a11y | phone-t130 | 12.8, 12.8 | 59.6, 59.6 | 8.2, 8.1 |
| w3c-ja-a11y | phone-t200 | 8.5, 8.5 | 41.0, 40.4 | 10.0, 10.0 |
| w3c-ja-a11y | phone-t85 | 14.9, 14.9 | 71.3, 71.8 | 8.0, 7.9 |
| w3c-maxf | desktop-t100 | 0.0, 0.0 | 50.7, 50.7 | 11.2, 11.2 |
| w3c-maxf | phone-t100 | 0.0, 0.0 | 43.7, 83.1 | 15.3, 5.5 |
| wp-stub | desktop-t100 | 19.9, 19.9 | 72.9, 73.2 | 10.5, 10.5 |
| wp-stub | phone-t100 | 0.0, 20.9 | 43.4, 74.6 | 22.6, 13.6 |

Other classes seen in the data, not changed: a table row with a height and no cells (Hacker News
spacer rows) gets no height here; `hr` (a box with borders and no content) and block elements
inside an inline `a` read 0x0 in `getBoundingClientRect`.

## 5. How to run

```sh
node tools/layout-diff/chrome-capture.mjs --snapshots REALPAGES --out CAP-CHROME
python3 tools/layout-diff.py run --native-engine LIB --snapshots REALPAGES --out OUT --ref CAP-CHROME
# OUT/diff/summary.md
```

## 6. Line height `normal`, Boring mode and the script viewport (later, 2026-12-07)

Line height `normal` (https://github.com/danbri/factoidal-core/issues/1485): `Computed.lineHeightNormal`
marks the keyword; `Layout.FontProfile.normalLineHeight` gives its used value, the `hhea` ascent,
descent and line gap of the first available font, each scaled and rounded to whole px, then added
(WebKit `FontMetrics::lineSpacing`, Chromium `SimpleFontData`). Rule followed: the first available
font only. Chromium and WebKit also let a fallback font used on a line enlarge it; here fallback runs
are shaped in the primary font's metrics, so they do not. `USE_TYPO_METRICS` (OS/2) is not read: for
every vendored font the `hhea` and typo values are equal where the bit is set (Noto Sans) and `hhea`
is used where it is clear (Liberation). Bitmap and test profiles keep 1.2 em.

Viewport `meta` on iOS: `WebScripts.viewportMetaOn` holds for `viewportMeta: true` or for
`platform: "ios"` with `boringMode: true`; the iOS host sends the two facts on frame requests and in
the `layout` of script starts. Page scripts see the layout width (`WebScripts.pageViewport`, at start
and resize): `innerWidth` on Gutenberg 11 at phone width is 980 and on the Wikisource and Wikipedia
stubs 1120, as in Chromium (it was 390).

Numbers. Reference: the Chromium captures of section 4 (`cap-chrome2`). Before: the "after" run of
section 4 (99a650235). After: branch `wip/1485-line-height` commit 3a7a5def2. Page set S (27 pages).

- phone 390x844, text 100% (27 pages): box agreement 23.7% then 29.0%; size agreement 63.0% then
  68.1%; pixel difference 14.5% then 14.1%.
- phone, text 200% (5 pages): box 5.2% then 5.2%; size 32.3% then 32.6%; pixels 18.8% then 18.8%.
- desktop 1280x800 (27 pages): box 26.1% then 27.8%; size 63.0% then 62.8%; pixels 10.7% then 10.6%.

Examples: Hacker News phone box agreement 3.4% then 10.3%; Gutenberg 11 phone size agreement 56.2%
then 98.0%. Text widths (section 3 item 3) remain the main cause of disagreement at 200%.

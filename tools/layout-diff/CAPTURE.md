# Layout differential: capture format and how to run it

Issue: https://github.com/danbri/factoidal-core/issues/1473 (layout against WebKit and Chrome).
Owner, 2026-12-07: "Layout engine is not yet fully conventional vs webkit et al, can we make a round
of differential tests and strive for near pixel perfect renders as a capability even if we are able
to do things differently?" and "Differential tests: you can use mobile safari in emulator or on my
phone, ideally". Mobile Safari is the reference for the phone; Chromium is the second reference,
which runs on Linux.

## Capture format

A capture directory holds `<page>/<variant>/screenshot.png` and `<page>/<variant>/boxes.json`.

- `screenshot.png`: the first screen of the page in device pixels (CSS px times `scale`).
- `boxes.json`: `renderer`, `page`, `url`, `variant`, `viewport` {width, height} in CSS px,
  `scale`, `text` (percent), `textMethod`, then the value of `boxes.js`: `scrollWidth`,
  `scrollHeight`, `innerWidth`, `innerHeight`, and `elements`, one for each element outside
  `head` (not `script`, `style`, `link`, `meta`, `template`, `noscript`): `path` (element names
  from the root with the index among siblings of the same name), `tag`, `id`, `cls`, `x`, `y`,
  `w`, `h` (getBoundingClientRect plus the scroll offset, CSS px), `display`, `visibility`,
  `position`. `error` when a producer could not read boxes.

The same `boxes.js` runs in every renderer, so each renderer measures boxes by the same rule.

## Producers

| Renderer | Command | Where |
|---|---|---|
| Chromium (Playwright's build) | `node tools/layout-diff/chrome-capture.mjs --snapshots REALPAGES --out CAP-CHROME` | Linux |
| Mobile Safari | `python3 tools/ios/safari-capture.py --snapshots REALPAGES --out CAP-SAFARI [--target device --udid UDID]` | Mac |
| Foafnaut (native engine) | `tools/layout-diff.py run --native-engine LIB --snapshots REALPAGES --out OUT [--ref CAP]` | Linux or Mac |

`REALPAGES` is `third_party/realpages` of danbri/factoidal-builds, which holds the snapshot ZIPs of
the real-page survey. The page set, with the SHA-256 of each ZIP, is `pages.json`; two W3C pages
(`w3c-home`, `w3c-ja-a11y`) were snapshotted on 2026-12-07 with `snapshot.mjs` and are not yet in
factoidal-builds `main`: they are on its branch `wip/1473-layout-snapshots`. Every request is answered from the snapshot; nothing goes to the network.

Variants: `phone-tN` is 390x844 CSS px at scale 3, mobile emulation, text size N percent;
`desktop-t100` is 1280x800 at scale 1. Text size: Chromium and Safari get
`html{-webkit-text-size-adjust:N%}` (Safari's text size control sets the same property; Chromium
honours it only with mobile emulation); Foafnaut gets `textScalePercent` N*scale at `zoomUnit`
scale*100 (its text zoom). Safari's variants are `safari-tN` at the viewport that Safari reports;
`layout-diff.py run --ref CAP-SAFARI` draws Foafnaut at that viewport.

## Compare

`python3 tools/layout-diff.py compare --ref CAP-REF --ours CAP-OURS --out DIFF` writes
`DIFF/summary.md`, `DIFF/summary.json` and one JSON for each (page, variant): box agreement (share
of the elements that the reference draws whose box in ours is within 4 CSS px on x, y, width and
height), the first mismatches by class, the top mismatching elements, pixel difference (share of
pixels whose largest channel differs by more than 32) with the longest row, and the real-page
survey's layout similarity (`realpages/visual.ts`). Tests: `python3 tools/layout-diff/test_layout_diff.py`.

## Mac commands (Mobile Safari)

```sh
cd ~/working/factoidal-core && git fetch origin wip/1473-layout-diff && git checkout FETCHED_COMMIT
git clone --depth 1 --filter=blob:none --sparse -b wip/1473-layout-snapshots \
  https://github.com/danbri/factoidal-builds /tmp/fb && (cd /tmp/fb && git sparse-checkout set third_party/realpages)
python3 tools/ios/safari-capture.py --snapshots /tmp/fb/third_party/realpages --out /tmp/cap-safari
python3 tools/ios/safari-capture.py --snapshots /tmp/fb/third_party/realpages --out /tmp/cap-safari-phone \
  --target device --udid 00008150-001438911443401C
```

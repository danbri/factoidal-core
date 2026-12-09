# Showcase pages: held by the engine, `foafnaut://showcase/NAME`

Issue: https://github.com/danbri/factoidal-core/issues/1562 (portfolio of what Foafnaut can do).

Owner, 2026-12-09, verbatim: "However a new priority: I need to prepare a portfolio of what it
*can* do." "The most visually compelling so far is the animated foaf intro but that is currently
suppreessed. Can we link to it from the start tab at least?" "Also what else can we show eg
mathml, xforms, svg, xslt4, d3 style visual dashboard of our test tesults?"

## How it works

- The new tab page (`labs/demos/foafnaut/pages/newtab.html`, the start page on the phones) starts
  with a Showcase card. Its first link is the intro, `foafnaut://app/first`; the other links are
  `foafnaut://showcase/NAME`.
- `WebRoute.builtinPages` has the page `showcase`, with an argument. `foafnaut://showcase` with no
  argument is the index page `showcase`.
- The engine holds the pages: `labs/demos/foafnaut/WebShowcase.lean` reads each with `include_str`.
  The engine op `showcasePage` (`WebDocument.lean`) answers `{url, page, source}`, or `{url, error}`
  for a name that it does not hold. A host calls the op for the page `showcase` and shows the
  source as it shows any built-in page: `tools/ios/view-host/src/browser_host.rs` (iOS and Android),
  `labs/demos/foafnaut/native-desktop/src/main.rs` (desktop), `run_html.ts` (Deno host).
- One page is made by the engine when a host asks for it: `books-xslt4` (the XML page and its
  XSLT 4.0 stylesheet, run by `WebXslt.transform`).
- An `xforms` page (`pages/showcase-xforms.xml` run by `L4Factoidal.XForms.Model`: initialisation,
  then three scripted value changes; the page shows the view model after each step) is built and
  checked on branch `wip/1562-xforms`. It is not on main: with it `libweb-render.so` (Linux,
  local `--native` build) measured 89,208,216 B, without it 88,678,400 B (+529,816 B), and the
  ceiling of `tools/binary-budget.json` was then 88,429,356 B (issue
  https://github.com/danbri/factoidal-core/issues/551). A budget raise is a reviewed decision.
- Size of the landing (Linux, local `--native` build): main 3a9b9197 measured 88,587,608 B; the same
  with the showcase and no XForms, 88,678,400 B (+90,792 B). After main raised the budget, the
  landing commit measured 89,003,800 B, +0.63% against the new baseline.
- A relative `href` or `src` of a held page goes to the held page of that name, else to the
  published pages folder (`WebShowcase.demoPages`). A relative link on a `foafnaut:` page has no
  base to resolve against (`WebRoute.relative_resolves_against_base`).
- The test results dashboard (`pages/showcase-dashboard.html`) has its data in the page. Make it
  again with `tools/showcase-dashboard-snapshot.py` (inputs: `runs.csv` and one run's `meta.json`
  from branch `wpt-scores` of danbri/factoidal-builds; command in the script's header).

## Why the engine holds the pages, and not a folder in each app

The brief proposed a folder in the iOS and Android apps, as for the offline page (Particle Rex).
Pages in the engine give the same pages on every platform, desktop included, with no file list in
three build scripts and no host code that reads files. Cost: the engine library grows by the size
of the pages (+90,792 B of `libweb-render.so` on Linux, measured). Particle Rex stays a folder of the apps (fonts and a game).

## Check

`python3 tools/test_showcase_pages.py --lib PATH/libweb-render.so [--png DIR]`: for each held
page, the engine gives the source, the page runs as the phone view host runs it, no script error,
and the frame is not one colour. A page is added to `WebShowcase.htmlPages` only when it passes.

## Known limits (2026-12-09)

- MathML: no page. The engine draws MathML elements as plain inline text (no fractions, roots,
  scripts or stretchy operators). Tracking: https://github.com/danbri/factoidal-core/issues/439
  (layout: scroll containers, paint order, grid and MathML).
- XForms: the browser has no XForms page path, and the scripted-steps page waits for the size
  decision above.
- `raymarch.html` and `shader-gallery.html` are not held: they need WebGL or WebGPU, which the CPU
  check cannot show.
- A held page's links to pages that are not held (for example the demo index) need the network.

# Foafnaut portfolio: pages of the project site, linked from the new tab page

Issue: https://github.com/danbri/factoidal-core/issues/1562 (portfolio of what Foafnaut can do).

Owner, 2026-12-09, verbatim: "However a new priority: I need to prepare a portfolio of what it
*can* do." "these pages need to be a normal site on github Pages, so we can review from other
browsers easily too. Linked from our hub or part of it?" "in general we shouldn't be snapshotting
docs from the foafnaut dev site and bundling in the app" "except easter egg and polished design
like the foaflet faces animation".

## How it works

- The portfolio pages are files of `labs/demos/foafnaut/pages/`. GitHub Pages serves that folder
  at https://danbri.github.io/factoidal/web/hub/foafnaut/pages/ (`docs/.eleventy.js`). The index
  for any browser is `portfolio.html`; the Hub index links it.
- The new tab page (`pages/newtab.html`, the start page on the phones) starts with a Showcase card.
  Its first link is the intro, `foafnaut://app/first`: the FOAF faces animation, which the phone
  apps bundle (allowed by the owner's exception). The other links are relative names that Lean
  points at the published folder (`WebShell.newTabDemoFiles`, `desktopNewTabSource`; a `#guard`
  checks that no relative link is left). They need the network.
- The test results dashboard (`pages/showcase-dashboard.html`) draws its charts by page script
  from a data snapshot in the page. Make it again with `tools/showcase-dashboard-snapshot.py`
  (inputs: `runs.csv` and one run's `meta.json` from branch `wpt-scores` of
  danbri/factoidal-builds).

## Correction of 2026-12-09

Commit cc79def5 put copies of the pages inside the engine (`include_str`, address
`foafnaut://showcase/NAME`) so that the phones showed them with no network, as the work brief asked.
The owner ruled against copies of the site in the app (quotes above). The engine copies, the route
and the host branches were removed; the pages stay on the site. The XForms page that the engine made
from its XForms 1.1 model (branch `wip/1562-xforms`) is not used: it needs an XForms page path.

## Known limits (2026-12-09)

- MathML: no demo. The engine draws MathML as plain inline text (no fractions, roots or scripts).
  Tracking: https://github.com/danbri/factoidal-core/issues/439.
- XForms: no page path yet.
- XSLT 4: other browsers run XSLT 1.0 only; `books-xslt1.xml` is the comparison page.
- `raymarch.html` and `shader-gallery.html` need WebGPU or WebGL.

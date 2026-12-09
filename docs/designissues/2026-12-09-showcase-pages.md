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

## Glyph warp and the privileged page API (proposal, 2026-12-09)

Owner, 2026-12-09, verbatim: "imaging a point flying around a page and all the letter forms in each
char of each word are pulled towards it like a black hole...?"; "the APIs that support warp demo
should be exposed to code (even JS code) that is authorized to have god powers. How we handle
authorization there is unclear but obviously not to be exposed to arbitrary web pages. Perhaps only
content in foafnaut:// pages at top level (not included in frames or added via script?)".

- Engine: `labs/demos/foafnaut/WebGlyphWarp.lean`, render request field `glyphWarp {x, y, strength,
  radius}`. The outline points of each glyph of HTML text move towards the point in page
  coordinates and are mapped back into the glyph's frame (its transform and style stay). Layout,
  links and selection do not change. CPU path only so far; the compositor layers path draws from
  `laid.scene` and does not have it yet. Branch `wip/1562-glyph-warp`.
- Authorization (built, 2026-12-09; owner, 2026-12-09: "yes" to landing the warp as a
  `foafnaut://warp` page with the `foafnaut.glyphWarp` API, only for `foafnaut://` pages): a page
  script gets the global `foafnaut` only when its session is privileged. Lean decides it once, at
  the start of the session of the top-level document: `WebScripts.startLimits` sets
  `Page.Limits.privileged` to `WebApi.browserPage url` (exact prefix `foafnaut://`, case-sensitive),
  and the session's `WebApi.State.privileged` takes it. Every frame's limits come from
  `WebScripts.frameLimits`, which sets it to false. The prelude defines the global at the page's
  `start` only when `web_api` op 230 answers "1" to the query; elsewhere
  `typeof foafnaut === "undefined"` and `'foafnaut' in window` is false. Op 230 refuses every
  write in a session that is not privileged, and stores nothing.
- Open risk: authority belongs to the page's script realm, so a script that such a page adds to
  itself has it too, and a same-origin frame of a `foafnaut://` page runs in its realm. The defence
  is that `foafnaut://` pages insert no unescaped outside markup (feed items, bookmark titles,
  search words are escaped), and `foafnaut://warp` has no frame and reads nothing of its address.
  Register of open risks: `skills/lean-risk-flags`.
- API: `foafnaut.glyphWarp({x, y, radius, strength, swirl, waves, waveAmp, waveSpeed, noiseAmp,
  noiseScale, noiseSpeed, t, mode, spread, spin, hue, weight})` and `foafnaut.glyphWarp(null)`, on
  the page's own document. Lean stores the warp as JSON text of at most 4096 bytes
  (`WebApi.privilegedOp`); the render reads it from the page's session (`WebDocument.withPageWarp`)
  when the request has no `glyphWarp` field. A turn that changes the warp is a changed turn
  (`WebScripts.Before.glyphWarp`), so the host draws a new frame; a turn that does not change it
  is not.
- Frames: a warped frame is a plain frame. The composite layers path draws from the layout's
  scene, so `compositeAsked` is false while a warp is set and the fallback reason is `glyph-warp`.
  When the page stops its motion it asks for no animation frame and its warp stays: the host draws
  nothing until the person acts.
- Page: `foafnaut://warp` (`WebRoute.builtinPages`), source
  `labs/demos/foafnaut/builtin/warp.html`, served by the engine's op `builtinPage` to the desktop
  host (`native-desktop`), the iOS and Android view host and the Deno host. Controls: Pull, Swirl,
  Waves, Noise, Contours, Segments, and "Motion: on/off" (also the Space key). Text in Latin,
  Arabic and Japanese. The pointer leads the point; with no pointer the point follows a path.

### Invariants of https://github.com/danbri/factoidal/issues/1120 and their checks

The surface is a page interface with more authority than a web page has. Rows of section 3 of
`docs/designissues/2026-10-28-feature-combination-safety.md` that it touches: I8 (an action has the
authority of its caller, never more: here, a script has the authority of its own document) and I7
(browser reach: a web origin reaches nothing through a frame or a window reference).

| Invariant | Check |
|---|---|
| A web page cannot call it. | Theorem `WebScripts.startLimits_privileged`: a privileged start has a `foafnaut://` address. Theorems `WebApi.privilegedOp_keeps` and `privilegedOp_refused`: an unprivileged session stores no warp, and every write is refused with -10. `#guard`s of `WebApi.browserPage` (look-alike addresses). Test `tools/glyph-warp/test_privileged_api.py`, cases "web page", "look-alike path", "look-alike case", "about:blank". |
| A web page cannot frame `foafnaut://warp` and reach it. | Theorem `WebScripts.frameLimits_unprivileged`: every frame session is unprivileged. Test case "frame of a web page": the host gives a web page's frame the warp source at `foafnaut://warp`; the frame's script sees no `foafnaut`. Test case "frame of ours": a sandboxed frame inside a `foafnaut://` page sees none. |
| A web page cannot navigate a `foafnaut://` page to script it. | A link or `location` change to `foafnaut://warp` replaces the web page's document and its session: the new session runs only the engine's own source. `window.open` makes an auxiliary navigable whose session has frame limits (unprivileged). Test case "window.open": the opener reaches no `foafnaut` through the window. `foafnaut://warp` takes no argument (`WebRoute.builtin` refuses one), and its script reads no address, opener, parent or message (`#guard`s in `WebGlyphWarp.lean`). |
| The page does not keep the frame loop busy when nothing moves. | Test cases "warp page animates" and "warp page stops": after Space, no turn asks for a frame and no turn is changed. |

# Foafnaut portfolio: an ordered set of demos, each with one claim and its evidence

Issue: https://github.com/danbri/factoidal-core/issues/1570 (portfolio, second design).
Infrastructure: https://github.com/danbri/factoidal-core/issues/1562 (showcase card on the new tab
page, pages on the project site, test results dashboard); record
`docs/designissues/2026-12-09-showcase-pages.md`.

Owner, 2026-12-09, verbatim: "This \"portfolio\" is weak. You have just taken the existing bunch of
crappy part broken disparate demos we had a list of. I want a fresh new PERSUASIVE and genuinely
portfolio-flavoured set of demos that build up from showing basic WPT competence to showing that we
are the real deal and have interesting new capabilities". Earlier the same day: "I need to prepare
a portfolio of what it *can* do."

Status: proposal of a Claude session, for the owner to change. The order and the demo list are the
session's reading of issue 1570, not owner decisions.

## 1. Rules for every demo

Rules 2, 3 and 4 below are replaced by the owner's rulings of 2026-12-09 in section 8: the pages
show things working and carry no measured figures; the measurements are in section 7 and in the
issue.

1. It is new and made for the portfolio. It does not reuse an old demo page; it can reuse code and
   data from the tree.
2. It makes one claim in one sentence, at the top of the page.
3. The page shows the evidence for the claim: a measured number with its date, engine commit and
   source (the run id or the tool), a picture compare against Chrome, a frame time on a named phone,
   or a named theorem with a link to its source line. A number on a page is written by a tool from
   its source data (section 4), not typed by hand.
4. A known limit is written on the page with its issue URL. A demo that is part broken is not listed.
5. Before a demo is listed: it is drawn by the engine on Linux (picture not blank, no script error,
   evidence values computed). Before a phone platform is listed for it: it is drawn on that phone.
6. Pages are files of the project site (`labs/demos/foafnaut/pages/portfolio/`, served at
   https://danbri.github.io/factoidal/web/hub/foafnaut/pages/portfolio/), so other browsers can show
   them for comparison. No copies in the apps (owner, 2026-12-09, record of issue 1562).
7. One style sheet (`portfolio/portfolio.css`) for the set: one column, system font stack, body
   text 17 px or more with `<meta name="viewport" content="width=device-width">`, so the text is
   readable on a phone at the default text size (issue
   https://github.com/danbri/factoidal-core/issues/1568, text size). No web fonts, no script for
   layout. Each page links the previous page, the next page and the evidence page.
8. Text on the pages says "the browser" or "the built-in engine"; it names Lean only where the
   language matters (theorems). No slogans.

## 2. The demos, in order

Each entry: claim (draft wording), evidence, platforms, what exists in the tree, risk. "Desktop" is
the macOS and Linux desktop browser; "phones" is the iPhone app and the Android app (moto g06).

### Part 1. Standards competence

**1.1 The score.** Claim: "On the full Web Platform Tests, this browser passes N of M subtests
(P%), measured on DATE at engine commit C." Evidence: the newest valid full run of `runs.csv`
(branch `wpt-scores` of danbri/factoidal-builds), with and without `encoding/` (skill `wpt-runs`);
the trend of all valid full runs drawn as an SVG line chart by the engine; the table of the largest
directories with their share. Values on 2026-12-09: run `20261209T1010Z-wpt-linux-x86_64-gh48256735874a1`,
2,115,781 pass of 2,279,476 (92.82%; 85.51% without `encoding/`), engine `35406141`. Platforms:
desktop, phones. Exists: `pages/showcase-dashboard.html`, `tools/showcase-dashboard-snapshot.py`
(issue 1562). New: a page that is static SVG made by the tool (no page script), so the chart is
the same in every browser. Risk: low.

**1.2 CSS layout as Chrome lays it out.** Claim: "Grid, flexbox and table layouts on this page are
placed within 4 CSS px of Chrome for K of N boxes." Evidence: `tools/layout-diff.py` (box agreement
and pixel share, Chromium captured by `tools/layout-diff/chrome-capture.mjs`, ours by
`ours-capture.ts`) on the page itself, at desktop and phone widths; the difference picture beside
the two pictures; the WPT share of `css/css-grid`, `css/css-flexbox`, `css/css-tables` from the
run's result file. Platforms: desktop, phones. Exists: layout-diff (issue
https://github.com/danbri/factoidal-core/issues/1473). Risk: medium. Where a layout differs, the
page keeps only cases that agree and the difference goes to an issue; the claim gives the measured
count.

**1.3 Text in many writing systems.** Claim: "Arabic, Hebrew, Devanagari, Thai, Chinese, Japanese
and emoji are shaped and ordered as in Chrome." Evidence: layout-diff pixel share against Chrome;
the bidirectional-text theorems of the claims register (`bidi-visual-order-permutation`,
`bidi-isolated-pieces-blocks`, `dir-auto-form-control-value`, `foundation/claims.toml`) with links;
WPT `css/css-text` and `i18n` shares. Platforms: desktop, phones. Exists: `L4Factoidal/Unicode`,
HarfBuzz differential (skill `i18n-layout-testing`), the vendored OFL fonts. Risk: medium (font
fallback on phones).

**1.4 SVG.** Claim: "This browser draws N of 496 files of the W3C SVG Tiny 1.2 suite within the
suite's pixel tolerance." Evidence: `tests/browser-wpt/svg-tiny-pixels.py` result (admitted and
pixel counts together, as CLAUDE.md asks), WPT `svg/` share (79.3% on 2026-12-09), and one new
drawing (gradients, paths, text on a path, transforms) with its Chrome compare. Platforms:
desktop, phones. Exists: SVG in `labs/demos/foafnaut/SVG*.lean`. Risk: low.

**1.5 Forms that work.** Claim: "Text fields, checkboxes, selects, constraint validation and form
submission behave as the HTML standard says." Evidence: a working form (validation messages, a
submit that shows the encoded form data set) and the WPT `html/semantics/forms` share; theorem
`text-control-backspace-logical` (`L4Factoidal.DOM.Editing.textEdit_delete_caret`). Platforms:
desktop, phones (virtual keyboard). Exists: forms work of 2026-12-08 and 2026-12-09 (issue
https://github.com/danbri/factoidal-core/issues/1546). Risk: medium; only behaviour that passes on
the phones is shown.

### Part 2. The real web on phones

**2.1 A long text, readable.** Claim: "A full book (Alice's Adventures in Wonderland, Project
Gutenberg) opens at a readable size and scrolls at F frames per second on an iPhone 17 Pro and a
moto g06." Evidence: frame time and memory from the phone frame records, with phone, build commit
and date. Exists: text size work (issue 1568), phone frame records (`skills/foafnaut-ios`,
`skills/foafnaut-android`). Risk: high for this session: no phone is attached to it. The page is
listed only after a phone run.

**2.2 Everyday pages.** Claim: "These K everyday pages load and are usable; their layout matches
Chrome with similarity S." Evidence: the realpages survey (skill `realpages-survey`): verdict,
first frame, memory, layout similarity against Chrome, per page, with run id. Platforms: desktop;
phones after a phone run. Risk: medium; pages are chosen from those the survey marks usable, not
by hand.

**2.3 Canvas game and sound.** Claim: "A canvas game (Particle Rex) runs at F frames per second and
Web Audio plays sound, with our own JavaScript engine." Evidence: timer turn times from
`--perf-summary` on the Linux rig and on the phone; WPT `webaudio/` share (65.5%). Exists:
`particle-rex.html`, `tone.html`, `jukebox.html`, WebAudio in Lean. Risk: medium (phone sound rule:
the page needs a tap first; that is the autoplay rule, stated on the page).

### Part 3. What no other browser has

**3a. The browser explains its own layout.** Claim: "For any element, the browser shows which CSS
rule set each property and which layout rule placed the box, and names the theorem that covers the
rule where one exists." Evidence: the live view itself on a sample page, plus the theorem links.
Exists: `foafnaut://sparql` explains query plans step by step (`WebSparql.lean`); the cascade and
layout code (`L4Factoidal/Rendering/Style.lean`, `Layout.lean`). New: a Lean engine op that gives,
for one element, the winning declaration of each computed property and its layout mode; a built-in
page `foafnaut://explain`. Risk: high (new engine work, an engine build, a decision in Lean). If it
does not land, 3a uses the query explanation that exists today (`foafnaut://sparql`), with a claim
about query plans only.

**3b. Linked data in the page.** Claim: "The browser reads the JSON-LD in a page as RDF, shows the
graph and answers SPARQL queries over it, with no server and no extension." Evidence: the triples
and the query answer on the page; the theorems `reader-result-is-a-set`
(`L4Factoidal.RDF.Source.parseDocument_set`) and `sparql-eval-lawful-dataset`
(`L4Factoidal.Dataflow.query_sound`); the W3C JSON-LD and SPARQL suite scores of the Lean engine.
Exists: `L4Factoidal/JSONLD`, `L4Factoidal/SPARQL`, `foafnaut://sparql` with a Turtle dataset.
Not in the tree: RDFa and microdata readers (new issue, written on the page as a limit). Risk:
medium (a route that takes the page's JSON-LD to the SPARQL page; a decision in Lean).

**3c. Your data in your own pod.** Claim: "Bookmarks and history are stored in a Linked Web Storage
pod that you choose, and the browser queries them with SPARQL." Evidence: Touchstone result of
`tools/lws-touchstone.sh` (skill `lws-solid`), the pod request log of one bookmark, the query.
Exists: `WebPod.lean`, LWS client, pod at https://foafos-xmpp.fly.dev:8443/, enrichment design
`docs/designissues/2026-12-08-pod-llm-enrichment.md`. Risk: high (network, credentials, a
public demo pod; the enrichment needs the Mac). The page shows a recorded session if the live pod
cannot be used without credentials.

**3d. XML pipelines in the browser.** Claim: "The browser runs XSLT 4 stylesheets, which no other
browser runs (they run XSLT 1.0)." Evidence: an XML page styled by an XSLT 4 stylesheet with
features that XSLT 1.0 does not have (maps, `xsl:iterate`, higher-order functions), the same file
in Chrome (fails), and the W3C XSLT test suite score of the Lean engine. Exists: `WebXslt.lean`,
`L4Factoidal/XSLT4`, `pages/books-xslt4.xml`. XForms and XProc have Lean engines
(`L4Factoidal/XForms`, `L4Factoidal/XProc31`) and no page path: limits with issues on the page.
Risk: low for XSLT 4.

**3e. Verified cryptography in the page.** Claim: "Web Crypto in a page runs on HACL\*, a library
whose C code is proved correct and constant-time, and the page API has theorems about key use."
Evidence: a page that signs and verifies with Ed25519 and ECDSA P-256 and derives a key with X25519;
WPT `WebCryptoAPI/` share (73.3% on 2026-12-09); theorems `subtle_sign_no_usage` and
`subtle_exportKey_blind` (`formal/lean4/L4Factoidal/WasmVM/Hosts/WebApi.lean`). Exists: page
WebCrypto (`docs/designissues/2026-11-14-webcrypto.md`). Not yet: ML-KEM and ML-DSA through
libcrux (approved 2026-12-09); a limit with its issue until they land. Risk: low for the algorithms
that exist.

### Part 4. Evidence

**4. Every claim and its evidence.** One page with a row for each demo: the claim, the evidence
(value, date, commit, source link), the platforms where it was checked, and the limits with issue
URLs. Made by the same tool as the values on the pages, so the two cannot differ.

## 3. Order of work

1.1, 1.2, 1.3, 1.4, 1.5, 3d, 3e, 3b, 4 (first version), then 2.1 to 2.3 when a phone run is
possible, then 3a and 3c. Reason: the parts with evidence that this Linux session can compute come
first. A part that needs a phone or new engine work does not block the others. Section 4 is made
again each time a demo lands.

## 4. How the numbers get on the pages

`tools/portfolio-evidence.py` reads the sources (`runs.csv` and `meta.json` of the newest valid
full WPT run, layout-diff `summary.json` files, `foundation/claims.toml` with the line of each
theorem, the SVG Tiny result) and writes each value into the pages between the comments
`<!-- evidence:NAME -->` and `<!-- /evidence -->`, and writes `portfolio/evidence.json`. Its
`--check` mode fails when a page value differs from the sources. Hand-typed numbers are not allowed
on a portfolio page.

## 5. Checks before a demo is listed

- Linux: `tools/layout-diff/ours-capture.ts` draws the page with the released native engine (or
  an engine built from this checkout when the demo needs engine work): the picture has more than
  one colour in the first screen, and the console has no script error.
- Chrome: `chrome-capture.mjs` draws the same page; for parts 1.2 to 1.4 the compare is the
  evidence.
- Phones: listed for a phone only after it was drawn on that phone (skill `foafnaut-ios`,
  `foafnaut-android`).

## 6. Open questions for the owner

1. Is the order of section 3 acceptable (Linux-measurable parts first; phone parts and new engine
   work after)?
2. 3a needs new engine work (a Lean op that names the winning CSS declaration and the layout rule
   for an element). Start it now, or after parts 1 and 3b, 3d, 3e?

## 7. State on 2026-12-09 (end of the first working session)

Built and listed (each drawn on Linux by the released native engine 82b74d3a and, except 3d's
result, compared with Chromium 158 by `tools/portfolio-check.py`; phones not checked):

| Page | Claim measured by | Value on 2026-12-09 |
|---|---|---|
| 1.1 `01-score.html` | newest valid full WPT run and the wpt.fyi summary files of Chrome 158, Firefox 161, Safari 27.2 at the same WPT commit, Chrome's subtest count as the denominator for all four | Foafnaut 92.8%, Safari 93.2%, Firefox 94.9%, Chrome 97.2% of 2,279,476 |
| 1.2 `02-layout.html` | boxes with Chrome's width and height within 4 CSS px (`getBoundingClientRect`, joined by path) | 94.3% (1000 px), 95.9% (390 px) |
| 1.3 `03-scripts.html` | unwrapped text runs with Chrome's width and height within 4 CSS px | 15 of 18 at each width |
| 1.4 `04-svg.html` | pixels of each drawing more than 32 levels from every pixel within 1 px in Chrome's picture | at most 0.94% differ |
| 1.5 `05-forms.html` | answers of the form APIs equal to Chrome's | 15 of 15 |
| 3b `08-sparql.html` | answers of the built-in SPARQL engine equal to rdflib 7.6.0's on the same data | 6 of 6 queries |
| 3d `06-xslt4.xml` | XSLT 4.0 suite record (2026-11-14) and Chrome's picture of the same file | 11,687 of 13,790; Chrome 158 does not run XSLT |
| 3e `07-webcrypto.html` | `crypto.subtle` answers equal to Chrome's, on published test vectors | 9 of 9 |
| 4 `evidence.html` | the claims above with their checks | |

Tools: `tools/portfolio-evidence.py` (every number on the pages; `--check` runs in
`labs/demos/foafnaut/test.sh`), `tools/portfolio-check.py` (engine and Chromium captures,
measures, pictures), `tools/portfolio-xslt.ts`, `tools/portfolio-sparql.ts`,
`tools/portfolio-sparql-check.py`. `tools/layout-diff/boxes.js` also returns the text of
elements marked `data-capture-text`; `chrome-capture.mjs --no-hinting` is new (below).

Changes from section 2, decided by the session:

- 1.1 compares four browsers on one denominator. The wpt.fyi summary of Chrome at the run's WPT
  commit has the same subtest total as the run's denominator (2,279,476), so the shares are
  comparable. Chrome is favoured by that denominator; the page says so.
- 1.2 to 1.4 measure sizes, not positions. A height difference of a few pixels moves every box
  below it, so "same size and position" (37 to 50%) measures the first difference many times.
  The pages give both numbers in the evidence; the claim uses the size.
- The Chromium reference is captured with font hinting off. With hinting, headless Chromium on
  Linux rounds each glyph advance to a whole pixel (44 "i" of Noto Sans at 20 px: 220 px, not
  227.05), which Chrome on macOS does not do; Latin lines were 2.7 to 3.7% narrower than the
  font's advances. The switch `--font-render-hinting=none` has no effect; the fontconfig
  setting does (`chrome-capture.mjs --no-hinting`, opt-in). Note on
  https://github.com/danbri/factoidal-core/issues/1473.
- 1.4 compares pixels inside each drawing with a 1 px neighbourhood, because the two
  rasterisers draw anti-aliased edges differently. The measure under-counts text differences;
  the page states the SVG text limit beside it.
- 1.5 and 3e compare the answers of page scripts, not pixels: `validationMessage` wording is
  left out (HTML lets each browser choose it).
- 3b is the browser's built-in SPARQL engine (`foafnaut://sparql`), not the linked data of a
  page: the browser does not read a page's JSON-LD, RDFa or microdata yet
  (https://github.com/danbri/factoidal-core/issues/1576). The W3C SPARQL 1.1 score is not
  quoted, because its comparator accepts extra bindings (`docs/20260831-repo-review.md`).
- 3d uses a recorded suite score (no Lean build here) and shows Chrome's own notice.

Defects found by the pages, each with an issue: polyline over 64 points
(https://github.com/danbri/factoidal-core/issues/1571); table box without caption, colspan
widths, list indent (https://github.com/danbri/factoidal-core/issues/1572); Devanagari and
Bengali shaping, Thai line breaking (https://github.com/danbri/factoidal-core/issues/1573);
clip paths other than one rect, SVG text weight, style and family
(https://github.com/danbri/factoidal-core/issues/1574); fixed UA height of text inputs, block
`select` width, check marks (https://github.com/danbri/factoidal-core/issues/1575).

Not built yet, and why:

- Part 2 (the real web on phones): each claim needs a run on the iPhone and the moto g06; this
  Linux session has no phone.
- 3a (the browser explains its layout): a new Lean engine operation and an engine build; this
  session has no Lean toolchain.
- 3c (your data in your own pod): needs the browser connected to a pod with credentials. The
  server side has its evidence ready: Touchstone with authorization on, 215 pass, 0 fail,
  6 inapplicable of 221 (2026-10-22, `docs/designissues/2026-10-21-lws-touchstone-run.md`).
- Phones for parts 1 and 3: the pages are on the project site; each needs a look on each phone
  before the phone is listed for it.

## 8. Owner rulings of 2026-12-09 and the changes they made

Owner, 2026-12-09, verbatim, relayed by the coordinator and recorded in `CLAUDE.md`: "dont over
push the rdf"; "Or brag re crypto - we are far from reliable on security"; "Dont put numbers on
the pages just show things working".

Changes made the same day:

- No page shows a score, a share, a frame time or another measured figure. The cover lists each
  page with a one-line description; each page has a short "how this page was checked" note that
  links this record. The measurements stay in section 7 and in
  https://github.com/danbri/factoidal-core/issues/1570.
- Page 1.1 (the WPT score) is removed: its content was the figures. The figures are in section 7.
- Page 3e (Web Crypto) is removed. No page claims security, privacy protection or verified
  cryptography.
- Linked data is one demo: 3b (`foafnaut://sparql`). The rdflib comparison stays as a check, and
  its result is in section 7, not on the page.
- The pictures show this browser and Chrome side by side; the panel that outlined differing boxes
  is removed. The boxes that differ are in the issues of section 7.
- Theorem quotes on the pages are the first sentence of "Says" and "Does not say": the full
  texts can hold test counts.
- Page 3d's XML data is now the list of standards that the pages show, grouped by the stylesheet
  (no measured figures); Chrome's picture of the file is kept.
- The page "Every claim and its evidence" is now "How the pages were checked".

Weight of the remaining work, as the coordinator relayed: standards competence, the real web on
phones (part 2), and the browser explaining its own decisions (3a). 3c (the pod) stays after
those.

The glyph warp branch (`wip/1562-glyph-warp`) is not used by the portfolio now: it is an easter
egg of `foafnaut://` documents, not a standard feature working on a web page. It can be a later
page in part 3 if the owner wants it.

Later the same day (coordinator's request, from the same rulings): part 3 is named "Built into the
browser", not "What no other browser has"; the SPARQL page is "A SPARQL query page" and says only
that the browser includes a SPARQL engine whose page shows the plan of a query on a small sample;
the data of the removed pages 1.1 and 3e is taken out of `evidence.json` (the figures stay in
section 7).

## 9. The equation page (issue 1593)

Issue: https://github.com/danbri/factoidal-core/issues/1593 (equation page from XML data, XSLT 4.0
and TOAN). Owner, 2026-12-09, verbatim: "Does our TOAN (think of a number) do enough sympy stuff that
it can manipulate expressions and compute with them? Eg data xsltd into variable bindings, plotted in
animated svg, tweak the equations visually or even editor for visual mathml?" then "Yes start those
sessions".

Page: `pages/portfolio/09-equation.xml` with the stylesheet `09-equation.xsl`. The XML holds the
equation f(x) = a x^3 + b x + c as Content MathML and the values of a, b and c. The browser runs the
XSLT 4.0 stylesheet (the `<?xml-stylesheet?>` path, `WebXslt.lean`), which calls TOAN to substitute
the constants, differentiate, take a finite sum and evaluate at 49 points with exact fractions, and
writes an HTML page: an SVG plot of f and f' with a point that moves along each curve
(`animateTransform`), and the formulas as Presentation MathML. Range inputs, each with a "−" and a
"+" button, choose the constants.

How a page reaches TOAN (the choice, made by the session that built the page):

- Before this, a page script could not call TOAN: page JavaScript has no API to the engine's
  operations, and `XSLTProcessor` is XSLT 1.0.
- Chosen: TOAN as XPath 4.0 extension functions in the namespace `urn:factoidal:toan`
  (`formal/lean4/L4Factoidal/XPath4/Toan.lean`), reached through the extension hook that the EXPath
  modules use (`EXPath/Hook.lean`), with signatures in `XPath4/Catalog.lean`. XPath 4.0 §2.2.4
  allows functions of a host in a namespace of its own. Any XSLT 4.0 or XQuery 4.0 program in the
  engine can call them; every algebra decision stays in Lean; no host changes.
- Not chosen: a `foafnaut://` page (each host keeps a list of pages and calls, so it changes the
  Deno, Rust, iOS and Android hosts), and a global object for page scripts (not available in other
  browsers, and a new surface of the page API).
- The page script only shows one of the prepared combinations (125: five values for each
  constant). It does no algebra. Every curve and formula is computed by the stylesheet when the page
  loads.

Functions: `toan:simplify`, `diff`, `subst`, `sum`, `product`, `present`, `value`, `sample`.
Checks and expected failures: `formal/lean4/L4Factoidal/XPath4/ToanTests.lean`. What TOAN cannot do
(solve, integrate, factor, numeric sin/exp/ln, inexact roots):
https://github.com/danbri/factoidal-core/issues/1594. A visual MathML editor is later work:
https://github.com/danbri/factoidal-core/issues/1595.

Test: `tools/portfolio-equation-check.ts` (engine headless: the stylesheet, the page script on
BubblePopJS, a click on the "+" of slider a, the shown curve, formula and pixels before and after).

Result, 2026-12-09 (Linux cloud machine, 4 vCPUs; engine built from branch `wip/1593-toan-demo` with
`build-web-render.sh --native`): `tools/portfolio-equation-check.ts` passes. The stylesheet makes
125 plot groups and 125 formula blocks (an HTML page of 410 KB) in 2.0 to 2.4 s in the native engine
(4 runs). After a click on the "+" of slider a, a = 1 is shown with its curve and formulas, and the
picture of the page changes. `tools/portfolio-check.py --record` passed for desktop and phone width;
the page is listed on the cover. Not checked on a phone.

Costs paid to land it:

- The engine's hygiene ratchet (`LabHygiene.lean`) counts the `partial def`s of the engine's import
  closure. TOAN brought 17 into the closure (170 against the baseline 153). They are now total
  definitions with the same results, and `MathML.Expr` no longer derives `Repr` (that instance was a
  `partial def` of a nested inductive, and nothing used it). The repository count went from 163 to
  146 (`tools/lean-partial-def-baseline.txt`).
- `msup` and `mfrac` are drawn with CSS rules in the page's style element until the engine lays out
  MathML; remove them then.
- A range input is drawn as an empty box and takes no drag or arrow key:
  https://github.com/danbri/factoidal-core/issues/1603 (expected failure in the check). Each slider
  has "−" and "+" buttons.
- Presentation MathML writes `x + -2` and orders terms by TOAN's internal key (`MathML/Present.lean`
  follows the F* module `MathML.Present.fst`); recorded on issue 1594.

### 9a. Second version: the thrown ball (same day)

Coordinator, relaying the owner, 2026-12-09 (two messages that reached this session after the first
version landed): "scenario 1, a thrown ball. Library: A height h(t)=h0+v0 t-1/2 g t^2; B velocity
v=dh/dt (TOAN diff of A); C kinetic energy 1/2 m v^2; D potential energy m g h. Combination E = C(B)
+ D(A) ... Also add to TOAN in Lean: (1) a units check ... with a theorem that an accepted sum has
one dimension; (2) a solver for linear and quadratic equations in one variable over exact rationals
... with a theorem that each answer satisfies the equation". Owner, verbatim, relayed in the second
message: "The things combined ideally have visually complex math expressions which combine and are
redrawn differently in the derrived expression".

New in Lean (`formal/lean4/L4Factoidal/Math/`):

- `Expand.lean`: products and integer powers (0 to 12) distributed over sums, `minus` as a sum with
  coefficient -1, division by a number literal as a product. `simplify` alone does not distribute,
  so E = C(B) + D(A) kept its `t` terms; after `expand` they cancel and E = 1/2 m v0^2 + g h0 m.
- `Units.lean`: dimensions as exponent vectors over the seven SI base units; `dimOf` refuses a sum
  with mixed dimensions, a function of a quantity with units and an undeclared symbol. Theorem
  `dimOf_plus_one_dimension`: when a sum is accepted with dimension d, every summand has dimension d.
- `Solve.lean`: degree 1 and 2 in one variable (`solveIn`), with the coefficients read after
  `expand`; a numeric negative discriminant is refused, a square rational one gives exact answers,
  any other gives `(-b ± √D) / (2a)`, with the sign of the denominator made positive. `solveRat`
  gives the exact rational answers, each checked by exact evaluation; theorem `solveRat_sound`:
  each answer makes `lhs - rhs` evaluate exactly to 0. Not proved: that the symbolic answers with
  √D satisfy the equation (`simplify` has no rule `(√D)^2 = D`). `approx`: a double value with
  roots, sin, cos, tan, exp, ln, for drawing only.
- XPath functions `toan:expand`, `toan:units`, `toan:solve`, `toan:approx`.

The page shows the library (with units computed by `toan:units`), v = d/dt of h, the energy in
three forms (from the library, substituted, simplified), the kinetic energy that grows when
multiplied out, the highest point v0/g and the landing (v0 ± √(v0² + 2 g h0))/g, a sum with Σ and
its closed form, and the refusal of Ek + h by the units check. The formulas have symbols only; the
drawing (75 combinations of v0, h0, m) shows the ball's height over time and three bars, Ek, Ep and
their sum, which stays level. In the display step the stylesheet writes "+ (-1) x" as "− x";
`MathML/Present.lean` is unchanged (it follows `MathML.Present.fst`).

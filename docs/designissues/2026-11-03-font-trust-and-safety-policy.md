# Font trust and safety policy for the Lean browser

Status: approved direction (owner, 2026-11-03, decisions 1 to 4). No code yet.
Tracking: https://github.com/danbri/factoidal/issues/1233.

## 1. Problem

A font file is untrusted input, and it contains programs. The current browser
path (`docs/designissues/2026-11-03-dynamic-font-requests.md`) gives font
files to native HarfBuzz and FreeType in a separate process. Lean checks the
output (`Rendering/FontData.lean`, `Rendering/FontProvider.lean`) but does not
read the font. The default binding is the local macOS Arial file, which is not
open source. The WebGPU demonstration uses the lab 5x7 ASCII bitmap font
(`labs/demos/foafnaut/Font.lean`), with no shaping.

Owner, 2026-11-03, verbatim: "we should fix architecture so that opensource
fonts and font software can be brought into the lean world (transliterated?
verified? signed? unclear! fonts embed software see recent infamous tiny llm in
a font stunt:)". The reference is llama.ttf, which runs a small language model
through the experimental HarfBuzz WebAssembly shaper (the OpenType `Wasm`
table).

## 2. Font content by kind

| Content | Kind | Proposed default |
|---|---|---|
| sfnt directory, `head`, `maxp`, `cmap`, `hhea`, `hmtx`, `glyf`/`loca`, `name`, `OS/2`, `post` | data | parse in Lean |
| `fvar`, `avar`, `gvar`, `HVAR`, `MVAR` | data and arithmetic | parse in Lean |
| `CFF `, `CFF2` charstrings | stack language for outlines | interpret in Lean with fuel; the spec limits on stack and subroutine depth apply |
| `GSUB`, `GPOS`, `GDEF` | substitution and positioning lookups | interpret in Lean with fuel and an operation limit per run |
| `COLR` v0/v1, `CPAL` | layer list; v1 is a paint graph that can have cycles | check the graph has no cycle, then paint |
| `SVG ` | SVG documents | static SVG renderer only; no script, no external reference |
| `fpgm`, `prep`, `cvt `, glyph instructions | TrueType hinting virtual machine | not run; outlines are drawn without hinting |
| `morx`, `kerx` (AAT) | state machines | refused |
| Graphite (`Silf`, `Glat`, `Gloc`) | rule language | refused |
| `Wasm` | general WebAssembly program | refused |
| `DSIG` | signature over the font | not used for trust (section 5) |

## 3. Decision 1: refusals are understandable and configurable (approved)

Owner, 2026-11-03, verbatim, on "Font code policy: interpret CFF, GSUB/GPOS and
COLR in Lean with fuel; never run hinting; refuse AAT, Graphite and Wasm
tables": "Make refusals understandable, and configurable, with current safety
settings easily accessed. We can also have a \"safe\" mode that uses only a
baked in, no wasm etc. ascii font."

### 3.1 One policy value, in Lean

`Rendering.FontPolicy` is a Lean structure: one field for each row of the table
in section 2, and the numeric limits (font bytes, glyph count, charstring fuel,
lookup operations per run, COLR graph depth, outline commands). The renderer
reads font data only through this value. No host decides a font policy.

### 3.2 Three modes

- `safe`: only the baked-in Lean ASCII bitmap font. No font file is read, no
  external font data is accepted, and no font program is run. A character
  outside the font is drawn as a visible replacement glyph and reported once
  for each page, with its code point. The page still renders.
- `standard` (default): the rules of section 2.
- `custom`: `standard` with overrides, one for each setting.

### 3.3 Changing a setting

- A setting that reduces risk (refuse a table, lower a limit) needs no special
  name.
- A setting that allows a table that is refused by default has a name that
  starts with `--dangerously-allow-font-` (for example
  `--dangerously-allow-font-hinting`). The program writes a warning at start
  that names the setting. This follows the 2026-10-28 rule for login rate
  limits.
- A setting can allow only a table that has an implementation. For a table
  with no implementation, the refusal says so, and the gap has an open issue
  and an expected-failure test (rule of 2026-09-07). The `Wasm` table waits for
  a WebAssembly engine in Lean (section 3.6).

### 3.4 What a refusal contains

Each refusal is a typed Lean value (`FontRefusal`), written as text by one
Lean function:

1. A stable code, for example `font.table.wasm`.
2. The font: family, file name, sha256.
3. The table tag, and one sentence on what the table does.
4. The risk, in one sentence.
5. The setting that controls it, its current value, and where that value came
   from (default, environment, option, page settings).
6. What the renderer did instead: drew the glyph without hinting, used the safe
   font, or did not render the text.
7. A link to the user documentation for that code.

Example text:

```
font.table.wasm: "Example Sans" (example.ttf, sha256 3f9a...) has a Wasm table.
A Wasm table is a program that the font asks the text shaper to run.
Risk: the program can do any computation and can change every glyph.
Setting: font.wasm = refuse (default). A WebAssembly engine in Lean is planned
(https://github.com/danbri/factoidal/issues/1244); until then it can not be allowed.
Action: the text was shaped from GSUB/GPOS only.
More: <link to the documentation section for font.table.wasm>
```

### 3.5 Access to the current settings

- CLI: `factoidal font-policy` writes the effective settings, with the source
  of each value.
- Browser: a settings panel shows the mode, every setting, and the refusals for
  the current page. A small indicator shows the mode at all times.
- Evidence record: each render records the policy value and every refusal, so
  a result always states what font code was allowed.

### 3.6 The `Wasm` table: a planned engine (owner, 2026-11-05)

Owner, verbatim: "update policy: we aspire to support this and build a fresh
wasm engine from the official wasm formal defs, converted to lean."

This replaces the first rule, that the `Wasm` table has no option to allow it.
The engine is derived from the SpecTec sources of the WebAssembly specification;
the upstream SpecTec has no Lean backend, so that conversion is part of the work.
Until the engine exists, a font's `Wasm` table is refused because it has no
implementation. After that, allowing it needs `--dangerously-allow-font-wasm`
and a start warning; the default setting is then an owner decision. Safe mode
stays the baked-in ASCII font with no Wasm. Tracking:
https://github.com/danbri/factoidal/issues/1244.

## 4. Decision 2: shaper in Lean, HarfBuzz as oracle (approved, with a licence condition)

Owner, 2026-11-03, verbatim: "2 yes, if license good."

Port the function of HarfBuzz to Lean, not its code. Conformance target:
HarfBuzz's own shaping tests (each case is a font, an input text and the
expected glyphs, clusters and positions). The native HarfBuzz/FreeType adapter
stays only as a differential oracle. Order: Latin, Greek and Cyrillic with
`liga`, `kern` and GPOS; then Arabic; then Indic and the Universal Shaping
Engine. What can be proved: the parser is total; each glyph id is less than
`numGlyphs`; time and memory have a bound for each input size; source
clusters cover the input in order.

Licence condition, step 0, before any test data enters
`third_party/testing`: record the licence of the HarfBuzz source used as a
reference, and of each test font and expectation file, case by case. A case
whose font licence does not permit redistribution is not vendored; it is
counted apart as "not vendored (licence)", with its reason. The record goes
in `third_party/testing/<suite>/PROVENANCE.md`.

## 5. Decision 3: trust record; DSIG is checked and reported, not trusted (approved)

Owner, 2026-11-03, verbatim: "we should note dsig and exercise our
factoidal/core signature checking but not read too much into it."

- Trust comes from the total, bounded Lean parser and from the policy of
  section 3. Each font has an evidence entry: sha256 (the records already
  carry `fontSha256`), source URL, version, licence.
- A `DSIG` table is parsed and its signature checked with the Factoidal
  signature code. The result goes in the evidence entry as one of: no `DSIG`;
  `DSIG` present, signature matches the key of the enclosed certificate;
  does not match; not checked (with the reason). It never changes the
  policy, the mode or a refusal.
- The report says what a match means: the bytes match a key in a certificate
  inside the same file. With no certification path check it does not identify
  anyone. `XML/X509.lean` reads DER certificates but does not check a
  certification path.
- Gap: `DSIG` signature blocks are PKCS#7 (CMS SignedData). The Lean tree has
  X.509 DER reading, RSA, SHA-1 and SHA-2, but no CMS SignedData reader. That
  reader is a work item of the tracking issue. The exact bytes that the
  digest covers are taken from the OpenType `DSIG` chapter and checked against
  signed fonts before the check is reported as working.

## 6. Decision 4: pinned fonts fetched by a tool (approved)

Owner, 2026-11-03, verbatim: "our npm already huge so pinned i guess".

A pinned set of OFL fonts (candidates: Noto, Source, Inter, Liberation), each
with source URL, version, licence and sha256, fetched and checked by a tool in
the manner of `tools/fetch-builds.sh`. Fonts are not committed and not in the
npm package. The `safe` mode font is Lean source and needs no fetch. The
default binding stops being the local Arial file.

## 7. Implementation, 2026-11-03 (branch `claude/lean-shaper`)

The Lean shaper of decision 2 runs in the browser, in a local instance on port
8104. It is not on `main`, and the frozen ports 8099 to 8103 do not use it.

Pipeline (`formal/lean4/L4Factoidal/Rendering/`):

| Stage | Module | Content |
|---|---|---|
| Font check | `FontPolicy` | sfnt/TTC table directory, table classes, modes, refusals |
| Tables | `SfntMetrics` | `head`, `hhea`, `maxp`, `hmtx`; `cmap` formats 4 and 12 |
| Normalization | `SfntNormalize` | HarfBuzz "composed" mode on the UAX #15 tables of `Unicode.Normalization` |
| Substitution | `SfntSubst` | GSUB `rvrn`, `ccmp`, `locl`, `rlig`, `liga`, `clig`, `calt`; types 1, 2, 4, 5, 6 (formats 1 to 3), 7 |
| Positioning | `SfntGpos` | GPOS `abvm`, `blwm`, `dist`, `kern`, `mark`, `mkmk`; types 1, 2, 4, 6, 9 |
| Run | `SfntShape` | clusters at HarfBuzz's monotone-grapheme level, as UTF-8 byte offsets |
| Adapter | `LeanFontShape` (`lake build l4font-shape`) | same arguments as `font-shape` |

`l4font-shape` shapes in Lean, then runs `font-shape FONT TEXT PX FACE
--glyphs SCRIPT SPEC`. In that mode HarfBuzz does not run: FreeType loads the
glyphs that Lean chose and adds outlines and rasters. The record says
`"harfbuzzVersion": "none (Lean shaper)"`. Without `--glyphs`, `font-shape`
gives output byte-identical to the frozen binary (4 of 4 records compared).

Refused with a message (`font.layout.unsupported`, naming the lookup or code
point): strong right-to-left text; GSUB types 3 and 8; GPOS types 3, 5, 7, 8;
mark filtering sets; a combining mark in a font with no GPOS table, where
HarfBuzz uses its own fallback mark positioning (a heuristic, not OpenType).

Measured:

- `labs/demos/foafnaut/tools/check-lean-shaper.py`, complete records against
  the HarfBuzz path at 20 px: 54 same, 0 different, 2 refused (out of 56), over
  Ahem, Arial, Lato (OFL), Liberation Sans Bold (OFL); Latin, Greek, Cyrillic,
  emoji, ligatures, kerning, combining marks. The 2 refusals are Ahem with
  combining marks (no GPOS).
- `check-document-fonts.mjs` with the Lean adapter: PASS, native and WASM
  engines give identical document results from Lean-shaped records.
- `check-document-browser.mjs` against port 8104 in Chrome with WebGPU: PASS
  (4 groups: external CSS and JS, QuickJS click, reflow, source edit).
- Time for one adapter call, `Hello` in Arial: 50 ms (Lean) against 10 ms
  (HarfBuzz path). Ahem: 30 ms. The FreeType child is 10 ms of each.

Not done: RTL and the Arabic, Indic and USE shapers; outlines in Lean (`glyf`,
CFF); the HarfBuzz test suite (licence record first); `safe` mode in `Layout`;
the policy reaching the broker for AAT (`morx` is not applied by the Lean
shaper, so on this path the AAT refusal holds).

## 8. HarfBuzz shaping suite, and its licence record

Runner: `labs/demos/foafnaut/tools/run-harfbuzz-suite.py`, over
`test/shape/data` of the HarfBuzz 15.0.0 source (the version of the local
`hb-shape`). A test passes when `hb-shape` gives the expected string and the
Lean adapter equals `hb-shape` in glyph-id form (ids, clusters, advances,
offsets). That transitive check needs no glyph-name table in Lean.

Result, 2026-11-03, commit after `3f12ccf04` on `claude/lean-shaper`:
2,682 pass, 571 fail, 1,532 refused by Lean (out of 4,785 applicable); 1,433
not applicable (the test sets an option the adapter does not take: most are
`--font-size` 746, `--features` 333, `--variations` 127); 2 oracle mismatch
(HarfBuzz 15.0.0 itself does not give the expected string); 243 lines are
directives.

Largest failing groups: USE, Khmer, Indic, Tibetan and Mongolian shaping
(complex-script shapers not implemented). Largest refused group: 1,284
emoji-cluster tests in a font with marks and no GPOS (HarfBuzz fallback mark
positioning, a heuristic, not implemented). RTL tests are refused.

Fixes that this suite found and that are now in Lean, ported from the
HarfBuzz 15.0.0 source: `cmap` format 13; continuation rules for clusters
(`hb_set_unicode_props`: marks, emoji modifiers, regional indicator pairs,
ZWJ with Extended_Pictographic, tags; ZWNJ is not a continuation); space
fallback widths (`_hb_ot_shape_fallback_spaces`); default ignorables
(`hb_ot_zero_width_default_ignorables`, `hb_ot_hide_default_ignorables`).

Licence record (condition of decision 2). Nothing is vendored yet.

| Directory | Lines | Licence | Vendoring |
|---|---|---|---|
| `aots` | 404 | Apache-2.0, Adobe (`aots/COPYING`) | permitted, with NOTICE |
| `text-rendering-tests` | 847 | Apache-2.0, Unicode Inc. (`text-rendering-tests/COPYING`) | permitted, with NOTICE |
| `in-house` | 5,212 | no own COPYING; HarfBuzz top-level "Old MIT" by its own rule, but the 221 fonts are subsets of third-party fonts named by hash, with no recorded origin | not cleared: run from a local download only |

### 8.1 Fallback mark positioning (later the same day)

`SfntFallback` ports HarfBuzz 15.0.0 `hb-ot-shape-fallback.cc` for a font with
no GPOS table: the modified combining class, `recategorize_combining_class`,
`position_mark`, `position_around_base`, `glyf` extents with the `hmtx` left
side bearing as x bearing. Normalization now orders marks by the modified
class, as HarfBuzz does. Still refused: fallback positioning in a CFF font, and
marks after a ligature glyph.

Suite result after this change: 4,038 pass, 520 fail, 227 refused (out of
4,785 applicable); 1,433 not applicable; 2 oracle mismatch. No test that passed
before fails now. Font-level differential: 56 same, 0 different, 0 refused
(out of 56). `check-document-fonts.mjs` and `check-document-browser.mjs` PASS.

### 8.2 CFF glyph extents

`SfntCff` interprets CFF1 Type 2 charstrings in Lean (decision 1), with fuel
(100,000 operations per glyph), the stack limit 48 and subroutine depth 10, on
an explicit frame stack. It gives extents as HarfBuzz does (path bounds with
control points, rounding half away from zero). CID fonts use FDSelect formats
0 and 3. Refused: `seac`, the deprecated arithmetic operators, CFF2.

`labs/demos/foafnaut/tools/check-cff-extents.py` against
`hb-shape --show-extents`: 697 same, 0 different (out of 697 glyphs) over the
CFF fonts of the HarfBuzz suite.

Suite: 4,042 pass, 573 fail, 170 refused (out of 4,785 applicable); no
regressions. Of the 170 refusals, 140 are right-to-left text.

### 8.3 Mark filtering sets (2026-11-04)

A lookup with flag UseMarkFilteringSet (0x10) reads its set index after the
subtable offsets, and GDEF 1.2 MarkGlyphSetsDef gives the coverage of each
set. The skip rule is HarfBuzz `match_properties_mark`: the ignore flags are
checked first; then a mark is kept only when the set covers it, and the mark
attachment type is not checked. A GDEF before version 1.2 covers nothing.
GSUB, GPOS and the `kern` path use the one function `skipsWithSet`.

Suite: 4,043 pass, 574 fail, 168 refused (out of 4,785 applicable); no
regressions. One test now passes (`positioning-features`); one changed from
refused to fail (`context-matching`, Bengali), which needs the Indic shaper.

### 8.4 Script tags, shaper choice, feature settings, cursive attachment (2026-11-04)

- **Script tags.** The OpenType script tag comes from the Unicode Script
  property (`Unicode/ScriptData.lean`, generated from `Scripts.txt` 18.0.0 by
  `tools/unicode/gen-script-data.py`): the first character that is not
  Common, Inherited or Unknown; then the tags of `hb_ot_all_tags_from_script`
  (Indic version 3 and 2 tags first); then `DFLT`, `dflt`, `latn`. Before, Lean
  knew only Latin, Greek and Cyrillic and used `DFLT` for all other text.
- **Shaper choice** (`SfntShape.shaperKind`, from `hb_ot_shaper_categorize`):
  the default shaper for most scripts; USE stages for the USE scripts (and an
  Indic version 3 tag) when the chosen GSUB script is not `DFLT` or `latn`.
  The USE stages follow `collect_features_use` without syllables,
  reordering, `rphf` or the topographical features. Indic, Khmer, Myanmar,
  Thai, Lao, Hangul and Hebrew text is shaped on `DFLT` only, as HarfBuzz does
  for a font with no table for the script, until those shapers exist.
- **Features.** GSUB features are applied in stages (a feature's stage is the
  first stage that names it, as HarfBuzz merges duplicates). The default
  lists add `ltra`, `ltrm`, `rclt` (GSUB) and `curs` (GPOS). Whole-text
  `--features` settings (`tag`, `+tag`, `-tag`, `tag=0`, `tag=1`) go to the
  last stage; the suite runner now passes them, and a range or another value
  stays not applicable.
- **Cursive attachment** (GPOS type 3, `CursivePosFormat1::apply`): the exit
  and entry anchors set the advances; the child is the later glyph unless the
  lookup has the RightToLeft flag; an older chain from the child is reversed
  (`reverse_cursive_minor_offset`, as a loop); y offsets propagate along the
  chain, at most 64 links. Equal to `hb-shape` on the Duployan font of
  `cursive-positioning.tests` for `ltr1`, `rtl1` and `ltr1,rtl1`.

Suite: 4,141 pass, 504 fail, 232 refused (out of 4,877 applicable; 1,341 not
applicable). Before: 4,043 pass (out of 4,785). 37 tests that failed or were
refused now pass (28 of them USE Marchen). 6 Javanese tests that passed before
are now refused: with the `java` script Lean reaches a GPOS type 8 lookup
(chained context positioning), which it does not have; before, they passed
because Lean used `DFLT`.

### 8.5 GPOS context positioning and mark to ligature (2026-11-04)

- GPOS lookups now apply through `SfntGpos.posAt`, one lookup at one
  position, as GSUB `applyAt` does. Context positioning (types 7 and 8) uses
  the GSUB context matcher (`SfntSubst.matchContext`, types 5 and 6) and
  applies the nested lookups at the matched positions; the nesting depth
  starts at 8 (entry in `tools/lean-tail-recursion-allow.txt`, reason (c)).
- Mark to ligature (type 5, `MarkLigPosFormat1::apply`): the ligature is the
  previous glyph that is not a mark. Lean does not yet record the ligature
  component of a mark (HarfBuzz `lig_comp`), so it always uses the last
  component, which is what HarfBuzz does for a mark with no component number.

Suite: 4,158 pass, 549 fail, 170 refused (out of 4,877 applicable); no
regressions against 563b74ba2 or 7ef66d094. The 6 Javanese tests refused in
section 8.4 pass again; 17 tests that failed or were refused now pass.

### 8.6 cmap subtable choice (2026-11-04)

`SfntMetrics.chooseCmap` follows HarfBuzz `find_best_subtable`: the first of
(3,0) Symbol, (3,10), (0,6), (0,4), (3,1), (0,3), (0,2), (0,1), (0,0) that the
font has. Formats 0, 4, 6, 12 and 13 are read; another format, or a font with
only Mac subtables, is refused with `font.file.unsupported-cmap` naming the
subtable. For a Symbol subtable, a code point up to U+00FF that the subtable
lacks is looked up at U+F000 plus it (`_hb_symbol_pua_map`). Not done: the
Arabic PUA maps that HarfBuzz uses for OS/2 font pages of simplified and
traditional Arabic (only right-to-left tests use them; those are refused).

Suite: 4,159 pass, 549 fail, 169 refused (out of 4,877 applicable); no
regressions; `macos.tests` BigCaslon (subtable (0,1)) now passes.

### 8.7 Pair adjustment y placement; runner `--single-par` (2026-11-04)

- GPOS pair adjustment (type 2) now applies the y placement of both value
  records (`PairResult.firstY`, `secondY`); before, only x was applied.
- Runner fault: the HarfBuzz run that gives glyph ids had no `--single-par`,
  so `hb-shape` split input at U+000A and 5 `lookupflag_ignore_attach` tests
  counted as failures where Lean equals the test file. Fixed.

Suite: 4,174 pass, 534 fail, 169 refused (out of 4,877 applicable); no
regressions; 15 tests fixed.

### 8.8 Ligature ids and components (2026-11-04)

GSUB gives each ligature an id from a buffer serial (`SubM`, a state over
`Except`; HarfBuzz `_hb_allocate_lig_id`, 3 bits, never 0) and numbers the
marks between and after its components (`ligate_input`); the outputs of a
multiple substitution are numbered components and marked `multiplied`. GPOS
uses them as HarfBuzz does: mark to ligature takes the mark's component; mark
to mark attaches only on the same base or the same component; mark to base
attaches only to the first glyph of a multiple-substitution sequence.

Suite: 4,175 pass, 533 fail, 169 refused (out of 4,877 applicable); no
regressions; `aots/gpos5` now passes. The 38 `ligature-id.tests` failures are
Bengali text, which needs the Indic shaper.

## 9. The native HTML window (2026-11-04)

The window of `foafnaut2525-html.app` (https://github.com/danbri/factoidal-core/pull/334)
opened but drew nothing. Measured causes, in the order found:

1. **An agent shell has no desktop session.** A WebGPU adapter request from
   a shell gave null. Started by macOS (`open`), the same program gets the
   Apple M1 adapter. Test windows with `open`.
2. **The window must not be covered.** `ng_can_present` needs
   `NSWindowOcclusionStateVisible`. A window fully behind another window waits
   without output and without an error; this looks like a hang.
3. **The surface format.** The Lean plan of mode `svg-offscreen` always answers
   `rgba8unorm`. The surface supports `Bgra8Unorm, Bgra8UnormSrgb, Rgba16Float,
   Rgb10a2Unorm`, so `configure` failed, and the failure appeared later as
   `Surface is not configured for presentation`. The fix in
   `native_html_session.ts` uses `navigator.gpu.getPreferredCanvasFormat()` for
   the surface and pipeline, and swaps B and R in the readback before the Lean
   pixel checks:

```diff
-  const plan=await requestRenderPlan("svg-offscreen","rgba8unorm",frame,device.limits);
+  const format=navigator.gpu.getPreferredCanvasFormat();
+  const plan={...await requestRenderPlan("svg-offscreen",format,frame,device.limits),format};
...
-          checkPixels(frame,unpad(bytes,plan.width,plan.height,plan.readback!.bytesPerRow));
+          const pixels=unpad(bytes,plan.width,plan.height,plan.readback!.bytesPerRow);
+          if(plan.format==="bgra8unorm")for(let i=0;i<pixels.length;i+=4){const b=pixels[i];pixels[i]=pixels[i+2];pixels[i+2]=b;}
+          checkPixels(frame,pixels);
```

The correct final fix is in `RenderPlan.lean`: mode `svg-offscreen` must answer
the requested format, and the pixel check must know the byte order.

Result with the fix, engine 98896de16 run from source by Deno 2.9.4 and started
with `open`: the default page (1,405 primitives, 11 links) is presented, the
Lean pixel checks on the GPU readback pass, a window resize reflows (1600x1000,
then 1758x1154), and there is no resize loop. The screen itself was not seen:
this shell has no screen-recording permission.

Limits measured: `https://example.com/` is refused (the native milestone does
not run scripts), and `http://info.cern.ch/hypertext/WWW/TheProject.html` is
refused (`storage data exceeds 262144 floats`, the scene budget `svgBudget`).

Correction, 2026-11-05: sections 8.4 to 8.8 first said "out of 5,079
applicable", an addition error; pass, fail and refused add up to 4,877, and
the commit messages of 7ef66d094, edddd1dec, b46581d33, 99c157334 and d452c675a
keep the wrong number. `--features` support made 92 more tests applicable (4,785 to
4,877; not applicable 1,433 to 1,341): most of the 293 tests that stopped counting under
`--features` still have another option that the runner does not pass.

## 10. System fonts (2026-12-07, branch `wip/1233-system-fonts`)

Owner, 2026-12-07, verbatim: "Could we also find a way to use system fonts and not just those we
bundle?"

### 10.1 Decision

The engine uses font faces that the device has installed, as well as the pinned OFL set. Every
choice is made in Lean. A host lists the faces and gives the bytes of a face that the engine
names. A host decides nothing.

- Setting `font.system` in `FontPolicy.Policy` (`system : Setting`), with `Policy.setSystem`
  and `Policy.systemFonts`. Default: on in `standard`, off in `safe`. A request can turn it
  off with `systemFonts: false`; a host gives no inventory when `FOAFNAUT_SYSTEM_FONTS=0`.
  These defaults are the coordinator's reading of the owner's question, not the owner's words.
- No trust from the source. A system face goes through the same reader, table settings and
  limits as any other font (`FontPolicy.decide`, `SfntProfile.Font.read`).
  `FontPolicy.systemFormat` decides the formats that only system sets have.

### 10.2 Resolution order

For the text of an element:

1. Page fonts (`@font-face`, CSS Fonts 4 section 4), as before (`WebDocument.familyFonts`).
2. System faces: the generic face (sans-serif first font, serif, monospace) that the family
   list resolves to (`FontFaceRule.genericOf`), then the held fallback list, in which a system
   face for a script comes before the bundled fallbacks.
3. The pinned OFL set: the generic faces that no system face gives, the scripts that no
   installed family covers, and all emoji.

`WebSystemFonts.plan` chooses. Generic candidates by platform (`genericCandidates`): on macOS
and iOS Helvetica Neue, Times, Menlo (with their alternatives); on Linux none, so that Latin
text on Linux stays on the pinned set that CI measures (coordinator's reading). Script
candidates by platform (`scriptRules`): kana, Han, Hangul, Arabic, Hebrew, Thai, Devanagari,
Bengali, Tamil; for example Hiragino Sans on Apple and Noto Sans CJK JP or WenQuanYi Zen Hei on
Linux. A chosen script family replaces the bundled fallbacks of that script. Emoji have no
rule. In a family, the face that is not italic and has the weight nearest to regular is chosen.

### 10.3 Wire

`bundledFonts` request: `platform` (`linux`, `macos`, `ios`), `weightScale` (`fontconfig`:
80 is regular; `coretext`: 1000 times the weight trait, 0 is regular) and `systemFaces`
(`{id, family, style, weight, form, face}`). Answer: `systemFonts`
(`{id, family, name, mode, reason, after}`) beside `fonts`. The host loads a system face after
`after` items of `fonts`, so a mode 0 load does not remove it. The host passes `name`, a token
`system:<form>:<face>:<id>`, as the `sha256` argument of `web_session_font_call_bin`.
`WebDocument.readHeldFont` reads the token: for `form` `tables` Lean makes the sfnt from the
table records (`WebSystemFonts.sfntOfTables`: directory, offsets, padding, checksums); for
`form` `file` it reads the face at its index in a collection.

### 10.4 Hosts and the external code that each path uses

| Platform | Inventory | Bytes | External code |
|---|---|---|---|
| Linux desktop | `fc-list` (child process) | the font file (`std::fs`) | fontconfig's `fc-list` program |
| macOS desktop, iOS view host | CoreText `CTFontCollectionCreateFromAvailableFonts` | `CTFontCopyTable` for each tag, by PostScript name | Apple CoreText and CoreFoundation (system frameworks) |

Code: `labs/demos/foafnaut/native-core/src/system_fonts.rs` (no new crate; the CoreText calls
are declared in that file), `FontPlan::prepare_with_system` in `native-core/src/fonts.rs`, the
desktop `prepare_fonts` and `Session::load_system_font`, and the iOS view host's
`prepare_fonts`. `tools/ios/BubblePopView.m` is not changed: the Rust host calls CoreText.

### 10.5 Formats

- No `glyf`, `CFF ` or `CFF2` outlines (an `sbix`-only face, such as Apple Color Emoji):
  refused, `font.format.sbix` or `font.format.no-outlines`.
- `fvar` with `CFF2` and no `glyf`: refused, `font.format.variable-cff2`.
- `fvar` with `glyf` (SF Pro and other variable system faces): used at the default instance.
  `glyf` and `hmtx` hold that instance; `gvar`, `HVAR`, `MVAR`, `avar` are not read.
- `sbix` beside outlines: the outlines are used.

### 10.6 Open items

https://github.com/danbri/factoidal-core/issues/1482 (sbix glyphs, variable font instances,
named installed families, coverage from the host). Expected failures in
`labs/demos/foafnaut/WebSystemFontsTests.lean` name it.

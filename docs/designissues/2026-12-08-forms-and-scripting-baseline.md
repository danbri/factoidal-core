# HTML forms and page scripts: baseline from existing runs (2026-12-08)

Owner, 2026-12-08, verbatim: "I feel like our entire system has very poor support for HTML forms
and associated scripting ... Get some progress on Web Platform Tests for CSS/HTML and forms etc.?
look at state of JS?"

This record gives the baseline. It uses only data that CI already recorded. No new WPT run and no
Lean build were made for it. Method and rules: `skills/wpt-runs/SKILL.md`.

## 1. Runs used

| Suite | Run id | Engine commit | Test commit | Date (UTC) | Platform | Valid |
| --- | --- | --- | --- | --- | --- | --- |
| WPT, full | `20261208T1945Z-wpt-linux-x86_64-gh48145701525a1` | `7f0a13dce9201e17b2faafbd8a43c3b43e44be7c` | WPT `6bb79b12e9632a7c44df936246deac88f6bb69d1` | 2026-12-08 19:55 to 20:46 | linux-x86_64 | yes, complete, 95,512 of 95,512 names |
| Test262, full | `20261208T1504Z-test262-linux-x86_64-gh48088992895a1` | `7f0a13dce9201e17b2faafbd8a43c3b43e44be7c` | Test262 `2e58f87d8350ad51224617a041c6e041d52f8444` | 2026-12-08 15:04 to 15:18 | linux-x86_64 | yes |

- WPT workflow run: https://github.com/danbri/factoidal-builds/actions/runs/48145701525 (scheduled
  full WPT run, 12 shards). Page scripts on BubblePopJS (`script_engine=bubblepop`), engine set
  `build-7f0a13dce920-foafnaut-linux-x86_64`. It is a repeat of
  `20261208T1503Z-wpt-linux-x86_64-gh48087974531a1` on the same commit (1 subtest different).
- WPT headline of this run: 2,114,476 pass, 165,000 not passed (out of 2,279,476 Chrome subtests),
  92.76%; 85.40% without `encoding/`. The macOS run `20261208T1431Z-wpt-macos-arm64-gh48082481126a1`
  (engine commit `76a2d999ecdb`) gives 92.76% and 85.40%.
- Test262 run: engine `bubblepopjs-page` (BubblePopJS on the page realm).
- Data sources: `runs.csv` and `runs/<run_id>/meta.json` on branch `wpt-scores` of
  `danbri/factoidal-builds`; the per-name results are the 12 `wpt-shard-*` artifacts of the
  workflow run; Chrome's subtest count per name is `chrome.json` of artifact `wpt-inputs`. The sum
  over all names of the shard results gives 2,114,476 pass, the same as the recorded total.

Scoring, as `tests/browser-wpt/wpt-full.py` does it: for each test file, our passes are capped at
Chrome's subtest count for that file; the denominator is Chrome's subtest count. "Not passed" is
Chrome's count minus our capped passes. It includes subtests that Chrome itself fails.

## 2. WPT by directory

All rows: run `20261208T1945Z-wpt-linux-x86_64-gh48145701525a1`, engine `7f0a13dce920`, WPT
`6bb79b12e963`, 2026-12-08. Pages: test files, with page outcomes that are not OK.

### 2.1 `html/semantics/forms/`

| Directory | Pass | Chrome subtests | Share | Pages (not OK) |
| --- | ---: | ---: | ---: | --- |
| **html/semantics/forms/ (all)** | **4,585** | **5,734** | **80.0%** | 553 (34 TIMEOUT, 1 STALL, 1 ERROR) |
| attributes-common-to-form-controls | 33 | 42 | 78.6% | 7 |
| constraints | 915 | 923 | 99.1% | 29 (1 STALL) |
| customizable-combobox | 0 | 12 | 0.0% | 7 |
| form-control-infrastructure | 121 | 146 | 82.9% | 10 |
| form-submission-0 | 115 | 352 | 32.7% | 38 (10 TIMEOUT, 1 ERROR) |
| form-submission-target | 0 | 35 | 0.0% | 8 (7 TIMEOUT) |
| resetting-a-form | 10 | 15 | 66.7% | 4 |
| textfieldselection | 774 | 796 | 97.2% | 17 |
| the-button-element | 73 | 115 | 63.5% | 24 (2 TIMEOUT) |
| the-datalist-element | 2 | 3 | 66.7% | 2 |
| the-fieldset-element | 23 | 27 | 85.2% | 11 |
| the-form-element | 110 | 130 | 84.6% | 21 (2 TIMEOUT) |
| the-input-element | 1,795 | 2,062 | 87.1% | 151 (6 TIMEOUT) |
| the-label-element | 159 | 169 | 94.1% | 14 (1 TIMEOUT) |
| the-legend-element | 0 | 5 | 0.0% | 2 |
| the-meter-element | 62 | 62 | 100.0% | 2 |
| the-optgroup-element | 2 | 2 | 100.0% | 2 |
| the-option-element | 109 | 121 | 90.1% | 12 |
| the-output-element | 6 | 11 | 54.5% | 4 |
| the-progress-element | 5 | 19 | 26.3% | 5 |
| the-rangegroup-element (tentative) | 3 | 60 | 5.0% | 6 |
| the-select-element | 204 | 540 | 37.8% | 157 (4 TIMEOUT) |
| the-textarea-element | 32 | 43 | 74.4% | 15 (1 TIMEOUT) |
| files in the directory itself (5 files) | 32 | 44 | 72.7% | 5 (1 TIMEOUT) |

`the-select-element`: 245 of its 336 not-passed subtests are in `customizable-select/` (81 pass,
out of 326), 25 in `customizable-select-listbox/` (0 pass) and 11 in `filterable-select/`.

### 2.2 Interaction, editing, events, CSS

| Directory | Pass | Chrome subtests | Share | Pages (not OK) |
| --- | ---: | ---: | ---: | --- |
| html/semantics/interactive-elements/ | 213 | 559 | 38.1% | 106 (17 TIMEOUT, 5 ERROR) |
| ... the-dialog-element | 177 | 446 | 39.7% | |
| ... the-summary-element | 15 | 53 | 28.3% | |
| ... the-details-element | 10 | 44 | 22.7% | |
| html/interaction/focus/ | 396 | 844 | 46.9% | 208 (2 TIMEOUT, 1 STALL, 1 ERROR) |
| ... focusgroup (proposal) | 150 | 476 | 31.5% | |
| ... focusreset (tentative) | 12 | 64 | 18.8% | |
| ... the-autofocus-attribute | 5 | 38 | 13.2% | |
| html/editing/ | 555 | 956 | 58.1% | 255 (16 ERROR, 11 TIMEOUT, 1 CRASH) |
| ... dnd/ (drag and drop) | 472 | 660 | 71.5% | |
| ... spelling-and-grammar-checking | 2 | 88 | 2.3% | |
| ... writing-suggestions | 6 | 80 | 7.5% | |
| dom/events/ | 720 | 929 | 77.5% | 216 (17 TIMEOUT, 2 ERROR, 1 STALL) |
| ... scrolling | 14 | 97 | 14.4% | |
| uievents/ | 402 | 499 | 80.6% | 75 (11 ERROR, 4 TIMEOUT) |
| editing/ | 112,370 | 117,178 | 95.9% | 735 (26 TIMEOUT, 6 ERROR) |
| selection/ | 34,007 | 34,569 | 98.4% | 177 (3 TIMEOUT, 3 ERROR) |
| css/css-ui/ | 2,244 | 2,422 | 92.7% | 118 |
| css/selectors/ | 5,781 | 6,269 | 92.2% | 479 (8 TIMEOUT, 5 ERROR, 1 STALL) |
| ... form state pseudo-classes (*) | 232 | 329 | 70.5% | 87 files |
| css/css-forms/ | 47 | 93 | 50.5% | 9 |
| for scale: html/semantics/ | 15,773 | 22,784 | 69.2% | 2,639 |
| for scale: html/ | 139,928 | 160,391 | 87.2% | 9,270 |
| for scale: dom/ | 64,647 | 67,165 | 96.3% | 816 |
| for scale: css/ | 167,059 | 199,496 | 83.7% | 8,398 |

(*) `css/selectors/` files whose name contains valid, invalid, checked, focus, indeterminate,
placeholder, required, optional, read-write, read-only, enabled, disabled, in-range,
out-of-range, default, autofill or user-. The largest loss is `focus-visible-017-2.html`
(1 pass, out of 38); then `user-invalid.html` (1 of 8) and `user-valid.html` (0 of 5).

The numbers show that the general form machinery is mostly present: constraint validation
(99.1%), text field selection (97.2%), the `input` element (87.1%), `editing/` (95.9%) and
`selection/` (98.4%). The losses are in a small number of features: form submission with a
request body, the customizable `select`, `showPicker()`, `dialog`, drag and drop, and focus.

## 3. Test262 (BubblePopJS)

Run `20261208T1504Z-test262-linux-x86_64-gh48088992895a1`, engine `7f0a13dce920`, Test262
`2e58f87d83`, 2026-12-08. A file passes when all its modes pass.

| Section | Pass | Files | Share |
| --- | ---: | ---: | ---: |
| **all** | **47,549** | **53,795** | **88.39%** |
| all, without the excluded features | 46,744 | 50,927 | 91.79% |
| built-ins | 22,467 | 23,879 | 94.09% |
| language | 22,844 | 23,832 | 95.85% |
| annexB | 936 | 1,086 | 86.19% |
| intl402 | 91 | 3,394 | 2.68% |
| staging | 1,095 | 1,487 | 73.64% |
| harness | 116 | 117 | 99.15% |

- Runs (file and mode): 91,688 pass, 11,845 fail (out of 103,533).
- Largest failure groups: `ReferenceError: Intl is not defined` (2,494 runs); `RangeError: unknown
  calendar` for non-ISO calendars (gregory 504, hebrew 288, chinese 274, japanese 270 and more);
  `include atomicsHelper.js failed` (224). By directory: `intl402/Temporal` (70 pass, out of 2,040
  files), `built-ins/Temporal` (4,133 of 4,616), `language/statements` (8,965 of 9,399),
  `language/expressions` (10,801 of 11,156), `intl402/NumberFormat`, `DateTimeFormat`, `Locale`
  (0 pass each).
- Other engines on test262.fyi are at Test262 `169bb16`, not `2e58f87d83`, so they are not
  comparable (`status=other_commit`): V8 97.64%, SpiderMonkey 98.43%, JavaScriptCore 98.79%,
  QuickJS-NG 83.45%, Boa 95.47%.
- Without `intl402/`, BubblePopJS passes 47,458 of 50,401 files (94.2%). The JavaScript language
  and built-ins are not the cause of the forms losses in section 2; `Intl` is the large gap.

## 4. The 10 forms test files with the most not-passed subtests

Run `20261208T1945Z-wpt-linux-x86_64-gh48145701525a1`. "First failure" is the message of the
first subtest that did not pass, as the run recorded it.

| # | File (under html/semantics/forms/) | Pass | Chrome | Page | First failure | Cause class |
| --- | --- | ---: | ---: | --- | --- | --- |
| 1 | form-submission-0/urlencoded2.window.html | 0 | 62 | TIMEOUT | no subtest reported | missing feature: form POST into a frame |
| 2 | form-submission-0/text-plain.window.html | 0 | 62 | TIMEOUT | no subtest reported | missing feature: text/plain POST into a frame |
| 3 | form-submission-0/multipart-formdata.window.html | 0 | 62 | TIMEOUT | no subtest reported | missing feature: multipart POST into a frame |
| 4 | the-input-element/show-picker-user-gesture.html | 21 | 63 | OK | `NotAllowedError: showPicker() needs a user gesture.` | missing API (stub) |
| 5 | the-button-element/controls-inside-link-activation.tentative.html | 15 | 49 | OK | `assert_equals: link navigated expected true but got false` | activation behaviour |
| 6 | the-input-element/image-width-height.html | 3 | 32 | TIMEOUT | 3 subtests, then timeout | image input loading or layout |
| 7 | the-input-element/show-picker-does-not-focus.html | 0 | 22 | OK | `NotAllowedError: showPicker() needs a user gesture.` | missing API (stub) |
| 8 | the-input-element/show-picker-disabled-readonly.html | 22 | 44 | OK | `InvalidStateError: The input is not mutable.` | missing API (stub) |
| 9 | the-select-element/customizable-select/option-selectedness-wrapper.html | 11 | 32 | OK | `assert_array_equals: expected property 0 to be "Two" but got "Three"` | customizable select |
| 10 | the-rangegroup-element/rangegroup-form-controls-disabled.tentative.html | 1 | 22 | OK | `assert_equals: expected 0 but got 1` | missing feature (tentative element) |

Next in order: `the-input-element/selection-pointer.html` (0 of 21; `anchorNode expected Text node
"foo" but got Element node <span>`: hit testing gives the element, not the text node),
`checkbox-defaultIndeterminate.tentative.html` (3 of 21), `form-submission-0/submit-entity-body.html`
(0 of 13, TIMEOUT).

Cause of rows 1 to 3, read from the source. `enctypes-helper.js` submits a form with
`method=POST` and `target` set to a named `iframe`, then waits for the frame's `load` event. In
the engine, `HTML.FormSubmission.plan` gives a POST plan only for
`application/x-www-form-urlencoded` (`formal/lean4/L4Factoidal/HTML/FormSubmission.lean:240`,
`multipart/form-data` and `text/plain` give `none`), and node query 170 refuses every POST into a
frame (`formal/lean4/L4Factoidal/WasmVM/Hosts/DomOps.lean:885`, `if p.method != "get" then return
"0"`). The frame does not load, every `promise_test` waits, and the page times out with no
subtest result. The four `form-submission-target/rel-*-target.html` files (28 subtests) and
`the-form-element/form-action-submission*.html` (6) also time out with no subtest result; their
cause is not checked here.

Failure classes over all of `html/semantics/forms/` (1,149 not passed):

- 304 in pages that time out (256 in pages with no subtest result, 48 more in pages that time out
  after some results);
- 86 from the `showPicker()` stub (64 `needs a user gesture`, 10 `not mutable`, 8 `showPicker is not
  a function` on `select`, 4 cross-origin frame pages that time out);
- 32 plus 6 that need `appearance: base-select` (customizable select), 16 plus 8 plus 7 that need an
  open select picker;
- 20 that need the `switch` attribute of `input type=checkbox`;
- 14 from `moveBefore` (`moveBefore is not a function`; `DOM/Arena.lean` has an operation, the page
  object does not);
- 13 from unknown selectors (`:active-option`, `:filtered`).

Classes in the other directories of section 2.2: drag and drop events from pointer actions (`No
drop event fired`: 69 subtests in 57 files; `No dragend event fired`: 55 in 55 files); dialog
`closedBy` (`expected "any" but got undefined`, 30) and light dismiss; `element click intercepted
error` from the test driver (34, `the-summary-element/interactive-content.html`);
`document.spellCheckCustomDictionary` (77, tentative); `scrollend` events (21); sequential focus
order in tables and lists (54).

## 5. Form APIs in the engine

Page objects are JavaScript in `tools/wasmvm/quickjs/prelude.js` (run by BubblePopJS and stored as
`formal/lean4/L4Factoidal/WasmVM/Hosts/LeanJSRealmData.lean`). The decisions are Lean, through
node queries (`WasmVM/Hosts/DomOps.lean`) and `formal/lean4/L4Factoidal/DOM/` and
`formal/lean4/L4Factoidal/HTML/`. Paths below are under `tools/wasmvm/quickjs/` unless named.

- `HTMLFormElement.submit()`: present, `prelude.js:2017` (no submit event, as specified), plan in
  Lean (`DomOps.lean:841`, op 170).
- `requestSubmit(submitter)`: present, `prelude.js:2018`, with submitter checks.
- `form.elements`: present, `prelude.js:18888`; Lean `DOM/FormControls.lean:42` (`formElements`).
- `form.reset()` and the reset event: present, `prelude.js:2011` and `2027`.
- Form submission, GET: present, `HTML/FormSubmission.lean:240` (`plan`), page and named frame.
- Form submission, POST `application/x-www-form-urlencoded`: partial. The page itself only
  (`DomOps.lean:882`, `pageNavigation`); a POST into a frame is refused (`DomOps.lean:885`).
- Form submission, `multipart/form-data` and `text/plain`: absent (`FormSubmission.lean:236` says
  "not done"). The multipart body encoder exists for `fetch` and XHR
  (`L4Factoidal/Net/Xhr.lean:859`, `formDataBody`).
- `FormData` (constructor from a form, entries, multipart body): present, `prelude.js:6942`; the
  entry list is Lean's (`FormSubmission.lean:86`, `entryList`).
- `formdata` event: present, `prelude.js:19250`.
- `SubmitEvent` and the submit event with `submitter`: present, `prelude.js:1975` and `1990`.
- `input.value`: present, `prelude.js:19109` (value sanitisation in Lean).
- `input.checked`, `defaultChecked`: present, `prelude.js:1955`.
- `input.indeterminate`: present, `prelude.js:19015`.
- `selectionStart`, `selectionEnd`, `setSelectionRange`, `setRangeText`: present,
  `prelude.js:19054` and `19060` and `19069`; arithmetic in Lean (`HTML/TextSelection.lean`).
- `textarea.value`: partial. The setter writes `textContent` (`prelude.js:18978`), so a value
  change changes the default value and the DOM. HTML §4.10.11 keeps a raw value apart from the
  child text (the dirty value flag). Visible failure: `Calling setRangeText should set the value
  dirty flag` (5 subtests).
- `select.options`, `selectedIndex`, `select.value`: present, `prelude.js:18906`, `18928`,
  `18934`; Lean `DOM/FormControls.lean:84` (`optionList`).
- Customizable select (`appearance: base-select`, `selectedcontent`, picker): absent.
- `checkValidity`, `reportValidity`, `validity`, `setCustomValidity`, `willValidate`: present,
  `prelude.js:19170` to `19216`; validity bits from Lean (`DOM/FormValidity.lean:40`).
  `reportValidity` shows no message to the person (it is the same as `checkValidity`).
- `showPicker()`: absent. A stub that always throws (`prelude.js:19163`).
- `input` and `change` events from typing: present, `prelude.js:16198` (`InputEvent`, from the
  host's text commands).
- `input` and `change` events from a checkbox or radio click: present, `prelude.js:2066`.
- Label activation (a click on a `label` clicks its control): present, `prelude.js:2085`, control
  chosen by Lean (node query 13); `label.control` `prelude.js:18892`.
- `dialog.closedBy`: absent (no match in `prelude.js`).
- Drag and drop events from pointer input (`dragstart`, `drop`, `dragend`): absent on the WebDriver
  input path; `DataTransfer` for script use is present (`prelude.js:7064`).

## 6. Work items, ranked by expected WPT subtests per day

The subtest counts are the not-passed subtests of the files named, in run
`20261208T1945Z-wpt-linux-x86_64-gh48145701525a1`. The days are the coordinator's estimates, not
measurements. Some of the not-passed subtests can stay failed for other causes.

1. **Form POST into frames, with all three encodings.** Cause class: missing feature, shown as page
   TIMEOUT. Up to 199 subtests (`form-submission-0`: the three `*.window.html` files, 186, and
   `submit-entity-body.html`, 13), and possibly 34 more (`form-submission-target/rel-*`,
   `form-action-submission*`), in about 1 day. Files:
   `formal/lean4/L4Factoidal/HTML/FormSubmission.lean` (`plan`: multipart with
   `Net.Xhr.formDataBody`, text/plain serializer), `WasmVM/Hosts/DomOps.lean:885` (frame
   navigation with method, body and content type), the frame load in the WPT host and the native
   host (`Hosts/Page.lean`, `labs/demos/foafnaut/native-desktop/src/network.rs`). Theorem to keep:
   `plan_post_http` (a POST goes only to http or https).
2. **`showPicker()` with user activation**, for `input` and `select`. Cause class: missing API
   (stub). About 90 subtests in 1 day. Files: `prelude.js:19163`; activation from
   `WebDriver.Input.activates`; a picker request to the host (no picker drawing needed for the
   tests).
3. **`dialog`: `closedBy`, light dismiss, `requestClose`, centering.** Cause class: missing API
   and layout. Up to 269 subtests in `the-dialog-element`; about 120 in 1 to 2 days (closedBy and
   light dismiss first; `centering.html`, 23, is layout). Files: `prelude.js:19663`, the top layer
   and popover code in `labs/demos/foafnaut/` and `formal/lean4/L4Factoidal/DOM/`.
4. **Drag and drop from pointer actions.** Cause class: missing event sequence. About 190
   subtests (`html/editing/dnd/`: 188 not passed; `uievents/` drag cases) in about 2 days. Files:
   the WebDriver action path (`L4Factoidal/WebDriver/Input`), `prelude.js:7064` (`DataTransfer`
   drag data store in protected and read-only modes).
5. **`textarea` raw value and dirty value flag.** Cause class: wrong semantics. Few WPT subtests
   (about 5 to 10), in less than 1 day, but every page that sets `textarea.value` changes its DOM
   today. Files: `prelude.js:18978`, `DOM/FormControls.lean`. Ranked here for real-site effect.
6. **Customizable `select` (`appearance: base-select`, `selectedcontent`, the picker, `:open`,
   `:checked` on options, `:active-option`).** Cause class: missing feature (CSS and popover).
   About 330 subtests (`customizable-select*` 276, `filterable-select` 11, `css/css-forms/` 46), in 3 or
   more days, about 100 per day. Files: `prelude.js` select section (`18906` on), CSS selector
   matching, the popover code.
7. **Autofocus and sequential focus order.** Cause class: missing feature. About 100 subtests
   (`the-autofocus-attribute` 33, `focusreset` 52 tentative, table and list focus order 54) in
   about 1.5 days. `focusgroup` (326 not passed) is a proposal that Chrome alone ships; it comes
   after. Files: `formal/lean4/L4Factoidal/DOM/Focus.lean`.
8. **JavaScript: `Intl` (Test262).** Not a WPT item. `intl402/` is 91 pass, out of 3,394 files.
   An `Intl` object with `NumberFormat`, `DateTimeFormat`, `Locale`, `Collator` and the non-ISO
   Temporal calendars would raise Test262 from 88.39% towards 94%; it also unblocks WPT pages that
   call `toLocaleString`. Several days. Owner decision needed on the data source (CLDR) before
   work starts.

## 7. How to reproduce these numbers

```
gh api -H "Accept: application/vnd.github.raw" "repos/danbri/factoidal-builds/contents/runs.csv?ref=wpt-scores"
gh api "repos/danbri/factoidal-builds/actions/runs/48145701525/artifacts?per_page=100"
gh api "repos/danbri/factoidal-builds/actions/artifacts/<id>/zip" > a.zip   # wpt-inputs, wpt-shard-*
```

Then sum, for each name with `chrome.json` `c[1] > 0`, `min(PASS subtests, c[1])` over the shard
`results/*.jsonl` (the rule of `tests/browser-wpt/wpt-full.py`), grouped by path prefix. The
Test262 numbers are `totals`, `sections`, `directories` and `top_failures` of
`runs/20261208T1504Z-test262-linux-x86_64-gh48088992895a1/meta.json` on `wpt-scores`.

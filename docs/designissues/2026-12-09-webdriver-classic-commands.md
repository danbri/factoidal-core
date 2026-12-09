# WebDriver classic commands of the engine endpoint (issue 1547)

Tracking: https://github.com/danbri/factoidal-core/issues/1547 (WPT `webdriver/`: WebDriver
classic commands in Lean). Related: https://github.com/danbri/factoidal-core/issues/372 (remote
debugging), https://github.com/danbri/factoidal-core/issues/1386 (BubblePopView endpoint,
screenshots).

## 1. Where each decision is

- `L4Factoidal/WebDriver/Protocol.lean`: routes, sessions, capabilities, timeouts.
- `L4Factoidal/WebDriver/Window.lean`: window handles, New Window, Close Window, Switch To
  Window, Set Window Rect. The engine shows the page of one window; switching to another window
  gives a new document (`switched`).
- `L4Factoidal/WebDriver/Page.lean`: the step of each page command (`Step`), element and shadow
  root references (`toWire`, `fromWire`, `refStale`), the session history (`Doc.visit`,
  `goBack`, `goForward`), frames (`Doc.frames`, `frameArg`), the JavaScript bodies of the checks
  (Element Click, Clear, Send Keys), the script and implicit-wait bounds.
- `L4Factoidal/WebDriver/Cookies.lean`: the cookie commands on the page session's jar.
- `L4Factoidal/WebDriver/Prompts.lean` and `L4Factoidal/HTML/UserPrompts.lean`: user prompts.
- `L4Factoidal/WebDriver/Actions.lean`: Perform Actions parsing and the low-level events.
- `labs/demos/foafnaut/WebScripts.lean` (`webdriverPage`, `webdriverCaptured`,
  `webdriverPrompted`, `webdriverInput`, `webdriverAwait`, `webdriverFindWait`): runs the steps
  on the BubblePopJS page session.
- `tools/wasmvm/quickjs/prelude.js` (`webdriverCall`, `webdriverRun`, `webdriverResult`,
  `webdriverClone`): runs a body that Lean chose, or a client's script, and converts values. It
  decides nothing.

## 2. Mechanisms

- **Scripts.** Execute Script and Execute Async Script run the body as an async function; the
  page's event loop runs in slices of 10 ms of the page clock until the promise settles, at most
  the session's script timeout (`Page.scriptSteps`). The clock is the page's own, so a timer of
  one second costs no second of wall time.
- **Input.** Perform Actions, Release Actions, Element Click and Element Send Keys go to the
  engine's trusted input path (`performInput`, the host's `actions` request). Element origins are
  given as `node:N` (`Page.actionRefs`); they are checked first as known, connected elements.
- **Frames.** Same-origin frames are nodes of the page's arena and share its realm. A frame
  context is the list of frame elements from the innermost; the glue runs with that frame's
  document as `document`. The engine lays out no frame document, so Element Click in a frame is a
  trusted click at the node, with no geometry check. Cross-origin frames are separate sessions and
  are not reached (`no such frame`).
- **User prompts.** `alert`, `confirm` and `prompt` ask Lean (web_api op 212). With a WebDriver
  session the dialog is modal: a page run that opens one with no answer is undone (the held state
  from before the run is kept) and made again with the answers once a command answers it, so the
  script sees the answer at its call. A dialog that a page opens while it loads can not be undone
  in part: the page is loaded again with the answers, unless the answer is the default one the
  page already had.
- **References.** A reference prefix is `w<window>d<document><frames>`; a reference of an earlier
  document of the same window and frame path is stale (`stale element reference`, `detached
  shadow root`), any other unknown one is `no such element`.

## 3. Measuring

`webdriver/tests/classic/` locally: a native build (`labs/demos/foafnaut/build-web-render.sh
--native`), a WPT checkout with `webdriver/`, `tools/`, `resources/`, `common/`, then
`deno run -A tests/browser-wpt/testharness-run.ts --list LIST --jsonl OUT --wptserve
--dangerously-enable-webdriver-endpoint --wpt-root WPT --native-engine LIB` with the 253 names.
One run takes about 15 minutes on 4 vCPUs. Compare two libraries on the same machine and count
the subtests that lost a pass. To see a value inside a wdspec test, put it in an assertion
message: the runner drops pytest's own output.

Results on Linux x86-64, WPT 6bb79b12e9, BubblePopJS (base 791b9705): 877 pass of 3,890 before
this work; 3,245 after the third step (3ced6593); 3,288 after file upload with the option on
(engine b18 of 2026-12-09); the issue has each step.

## 4. Open, with the reason

- `external/` (151): extension commands (WebAuthn, permissions, global privacy control) that the
  endpoint does not route.
- Print Page (41) and screenshots (29): no PDF writer and no picture of the host's frame on this
  endpoint.
- Window states (about 50): maximize, minimize and fullscreen need the page to see the window
  (`screen`, `outerWidth`, `document.hidden`); the screen size is a constant of the glue today.
- File upload: done 2026-12-09 behind `--dangerously-enable-webdriver-file-read` (owner, relayed:
  "2. yes"). Lean decides the paths (`Page.filePaths`: an empty text and more than one path for an
  input with no `multiple` are `invalid argument`), refuses without the token of
  `Risk.webdriverFileRead` (`Page.fileRead`: `unsupported operation`, and no path goes to the
  host), checks the host's read (`Page.filesOf`: a file that is not there, or larger than
  `Page.maxFileBytes`, is `invalid argument`) and appends for `multiple`; the WPT runner reads the
  files (`readFiles`, then the engine action `webdriverFiles`); `Page.setFilesBody` gives them to
  the input and fires `input` and `change`. With the option: `file_upload.py` 17 of 18 (then 18
  of 18 with the next item), `events.py` 5 of 5. Without it, every file upload test answers
  `unsupported operation`. The page's `value` of a file input follows HTML's mode "filename".
- `<input hidden>` was laid out: the user agent sheet's `input { display: inline-block }` won over
  the default of the `hidden` attribute. The sheet now has HTML's
  `[hidden]:not([hidden=until-found i]):not(embed) { display: none }` (a mechanism shared with every
  form control, found by `test_strict_hidden`).
- Cross-origin frames (about 50 across files).

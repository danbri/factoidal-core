# Foafnaut desktop parity acceptance

The baseline is `v0.38.0` (`023a9ce1211b`). The installed comparison is
`v0.40.0` (`937aabdccf2c`). The [migration checklist](20261130-bubblewrap-desktop-ts-checklist.md)
keeps the TypeScript inventory and the historical evidence. Items 15, 17,
20 and 42 were signed off in the preceding audit. The other 44 start open.

Run the old fixture, workflow or interaction on the marked baseline where
possible. Record the app and renderer commits, platform, expected result,
observed result and evidence before closing an item. Reuse the old HTML,
tests and Lean functions. Where a fixture does not exist, record the old
behaviour from source and run a deterministic replay of that behaviour.
An engine test and a visible desktop replay cover different parts of the
contract. Record both when the criterion calls for both.

Port TypeScript policy into Lean, keeping the old code and its fixtures as
references. LWS and HTTP/2 protocol logic belong in Lean. Any exception needs
an explicit instruction in words. For each change list every Rust file
changed, the OS or byte-transfer operation it performs, and the Lean
function that supplies its decision. Record any existing Rust decision found
during the work, including the corresponding migration item.

| # | Baseline entry point or fixture | Pass condition on the packaged native browser |
| ---: | --- | --- |
| 1 | `run_html.ts` wheel dispatch and `scrollBy` | On a Mac trackpad scroll both directions, including momentum and both bounds, then click a link at its new visible position. Replay the oversized link-region fixture, including a click in whitespace. |
| 2 | `run_html.ts` address submit and `navigate` | A bare hostname gains HTTPS and remains visible during a delayed load and redirect. A replacement URL stays visible and only its successful commit enters history. Stop and a failure preserve a usable address field. |
| 3 | `run_html.ts` loading toolbar and `navigate` | A delayed clicked link and typed URL show loading and Stop before the first response. Stop, failure and tab switches leave the right tab and address visible. Late responses cannot overwrite the page. |
| 4 | `run_html.ts` initial window and resize | On an actual Mac display the first window fits the visible area, has usable browser dimensions and puts controls inside it. Resize at 1× and 2× and verify layout and hit positions follow the backing scale. |
| 5 | `run_html.ts` tab creation, switching, closing and title | Use pointer and shortcuts to open and switch two titled tabs. Each restores its own history and scroll. A changed title updates the right tab and window. Closing the active and last tab follows the baseline. |
| 6 | `run_html.ts` link gesture and reopen command | A modifier and a middle click open the expected foreground or background tab. Reopen a closed tab and verify URL, history, title and scroll. Repeat in a visible Mac window. |
| 7 | `run_html.ts` Find and reveal | Find multiple matches, wrap in both directions, reveal an offscreen match, clear on Escape, and switch tabs while a result is pending. The other tab receives no highlights or scroll. |
| 8 | `run_html.ts` `followRoute`, Home and built-ins | Native Home and typed Home select the bundled start page, with no network request. Settings works from trusted chrome and through reload and history. A normal page cannot invoke a Settings-only action. |
| 9 | `run_html.ts` Settings commands and profile | Each baseline setting round-trips through restart and affects the selected behaviour, including zoom, theme, search, scripting, sound and encoding. Provider capability, exact typed consent for guarded modes and the Tor privacy note follow the Lean rules. Tor enablement requires the exact acknowledgement, proxy-side name resolution and verified isolation of the key-holding process from page code. |
| 10 | `native_console.ts` and `run_html.ts` Console | Log from two tabs, trigger errors, open each Console by toolbar and shortcut, and return to its originating document. Check no cross-tab entries, escaped text, deduplication and retention bound. |
| 11 | `native_state.ts`, `browser-state.mjs` and Lean LWS | Bookmarks and history survive restart and checked legacy import. Guest/Guest uses the OS-relative sealed store, with no HTTP(S) or Unix listener and no page RPC. Lean runs the LWS operations through the in-process transport. A configured local or remote pod uses the outbound client and its configured authorisation. |
| 12 | `native_html_document.ts` attachment handling | Click a real attachment. Match bytes and the Lean-selected name, including collisions. Stop a delayed transfer and test timeout, truncation, oversize, unwritable storage and interrupted staging. No partial public file appears. The owning Console identifies the result. |
| 13 | `run_html.ts` save/print and `native_print.ts` | Copy and paste in address and document controls. Save byte-for-byte committed source. Print the baseline sample into a readable PDF and verify cancellation and write errors. |
| 14 | `run_html.ts` built-in page builders and loader | Exercise About, View Source, search, accessibility inspection, graph, SPARQL and Wasm through their usual entries. Check content and history, selected resources and rejection of unauthorised page actions. |
| 16 | `run_html.ts` address, history and key commands | Open an HTTPS fixture, then Back, Forward and Reload with fresh content using buttons and baseline shortcuts. Verify focus restoration and tabs with independent histories. |
| 18 | `native_net.ts` and `native_html_document.ts` redirects | Replay same-origin and cross-origin hops, a redirect loop, timeout, TLS identity failure and a refused response. Check final URL, one history commit, visible failure and recovery. |
| 19 | `native_cookie_save.ts`, `cookiesFor`, shared loader | Check expiry and restart with a compatible profile, public-suffix rejection, request origin and cookie attributes, independent tab loads, and cookies on the baseline page resource types. Compare the observed request headers and live acceptance. |
| 21 | `native_html_fonts.ts`, `serif_font.ts`, start page | Compare chrome and document text with the baseline on both platforms, with bundled fonts, a downloaded face and fallback. Check 1× and 2× backing scale, resize and responsive image reselection. |
| 22 | `native_html_tabs.ts`, session and worker adapters | Two visible tabs have independent scroll, timers, workers, script turns and pending requests. Switch and close while effects are live. Verify delivery or cancellation against the original session and generation. |
| 23 | `native_window.ts`, compositor and existing sweeps | On matched hardware and fixtures record Deno and native startup, first presentation, input, scrolling, frame pacing and memory. Report p50, p95, p99 and worst observed latency and investigate regressions before sign-off. |
| 24 | 0.38.0 WPT and real-page records | Run both marked engines with the same WPT revision, manifests and scorer on Mac and Linux. Report whole-suite totals, the non-encoding result and individual regressions. Repeat the real-page survey in both desktop hosts. |
| 25 | `run_html.ts` `gpuFlush` and `page-gpu.mjs` | WebGL 1 and 2 render the baseline graphic to a visible canvas and return expected readback bytes. Run two pages with different contexts and check replay and readback isolation. Lean validates page commands. |
| 26 | `run_html.ts` `gpuReplay` and WebGPU fixtures | A page obtains an adapter and device, submits the baseline render and compute commands, presents the expected frame and reads back expected bytes. Check device errors and per-document ownership. |
| 27 | `native_html_session.ts` and `page-gpu.mjs` | Canvas 2D draw and readback agree with expected pixels. Compare visible composition after an incremental change and a tab switch, with state and readback isolated. |
| 28 | `run_html.ts` audio turns and activation fixtures | Verify a real Mac gesture starts audible CoreAudio playback and that blocked autoplay stays silent. Confirm expected frame production in the deterministic sink and verify baseline HTML media playback separately. |
| 29 | `run_html.ts` `scriptTurn` and form preparation | Submit baseline GET and POST forms with and without a script. Compare method, URL, encoding and body at the receiver, include 303, cancellation and the expected tab and history behaviour. |
| 30 | `run_html.ts` trusted key phases and click defaults | Capture key down, up, repeat, modifiers, focus release and committed composition in a page. Check cancellation of inert and live links and the baseline rule for script-opened tabs with and without user activation. |
| 31 | `run_html.ts` network effects and `native_net.ts` | Replay fetch, async and sync XHR and WebSocket lifecycle with the baseline fixtures. Check origin and CORS decisions, redirect and refusal, and cancellation on tab closure against the network transcript. |
| 32 | `run_html.ts` `workerFetches`, shared page loader | Classic and baseline module workers load admitted scripts with the right origin and isolated state. Verify first present before delayed images on script-free pages, nested redirected CSS imports and admitted dynamic resource changes. |
| 33 | `run_html.ts` `turn.errors` and Console | Initial, timer and click exceptions appear only in the originating tab’s Console. Both tabs remain interactive and the document can continue after each exception. |
| 34 | `native_html_engine.ts` animation and SVG/SMIL | Replay the baseline time- and click-driven animation cases. Compare visible intermediate and final frames and verify that backgrounding and reduced-motion input match the baseline. |
| 35 | `run_html.ts` accessibility and `native_window.ts` | With VoiceOver read and activate a link and a form control, follow focus, and receive a live announcement. Check the tree and actions are for the current tab and reachable from the actual macOS accessibility surface. |
| 36 | `run_html.ts` `scrollTo` and gesture wheel | Page Up/Down, Home/End and arrows move the viewport as expected. Horizontal trackpad Back/Forward acts once per gesture and ignores incidental horizontal drift during vertical scroll. |
| 37 | `run_html.ts` File/Open and `native_html_document.ts` | Open a local document from the real panel and show its relative assets within the granted directory. Cancel without navigation. Deny an ordinary remote page access to the same local paths. |
| 38 | `native_html_document.ts` EPUB and XML paths | Open a baseline EPUB chapter and XML/XSLT fixture. Compare output and verify Lean admits only the required local stylesheet and relative files. |
| 39 | `run_html.ts` zoom effects and profile | Increase, decrease and reset zoom by supported shortcuts and controls. Measure text geometry at matched scale, verify bounds and persistence, and check that hit targets follow the new layout. |
| 40 | `run_html.ts` title and favicon, document loader | Live changes and fallback appear on the correct tab and window title. The expected admitted icon becomes visible after first presentation and a refused icon stays absent. |
| 41 | `run_html.ts` no-argument start and launch splash | With networking disabled and an empty profile, ordinary CLI and app launch display the original bundled start page with usable test links. An explicit URL still opens its destination. Record initial presentation and reduced-motion behaviour on Mac. |
| 43 | `run_html.ts` `contextPress` and pointer pump | Test right-click, drag and double-click selection in the document and address field. Verify the offered actions, selected text and paste, press feedback, cursor changes and correct link hit after scroll. |
| 44 | `run_html.ts` `followRoute` and `openSystem` | Use a mock platform open effect and a visible confirmation replay. Cancel and reject unsupported schemes with zero effect. Accept an admitted hand-off exactly once. Ordinary website links stay in the browser. |
| 45 | `native_net.ts` transport and HTTP/2 ALPN | Against a controlled endpoint exercise Lean HTTP/2 negotiation, framing, HPACK and multiplexed request/response lifecycle, plus fallback to Lean HTTP/1.1. Demonstrate permitted connection reuse, partitioned DNS caching and site isolation from the transcript. Rust supplies bytes and the existing native TLS interface. |
| 46 | `HostContract/Model.lean` and baseline desktop sweeps | Check actual packaged host calls against the Lean contract on both platforms, including startup, tabs, rendering, input, networking and shutdown. Record theorems and assumptions separately from observed traces. |
| 47 | 0.38.0 launcher/build entries and TypeScript audit | Ordinary Mac and Linux release paths and Mac `--bleeding-edge` select verified native packages. Inspect binaries and build inputs for embedded Deno and obsolete engine selection. Keep Textnaut’s verified renderer path working and record deliberately retained tooling. |
| 48 | `native_html_document.ts` byte decoding and admission | Replay non-UTF-8 CSS and classic scripts, redirected imports, resource refusal, malformed dependency and partial-page recovery. Show bytes enter Lean and Lean returns the decode, admit or refuse and failure dispositions. |

Implementation order starts with the bundled start page and Home, then the
daily controls and the packaged user replays. Evidence-only work can use
the existing packages. Protocol and profile work starts from the current
Lean modules and the previous host’s fixtures.

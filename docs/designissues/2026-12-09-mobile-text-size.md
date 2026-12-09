# Text size on the phones: Settings, the default of pages with no viewport `meta`, and the pinch

Tracking: https://github.com/danbri/factoidal-core/issues/1568 (text size scale in Settings, a
readable default, fast pinch zoom). Related: https://github.com/danbri/factoidal-core/issues/1473
(iOS browser), https://github.com/danbri/factoidal-core/issues/1495 (Android).

Owner, 2026-12-09, verbatim, with three iPhone screenshots of the Project Gutenberg Alice e-text
(`pg11-images.html`): "Default font size in ios browser currently (the Alice etext we link). Then
first page I can actually read. Then a size that feels comfortsble." "Please set ios and moto
settings pages up with a font size scale and a default bassd on this ^^^. Also consider issue that
pinch and stretch for resizing is slow. You have to guess and let go before it eventually redraws
whole page)."

Measured from the screenshots (in the issue): today about 6 pt body text and 110 characters for
each line; first readable about 15 pt and 46 characters; comfortable 17 to 18 pt and 38 characters
(the iOS default body size, Dynamic Type "Large").

## 1. The text size setting

Where: `labs/demos/foafnaut/WebSelection.lean` (section "Text size on a phone"),
`WebState.lean` (`Settings.textSize`, `Settings.siteTextSizes`, `textSizeAnswer`, the profile
actions), `WebShell.desktopSettingsHTML` (the Settings item), `WebRoute.lean` (`text-size` is a
Settings-only command).

- The sizes are the steps of Safari's page zoom: 50, 75, 85, 100, 115, 125, 150, 175, 200, 250 and
  300% (`safariSteps`). A stored size off the steps is read as the nearest step.
- Settings shows `Text size: N%` (the state label form, owner 2026-12-03) as its third item, with
  Smaller, Larger and a link for each step (`foafnaut://text-size/up`, `/down`, `/reset`, `/125`).
  This is the size of a site that has none of its own.
- A pinch on a page sets that website's own size (keyed by host name, as Safari keeps a page zoom
  for each website): the step nearest to the size times the pinch scale (`pinchTextSize`). A size
  equal to the default removes the site's entry.
- The system text size multiplies the chosen size (`osTextPercent`): on iOS the Dynamic Type
  category (Body points of Apple's Human Interface Guidelines "Dynamic Type sizes" over 17), on
  Android `Configuration.fontScale`. The hosts pass the fact only: `bpk_set_os_text_category`
  (`BubblePopView.m`, `UIApplication.preferredContentSizeCategory`, and on
  `UIContentSizeCategoryDidChangeNotification`), `bpk_set_os_font_scale` (`FoafnautActivity.java`
  at start; a font scale change starts the activity again). Store:
  `tools/ios/view-host/src/text_facts.rs`.
- The view host asks the engine for the zoom of the committed page (profile action `textSizeFor`:
  `textScalePercent` at the frame's zoom unit) and keeps the answer until the address, the zoom
  unit, the system facts or the saved sizes change (`BrowserView::text_scale`).

## 2. The default of a page with no viewport `meta` element

Where: `formal/lean4/L4Factoidal/Rendering/Layout.lean` (`Autosize`, `autosizeStyles`,
`autosizeAgain`), `Style.lean` (`text-size-adjust`, `-webkit-text-size-adjust`), and
`labs/demos/foafnaut/WebDocument.lean` (`textAutosizeOn`, `viewportRequest` gives the screen width
as `textAutosize`, `drawMade` runs the second layout).

On an iOS host with Boring mode on, a page with no viewport `meta` is laid out 980 CSS px wide and
scaled to the screen (WebKit `ViewportConfiguration::webpageParameters`; already in
`WebScripts.viewportLayoutWidth`). Its 16 px text is then about 6.6 pt on a 402 pt screen.

Sources read (WebKit `main`, 2026-12-09):

- `Source/WebCore/rendering/RenderBlockFlow.cpp`, `RenderBlockFlow::adjustFontSizes(size,
  visibleWidth)`: a block whose border box is not wider than `visibleWidth` is left alone; in a
  wider block each text whose size times `visibleWidth / blockWidth` is below `size` gets
  `min(size / scale, computed × max(coefficient / log10(computed), 1))`, rounded, if
  `text-size-adjust` is `auto`.
- `Source/WebCore/page/LocalFrameViewLayoutContext.cpp`: `size` is the setting
  `minimumZoomFontSize` and `visibleWidth` the page's `textAutosizingWidth` (the screen width); the
  layout runs again after the sizes change.
- `Source/WTF/Scripts/Preferences/UnifiedWebPreferences.yaml`: `MinimumZoomFontSize` 15,
  `TextAutosizingEnabled` true on iOS. `Source/WebCore/page/SettingsBase.h`: coefficients 1.7 (one
  line) and 1.95 (more lines); "boosted" 2.23125 and 2.48125.

With those numbers the Alice e-text (body margins 10%: a 784 CSS px block) gets text of 26 CSS px,
about 10.7 pt on the screen at the initial scale (0.41): below the owner's "first readable" 15 pt.
So this engine keeps WebKit's structure (only blocks wider than the screen; `text-size-adjust`;
a second layout) and takes the size from the owner's measurement: text of 16 CSS px shows at the
system body size, 17 pt, times the reader's text size. The multiplier is
`bodyPt × layoutWidth / (16 × screenWidth)` (2.59 at 980 / 402). Text larger than 16 px grows by
half a pixel for each pixel above 16 (Blink `TextAutosizer::ComputeAutosizedFontSize`), so headings
stay larger than body text and very large text does not grow. `text-size-adjust: none` (or `100%`)
keeps an element's text; another percentage replaces the multiplier (CSS Mobile Text Size
Adjustment 1 §2).

Not autosized: a page with a viewport `meta` element; Boring mode off; desktop hosts; the layout
differential's captures (`viewportMeta: true`); Android (its host lays pages out at the window
width, so 16 px text is already 16 dp; Chrome's convention of a 980 px layout and autosizing on
Android is not implemented). The layout after a refusal for nesting depth (`draw` of
`layOutDOMIn`) is not autosized.

Cost: a page that is autosized is laid out twice for each layout (not for each frame: a frame on a
kept layout does no layout).

## 3. The pinch

Owner: "You have to guess and let go before it eventually redraws whole page". Before, the hosts
did nothing while the fingers moved; the text zoom changed at the end and the page was laid out
again.

Now (Lean: `WebSelection.pinchScaleLimits`, `pinchPlan`, `pinchTextSize`; the limits come with
every `textSizeFor` answer):

- While the fingers move, the host scales the frame on the screen about the point between the
  fingers at the start, within the engine's limits (the scale that takes the size to 50% and to
  300%). iOS: the view's transform (Core Animation composes it). Android: the `SurfaceView`'s
  scale and pivot (the compositor applies a `SurfaceView`'s transform since Android 7). No engine
  call, no layout, no raster.
- At the end the engine saves the site's size and draws one frame at it. The scale stays until
  that frame is presented (iOS: `kAsyncPresented` after `bpk_pinch_done` says the size changed;
  Android: `PRESENTED` after `pinchDone`), or ends at once when the size did not change, or after
  3 s.
- The browser chrome is in the same surface, so it scales with the page during the gesture.

Records (one JSON line each, standard error on iOS, logcat tag `Foafnaut` on Android):
`bubblepopPinchUpdate` `{ms, gapMs, scale}` for each gesture update (one composited frame);
`bubblepopPinchEnd` `{gestureMs, updates, maxGapMs, scale}`; `bubblepopPinchSettle` `{ms, by}`
(`presented`, `unchanged`, `cancelled`, `timeout`): the time from the end to the new frame;
`bubblepopTextSize` `{pinch, zoomFrom, zoomTo}` from the view host.

## 4. Checks

- Lean `#guard`s: `WebSelection.lean` (steps, OS facts, pinch), `WebState.lean` (stored sizes,
  profile actions), `WebShell.lean` (the Settings item), `WebDocumentTests.lean` (autosizing of a
  page with the Gutenberg CSS at 402 pt and scale 3; unchanged with `text-size-adjust: none`, with
  a viewport `meta`, and with Boring mode off).
- `tools/ios/test_text_autosize.py --lib LIB`: the same layouts through the native engine with the
  bundled fonts; counts characters for each line.
- Rust: `cargo check --lib` of the view host on Linux (with the two Apple-only lines stubbed);
  `text_facts.rs` and `browser_host.rs` unit tests run with the view host's `cargo test` on the Mac.
- Objective-C: `tools/ios/phone.sh host` (clang `-fsyntax-only` on the Mac). Java: `javac` against
  the public `android.jar` of API 16 with a stub activity on Linux; the APK build of
  `tools/android/build-device.sh`.

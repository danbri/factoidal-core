# Mobile chrome: toolbar size, press feedback, input lane, haptics (2026-12-09)

Tracking: https://github.com/danbri/factoidal-core/issues/1609 (toolbar size, position and hide on
scroll; input responsiveness lane; press feedback; haptics).

Owner, 2026-12-09, verbatim (after build f024c1889f on the moto g06 and the iPhone):

> "navigation bar at page top is slightly too small for my screen(s), both moto and ios. In
> settings can we have a size slider after the similar one for fonts? Also a radio button for top
> of page vs bottom of page, and whether it stays on screen vs slides away when scrolling down a
> document, returning when scrolling up?"

> "Also it should have an immediacy of responsiveness. [...] if we have a pool of these thingies
> then there ought to be one at least that is making sure UI is responsive, even if everything
> else (network, cpu etc.) is wedged and busy. Also some visual aspects to interactions - button
> pressing, both in forms and in these UI chrome elements - needs to be more tangible. If the
> underlying platform allows for haptics, those should be an option (again in Settings)."

All decisions are in Lean (CLAUDE.md, "Cross-platform behaviour is written in Lean"). The hosts
pass facts and do OS operations.

## 1. Toolbar size (landed)

- Setting: `WebState.Settings.toolbarSize`, percent, 100 to 200 (`WebShell.toolbarSizeSetting`),
  stored as `foafnaut:toolbarSize` (absent at 100). Command `foafnaut://toolbar-size/N` from
  Settings or the address bar only (`WebRoute.settingsOnly`; theorem
  `WebState.toolbarSizeCommand_untrusted`). Transaction action `toolbarSize`.
- Settings item: the fourth item, after "Text size" (`WebShell.toolbarSettingsHTML`): the state
  label "Toolbar size: N%", Smaller, Larger, one link for each step.
- Drawing: every chrome measure is `k * unit s`, and `unit s` is now
  `toolbarUnit scale toolbarSize`: the backing pixels for one chrome pixel, rounded to a whole
  number (a half goes up). Choice: whole pixels, so the bitmap lettering and the 1-pixel lines stay
  sharp, and no measure of the chrome changes form. Cost of the choice: the steps are coarse.
  Settings offers one step for each whole chrome pixel from the device scale to two times it
  (`toolbarSteps`): scale 3 (iPhone 17 Pro) 100, 133, 166, 200%; scale 2 100, 150, 200%; scale 1
  100, 200%. A size saved on one screen is drawn at the nearest step of another, and the label
  shows the size drawn (`toolbarShown`).
- Theorems: `toolbarUnit_default` (size 100 draws as before), `toolbarUnit_mono` (a larger size
  never draws a smaller chrome pixel).
- Host plumbing: `desktopSettingsRead` and every settings answer carry
  `"toolbar":{"toolbarSize":N}`. native-core `Browser::toolbar` keeps it and puts its fields in
  each `shell`. The phone view host (iOS and Android) and the desktop host set it from the
  answer. The phone Settings request gives `scale` (the chrome's device scale) for the steps. The
  desktop Settings request gives no scale yet, so the desktop offers 100 and 200% only.
- The layout of the page reads `fullHeight`, so a size change lays the page out again with the
  new chrome height, as a theme change does.

## 2. Press feedback (chrome landed; form controls next)

- Cause found: `WebShell` draws a pressed control (`Shell.pressed`, the flat theme's circle, the
  NeXT theme's sunken face) since November, but the native-core `Browser` never put `pressed` in
  the `shell` it sends, and a press down asked for no frame. So on the iPhone, the moto and the
  Rust desktop no chrome button showed a press.
- Fix: `Browser::shell` gives `pressed`; a press down on a control, its release and a cancelled
  touch each set `redraw`. The next frame shows the state.
- Form controls: the default style sheet has `button:active` (`Rendering/Style.lean`) and the
  render request reads `active` (`WebDocument.requestPointer`), but the native hosts send no
  `active` node. Next: the hit of a touch down on the page gives the element, and frames carry it
  until the release.

## 3. Input lane (not started)

Target: a Lean task (dedicated thread) that owns input and the chrome, never waits for page
scripts, page layout, the network or the pod, and gives a changed frame within one frame of a
touch while the page task is busy. Measure: `queuedToActionMs` and the first frame that shows the
response, on a Linux test with the page task kept busy for 2 s, then on both phones.

## 4. Haptics (written; not run on a phone)

- Setting `WebState.Settings.haptics`, off by default (`foafnaut:haptics`). Choice: off, because
  Safari on iOS and Chrome on Android give no haptic on a toolbar tap; the person turns it on.
- Settings item "Haptics: on" / "Haptics: off" after the toolbar size, only when the platform is
  `ios` or `android` (`WebShell.hapticsSettingsHTML`). Command `foafnaut://haptics/on|off|toggle`
  from Settings or the address bar only (`WebState.hapticsCommand_untrusted`).
- Decision: `WebShell.pressHaptic` gives "press" when the setting is on and the control can be
  pressed now (`pressable`); `shellHit` answers it as `haptic`. Theorem `pressHaptic_off`.
- OS operation: native-core `ChromeOutcome::haptic` on a press down; the view host gives the
  host action `{"haptic":"press"}`; iOS plays `UIImpactFeedbackGenerator` (light), Android
  `performHapticFeedback(HapticFeedbackConstants.VIRTUAL_KEY)`. The host action is read at the
  next display tick, so the haptic comes about one frame after the press.

## 5. Toolbar position and hide on scroll (not started)

- Position: the chrome is at the top in each place of `WebDocument` that reads
  `WebShell.height` (chrome layer rows, page offset, scroll indicator, hit tests, the page
  viewport of `shellInfo`). A bottom position changes each of them; it is its own step.
- On scroll: `Settings.classicUI` off already folds the chrome to the domain strip
  (`Shell.collapse`), but only the Deno host sets `collapse`. The phone hosts need a Lean decision
  for the collapse from the scroll direction.
- Boring mode follows the platform default: Safari on iOS (bottom bar, compact on scroll down),
  Chrome on Android (top bar, hides on scroll down).

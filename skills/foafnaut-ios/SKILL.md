---
name: foafnaut-ios
description: Build and inspect the Foafnaut iOS toolchain, generated engine C, and UIKit host. Covers Xcode Simulator setup, target triples, the UIKit probe, current link boundary, BubblePopView design, and the checks required before calling an iOS browser build usable. Read before iOS or iPadOS work on Foafnaut or BubblePopKit.
---

# Foafnaut for iOS

Tracking: [core issue 1337](https://github.com/danbri/factoidal-core/issues/1337) for the Foafnaut host and BubblePopView. The wider native Lean library is in [Factoidal issue 1198](https://github.com/danbri/factoidal/issues/1198).

Read [`skills/foafnaut/AGENT-BRIEF.md`](../foafnaut/AGENT-BRIEF.md), [`skills/foafnaut/SKILL.md`](../foafnaut/SKILL.md), and [`skills/local-lean-rules/SKILL.md`](../local-lean-rules/SKILL.md) first. Follow the repository's shared-Mac build lock and disk rules. Never run a Lake command outside `formal/lean4/`.

## Goal (owner, 2026-12-03)

The whole Foafnaut browser on iOS and iPadOS is a major goal. Owner, verbatim: "YES, entire Foafnaut browser running on iOS and iPadOS is (and was) always a MAJOR GOAL." The ident animation app (BubblePopView with one bundled page) is the first experimental app. Its purposes: to find the problems of Apple's developer tools and developer program, and to make iOS builds part of the regular routine. Mobile is touch-first and is not the desktop browser with functions removed. Motion must be fluid, and a result for a phone reports heat and energy with the frame times. Both owner statements in full: `CLAUDE.md`, "Foafnaut on iOS and iPadOS is a major goal".

The gap from the test app to the browser, the request fields of the two Rust hosts side by side, which speed work holds for all pages, and the proposed stages: [`docs/designissues/2026-12-03-foafnaut-ios-browser-foundation.md`](../../docs/designissues/2026-12-03-foafnaut-ios-browser-foundation.md).

## Boundary

BubblePopKit decides how web content is parsed, routed, laid out, hit-tested and executed. BubblePopJS and BubblePopWASM execute page code. UIKit owns the application and view lifecycle, forwards user input, supplies the viewport and presents output from the engine. The host must not add browser policy or draw page content itself.

The existing native desktop host is not the iOS host. It assumes AppKit or Linux windows and has no UIKit lifecycle. Its desktop file chooser and popup APIs also do not have iOS implementations.

`wgpu` 29.0.4 compiled its Metal dependencies for the iOS Simulator. It can use the existing Lean render plan and WGSL with a UIKit-backed surface. There is no measured reason to add a separate Metal renderer plug-in. Confirm surface and presentation integration in the app before claiming it works.

## Xcode setup and UIKit probe

The verified machine had Xcode 27.2, an iOS 27.2 SDK, and an iOS 27.2 Simulator runtime. Check the active Xcode and SDKs:

```sh
xcodebuild -version
xcrun --sdk iphonesimulator --show-sdk-path
xcrun --sdk iphoneos --show-sdk-path
xcrun simctl list runtimes
xcrun simctl list devices available
```

If the first Xcode setup is incomplete, run `sudo xcodebuild -runFirstLaunch` in Terminal and enter the Mac administrator password. If the Simulator runtime is missing, use Xcode Settings → Platforms to install an iOS Simulator runtime. `open -a Simulator` may fail when Xcode was installed without the separate Simulator app bundle; Xcode's Open Developer Tool → Device Hub can show and launch a simulator. `simctl` can also boot and launch one from Terminal.

No Apple Developer membership is needed to build or run the unsigned UIKit probe in Simulator. Physical-device installation needs signing and provisioning.

The committed UIKit-only probe is a toolchain check, not Foafnaut. Build both SDK variants into fresh output directories:

```sh
tools/ios/build-probe.sh --check
tools/ios/build-probe.sh iphonesimulator /tmp/foafnaut-ios-simulator
tools/ios/build-probe.sh iphoneos /tmp/foafnaut-ios-device
```

The probe targets arm64 and iOS 18.0. It validates the plist and Mach-O platform. To launch in a simulator, choose an available device identifier from `simctl list devices available`:

```sh
UDID='simulator-device-identifier'
xcrun simctl bootstatus "$UDID" -b
xcrun simctl install "$UDID" "/tmp/foafnaut-ios-simulator/Foafnaut iOS Probe.app"
xcrun simctl launch "$UDID" org.factoidal.foafnaut.ios-probe
```

The probe was installed and shown on an iPhone Duo Simulator running iOS 27.2. This only proves UIKit startup and SDK linkage.

## Engine compilation status

Install the Rust standard-library targets for BubbleWrap only when building the Rust layer:

```sh
rustup target add aarch64-apple-ios-sim aarch64-apple-ios
```

The renderer source build ran `labs/demos/foafnaut/build-web-render.sh --source-only` under the shared Lean lock. It passed its 820-job and 649-job Lake builds, C generation and renderer checks. All `lake` commands used `formal/lean4/` as the working directory.

The generated engine C dependency closure compiled for arm64 iOS Simulator. It included renderer modules, the C shim and HACL* code. `audio_sink.c` required `-DL4_AUDIO_NO_DEVICE` because the iOS SDK does not provide the desktop CoreAudio header used by that implementation. The resulting 703-object archive is temporary build evidence, not a committed library:

`/private/tmp/factoidal-1198-ios-sdk-check/simulator/libweb-render-c-objects.a`

`lipo` reported arm64. `vtool` reported `IOSSIMULATOR`, minimum iOS 18.0 and SDK 27.2. The archive does not include target builds of Lean `Init`, `Std`, the Lean runtime or allocator. It cannot yet link to an app. It also has no UIKit view bridge, GPU surface integration, page navigation, networking or audio output. Do not describe it as a native browser build.

The current native desktop Rust crate does not compile as an iOS app. Its platform-specific window and UI code has no UIKit implementation. The successful `wgpu` dependency compilation proves only that its Metal backend dependencies build for the target.

## BubblePopView sequence

Use one BubblePopKit session per view. Keep the raw engine JSON ABI and GPU handles private. Start with:

1. Build target-matched Lean `Init`, `Std`, runtime and allocator libraries for Simulator and device.
2. Link the existing renderer/session C ABI into a UIKit test app.
3. Add a UIView or CAMetalLayer presentation path that consumes Lean-produced rendering output.
4. Forward input and viewport changes to the session. UIKit owns the view lifecycle; Lean retains browser decisions.
5. Test an offline HTML fixture: initial render, resize, touch scrolling, link activation, destruction during load, and isolation of two views.
6. Add network navigation after those offline lifecycle checks pass.
7. Package and sign for physical iPhone and iPad testing. Record device model and iOS version.

The public API can begin with navigation, supplied HTML plus a base URL, stop, and delegate events for commit, completion and failure. Add history and script evaluation only after their lifecycle and resource rules have tests.

## Browser chrome on iOS (issue 1473)

The engine decides every item and draws every menu (owner, 2026-12-07: "Lean, so it is portable.
We can do more native later."). Long press (0.5 s): `bpk_view_context_menu` asks the engine to
open its touch menu (`shellPopup` `open`, link from `nativeLinkHit`; `WebShell.openPopup`), which
Lean draws over the page (`popupNodes`; a frame with it open is a plain frame, not a layers frame).
The taps that follow go through `bpk_view_input` and `shellHit` (`popupAction`); a tap outside or
Escape closes it (`hit_popup`: no tap reaches the page while it is shown). A row that needs the
platform sets input bit 256; `bpk_view_host_action` gives `{"copy"}` (UIPasteboard) or `{"share"}`
(UIActivityViewController). Tabs: one engine session per tab (`view-host/src/tabs.rs`); the tabs
control opens the engine's list of tabs, the same touch menu (`shellPopup` `tabs`), whose rows give
tab changes. No `UIAlertController` is left in `BubblePopView.m`. Bookmarks,
history and Settings: the engine's profile in `<Application Support>/Foafnaut/profile.json`
(`view-host/src/profile.rs`; record: section 10 of
`docs/designissues/2026-11-08-browser-state-lws.md`). Settings, "Bookmarks pod": the address is
checked in Lean (`WebState.podAddress`); a bearer token goes from the Settings form to the app's
Keychain (host action `podToken`, `bpk_view_set_pod_token` at start), never to the profile file
or a console line. With a pod address, bookmarks and history are kept in the pod
(https://github.com/danbri/factoidal-core/issues/1500; record section 3c of
`docs/designissues/2026-12-03-foafnaut-ios-browser-foundation.md`): each `stateProfile` carries the
device's copy of the pod (`pod.json`, Lean's `WebState.PodCopy`); a change goes to the copy, queued;
the display link calls `bpk_view_poll_pod` at most every 0.5 s, Lean says when a sync is due
(`podDue`: a bookmark at once, history in batches of 10 visits or after 5 minutes, a failure waits
30 s doubled to 10 minutes), and the sync runs on its own thread (`view-host/src/pod.rs`, loop
`native-core` `pod::run_sync`) through the socket, HTTP and TLS code of page loads. Lean
(`WebPod.lean`) builds each request with the project's LWS client and refuses any URL that is not
under the pod address (`emitWire_under`) or not https (http only on the local network). Console
lines: `bubblepopPodWire` (method, URL without query, status, bytes, ms) and `bubblepopPod` (job,
fact, ms); never a header, a body or the token. Test against `factoidal lws-serve` with the real
engine: `tools/ios/test_pod_sync.py --lib .../libweb-render.so`. Tests:
`tools/ios/test_start_request.py --runtime`. The Objective-C is not compiled by any Linux gate: run the Mac syntax check (trap 16).

Paste (owner, 2026-12-07: "well I can't paste your giant url into the textarea, maybe we should
fix that too?"). Cause: the address menu of Lean (`copyAddress`, `pasteGo`) opened only from a
`shellHit` with `how` "hold", which no iOS input sent; the iOS clipboard was a Rust string
(`MemoryClipboard`), never `UIPasteboard`; `IosHost::command_key` answered none, so Command-V did
nothing; and `maxAddress` (2,048) refused a longer paste. Now, all decided in Lean
(`WebShell.openFieldPopup`, `fieldEditRows`, `fieldAction`, `Shell.placeTouch`): a long press on
the field that has not the focus gives "Paste and Go" and "Copy" (Safari); a long press, or a tap
on the caret or inside a selection that is not the whole address, in the focused field gives the
edit menu (Cut, Copy, Paste, Select All as they apply; no title, as UIKit's). The tap after the
focusing tap (all selected) still places the caret. Command-A, C, V, X and Z reach the view as
`selectAll:`, `copy:`, `paste:`, `cut:` (`canPerformAction:withSender:`), which send the same key
facts to the engine (`WebHistory.keyCommand` gives iOS the macOS keys). The view reads
`UIPasteboard` in one place only: the host action `{"paste":"paste"|"pasteGo"}`, then
`bpk_view_paste` gives the text back (iOS shows the person a paste notice at each read; the
native-core `Clipboard::defers_read`). `maxAddress` is 8,192. Tests: `test_start_request.py
--runtime` (`command_v_asks_for_the_pasteboard...`, `paste_and_go...`,
`a_tap_on_the_caret_opens_the_edit_menu...`), the `#guard`s after "Address field menus" in
`WebShell.lean`. Not yet run on a phone.

DNS failure reason: a resolve wire that fails gives the engine `addresses: []`;
`PageFetch.onAnswer` gave every resolve refusal the text "refused: the name resolves to a
special-purpose address", so a lookup failure ("nodename nor servname provided") was shown as
that refusal. `PageFetch.resolveFailure` now gives "network error: the name did not resolve to an
address", a localhost refusal, or the special-purpose refusal.

Load progress and duplicate loads (owner, 2026-12-07: "we have some kind of v thin dotted progress
bar under the address field. It should be more conventional"; two loads of one page 1 s apart
both fetched 3.9 MB). The rail under the chrome is a solid accent bar to `WebShell.loadPermille`
of the width while a page loads (WebKit `ProgressTracker`: starts at 0.1, only moves forward),
from the host's facts (`Background::progress`: elapsed time, document done, subresources started
and done; `loadProgress` of the shell); `bpk_view_poll_navigation` asks for a frame when a fact
changes. Reload is Stop while loading. A finger down on a link draws Safari's tap highlight (black
at 0.4, `linkPressNodes`; the link's `box` from `nativeLinkHit`); such a frame is a plain frame
(`drawsOverPage`). A second start of the address in flight is ignored
(`WebShell.navigationDuplicate`, asked with `ignoreDuplicate` by `begin_navigation_once`); a newer
navigation drops the old `Background`, which cancels it: no new wire starts
(`load_cancelled` in `network::transfer` and the subresource transport). Test:
`a_second_tap_is_ignored_and_a_new_address_cancels_the_fetches_of_the_old_load` (counts fetches).
Not done: the fade of the full bar at commit (the bar goes at commit).

Offline page (owner, 2026-12-07: "We will use it, as Chrome use theirs, for when the browser is
offline."): Particle Rex, the owner's game, in `tools/ios/pages/particle-rex` (index, Silkscreen
fonts, `PROVENANCE.md` with the hashes and the edits: one `particleRex fps=...` console line each
5 s). The app bundles the folder as `particle-rex` (Xcode phase "Bundle offline page", copied by
`build_device_lib.py`) and gives it with `bpk_view_set_offline_page`. Lean decides: a failed network
load with no HTTP response and a transport fact `dns`, `refused`, `reset`, `timeout`, `unreachable`
or `offline` (`network.rs` `wire_fact`) shows `foafnaut://offline` (`WebShell.navigationOffline`,
op `navigationFailure`); a 4xx or 5xx, a TLS refusal or a policy refusal does not. The document URL
is `foafnaut://offline` (its stylesheet and fonts load from the folder, `offline_page.rs`); the
address field, the history entry and reload keep the failed address, and `loadFailed` stays true.
Typing `foafnaut://offline` shows it with no network. Tests: `tools/ios/test_start_request.py
--runtime` (`a_server_that_cannot_be_reached_shows_the_offline_page_under_the_failed_address`).
Pixel check on Linux: `python3 tools/ios/test_offline_page_draws.py --lib LIB [--png DIR]` (also run by `tools/ios/test_start_request.py --lib LIB`) (the view host's engine requests: `inspect`, the folder's stylesheet, `fontFaces`, the fonts, the script session, turns, a `render` with no `layers`; the frame at 2 s must not be one colour; trap 10). The desktop host does not show it yet. Linux `cargo check --target aarch64-apple-ios` of the view
host needs no Mac: `SDKROOT=<an empty folder with usr/include> IPHONEOS_DEPLOYMENT_TARGET=17.0
CC_aarch64_apple_ios=clang AR_aarch64_apple_ios=llvm-ar` (ring's build script asks `xcrun` for
the SDK otherwise). Since ring 0.17.14 compiles its C there, the folder's `usr/include` also needs
a `TargetConditionals.h` (`TARGET_OS_IPHONE 1`, `TARGET_OS_OSX 0`, ...) and C library headers
(`assert.h`, `string.h`: links to the Android NDK sysroot's `usr/include` work); an empty folder
fails with "'TargetConditionals.h' file not found" (2026-12-07). The objects are only checked,
never linked.

Address field taps (owner, 2026-12-07: "allow a double or triple ... in url bar to select-All"):
the view passes `UITouch.tapCount` as `flags` of a touch down or up (`bpk_view_input`), the host
puts it in bits 8 to 15 of the event, and `native-core` sends it to `shellPlace` as `clicks`;
Lean decides (`WebShell.Shell.placeClicks`): the tap that focuses the field selects all, then 1
tap places the caret, 2 select a word, 3 select all (iOS Safari; Firefox does the same with
clicks).

Scroll and fling: the view measures the finger only. A pan sends its movement
(`bpk_view_scroll_by`); the release sends the recognizer's speed (`bpk_view_fling_start`) and each
display tick sends its `targetTimestamp` (`bpk_view_fling_step`); the engine ops `flingStart` and
`flingStep` (`WebHistory.flingStep`) decide the motion, the end and the bounce at an edge. Do not
add arithmetic on the motion to `BubblePopView.m`; `test_start_request.py` fails if a decay rate,
a stop speed or `_flingVelocity` comes back. Linux measure of a fling:
`replay-frame-loop.py --wheel --native-links --composite --step 16 --pace --fling -3` (record
section 14.1 of `docs/designissues/2026-12-03-gpu-compositor-layers.md`).

## Physical iPhone: traps that cost time

Each item cost a round trip with the owner on 2026-12-02 or 2026-12-03.

1. **Developer trust after the last app is deleted.** With a personal team (free Apple
   Development certificate), deleting the last app of that developer removes the trust on the
   phone. The next install succeeds, but every launch fails with `FBSOpenApplicationErrorDomain`,
   reason `Security ("... invalid code signature, inadequate entitlements or its profile has not
   been explicitly trusted by the user")`. Signing again on the Mac does not help. The owner must
   open Settings → General → VPN & Device Management → "Apple Development: …" → Trust. **The
   dialog makes "Cancel" the bold default button; "Trust" is the other one.** Tell the owner this
   before they open it. Check the Mac side first with `codesign -dv` (certificate, team) and
   `strings embedded.mobileprovision` (expiry date, device UDID); do not query the keychain or
   `security cms` (the Mac refuses a cloud session access to its credential store). A personal-team
   profile is valid for 7 days.
2. **A locked phone.** `devicectl device process launch` fails with reason `Locked`. Ask the owner
   to unlock, then launch again. A launch with `--console --terminate-existing` restarts the app,
   so tell the owner before it closes the app they are using.
3. **Lean thread stack.** The Lean runtime asks for a 1 GB stack for each new thread on 64-bit
   systems (`lthread` in `src/runtime/thread.cpp`); iOS refuses it, and the first dedicated task
   (the real-time `AudioContext` render task) aborts the app with `lean::exception: failed to
   create thread`. The `lean` program reads `LEAN_STACK_SIZE_KB`; a library does not. The host
   must call `lean_internal_set_thread_stack_size` before the first session (BubblePopView: 64 MB).
4. **Audio sink on iOS.** `audio_sink.c` uses RemoteIO, not the macOS AudioObject API. Compile it
   without `-DL4_AUDIO_NO_DEVICE` for a device build with sound, and link `AudioToolbox` and
   `AVFoundation`. The host sets up `AVAudioSession` (category Playback) and gives the rate and
   latency in `FOAFNAUT_AUDIO_RATE` and `FOAFNAUT_AUDIO_LATENCY`. A page starts sound only after
   user activation: a tap, forwarded as WebDriver pointer actions on source `touch1`.
5. **Background commands on the Mac stop at 30 minutes.** A full `build-web-render.sh --native`
   plus the iOS compile of all 706 C files (11 minutes at `-O2`, 6 jobs) does not fit. Compile again
   for iOS only the C files newer than their objects of the last device build, and keep the rest
   (`tools/ios/build-device.sh engine` does this; 60 files took 58 s on 2026-12-03).
6. **A page with percentage height on `html` and `body`** draws its full-height SVG short, and a
   tap lands on the HTML element
   ([core issue 1368](https://github.com/danbri/factoidal-core/issues/1368)). Page copies used on
   the phone add `height:100vh`.
7. **Safe area.** A view that fills the window puts the top 62 points of the page under the
   status bar and the Dynamic Island, and the bottom 34 points under the home indicator (iPhone,
   402x874 points). The owner saw "no top". The host pins BubblePopView to the safe-area layout
   guide (`tools/ios/Probe.m`, branch `wip/ios-audio` 68c88fc6); the engine viewport is then
   402x778 CSS px. Check the `{"bubblepopView":...}` console line (bounds, insets, scale), and
   the window snapshot that the app writes to `Documents/window.png` (copy it with
   `tools/ios/perf/pull-window.sh NAME`, which runs
   `xcrun devicectl device copy from --domain-type appDataContainer`; the device id comes from
   the environment variable `BUBBLEPOP_DEVICE`, never from a file in the repository).
8. **The page in the app bundle is an input of the build.** Take `FirstPage.html` from the
   repository at the commit of the build (`tools/ios/pages/`), not from a folder of the Mac, and
   compare its SHA-256 with the repository file before a run. Cost, 2026-12-03: builds 3 and 4
   copied the page from a temporary folder of the Mac. That file was older than
   `tools/ios/pages/foafnaut-ident-sound-noconv.html` and had no call that starts the sound at
   load. The owner heard no sound until a tap, in two builds, and the first-play frame rates of
   those builds are for a page with no running sound context (frame path record, section 9.12).
9. **A frame rate is for one state of the page.** Measure each state: first play, after a tap,
   with a sound context running, during a touch. On 2026-12-03 the first play ran at 36 frames
   per second and the replay after a tap at 3 to 13: a running sound context asks the host for a
   script turn each 25 ms, and each turn computed a layout. Read `turns` and
   `presentationMsMean` in the one-second record for each state; a state with one turn for each
   render call is on the slow path. A run with a touch needs a person today; scripted touches on
   the phone are stage 0 of
   [core issue 1386](https://github.com/danbri/factoidal-core/issues/1386) (remote debugging and
   automation for BubblePopView; record
   [`docs/designissues/2026-12-03-remote-debugging-for-bubblepopview.md`](../../docs/designissues/2026-12-03-remote-debugging-for-bubblepopview.md)).
10. **Report a run by time window, not by one median.** Build 6 had a median of 55.7 frames per
    second for the run, 4.3 in the first 5 s and 27.6 from 5 to 20 s (frame path record, section
    9.13). Give the rate for each part of the page's timeline (start, story, idle motion), the
    lowest seconds with their engine time, and the longest frame of a second.
11. **A test option changes more than its own number.** In the runs of 2026-12-03 the same app
    had 25 sound underruns with no option, 39 with `-BubblePopFrameStats 1` (and the sound
    started about 11 s late), and 638 with `-BubblePopAnimationScale 0`. Compare two builds only
    with the same options, and read the sound counters (`played`, underruns, silent frames) of
    each run, not only its frame rate.
12. **A command on the Mac from a cloud session waits for the owner's approval, and the wait ends
    after 30 minutes with no run.** When the owner is at the phone, do the fetch, the review
    diffs, the apply, the build and the runs in one sitting, and say before each run what it
    shows. When an approval times out, stop Mac calls, do the cloud work, and tell the owner
    which call did not run.
    Which commands wait (measured 2026-12-04, phone builds 10 and 11): the Mac's Claude Code reads
    each command line. A line of plain commands joined with `;` or `&&`, with every path and id
    written literally, runs with no person ("approved by the auto-mode classifier"): fetch,
    `rev-parse`, a `git diff --raw` to a file under `/private/tmp`, `wc`, `grep -c`, a `/bin/bash`
    run of a script under `/private/tmp`, and a file written under `/private/tmp`. A line with
    `$(...)`, a shell variable or a loop can need a person. Cost: before phone build 11 the diff
    command had three `$(...)` counts in `echo` lines; the owner was asleep, the call waited 30
    minutes and did not run. The same commands without `$(...)` ran at once. Put counts and
    loops in a script under `/private/tmp`, or use one plain command for each count.
    A script that waits for an event and then acts on the phone also needs a person: on
    2026-12-04 the phone was locked when the runs of build 11 started (the owner had used the
    phone to read the session, then put it down), and the background start of a script that
    waits for the unlock and then starts the runs waited 30 minutes and did not run. Do the wait
    in the cloud session: a timer there, the plain lock state read on the Mac at intervals (it
    runs with no person), then the proven runs command. The phone that runs the tests is also
    the owner's reading device: between "unlocked" and the launch a run can be refused, and a
    launch takes the screen from the owner. Say before the build that the phone must stay
    unlocked on a table until the runs end, and give the time of the end.
    The filtered `git diff --raw` with the long pathspec list (the second review output of a
    commit) needs a person each time: for phone build 11 a person approved it at a prompt; for
    phone build 12 (2026-12-04, owner asleep) it waited 30 minutes and did not run, so the commit
    could not be applied on the Mac. A commit that must be built while the owner is away is
    fetched and shown (id and both outputs) before the owner leaves. A commit made later waits
    for the owner: say so in the status, and do not send the command again.
13. **A touch during a run changes the run.** A tap starts the page again (a second sound graph,
    the animation from its start), and one touch event costs 0.2 to 2.3 s of script turn. On
    2026-12-03 three of five runs had a touch and their later parts were not usable. Ask for the
    phone to lie on a table, and read the touch warning of `tools/ios/perf/phone-records.py`
    before you use a run.
14. **A new path behind a launch option can turn itself off.** The host turned compositor layers
    off for the session after one refused texture, with one console line
    (`composite frame refused, layers off for this session`). Search the console for `refused`
    and `failed`, and read the count of frames that took the new path, before the frame rate.
15. **Use a scripted tap, not a finger, to measure a touch.** `-BubblePopTaps "200,400@30000"`
    sends one tap 30 s after start (console line `{"bubblepopTaps":...}`, touch records with
    `scripted:true`). A finger touch has no fixed time and can come in a run that must have
    none. First use 2026-12-03: touch down 1,736 ms with 9 layouts, touch up 37 ms.
16. **The first compile of the host's Objective-C is on the Mac.** No Linux gate compiles
    `BubblePopView.m`, `Probe.m` or a header that they import: the cloud container has no iOS
    SDK, and a test that needs a Mac prints SKIP there. On 2026-12-04 the frozen commit of phone
    build 13 (073ae2d6c) passed every Linux gate and stopped in the Mac precheck after 23 s:
    `BubblePopThreads.h` called `pthread_main_thread_np`, which the public iOS SDK does not
    declare. Cost: a new commit (af8dd79c8), a second review prompt for the owner, and about 8
    minutes with the owner at the phone. Rules:
    - When a candidate is frozen, and before the owner gets the review prompt, do the host
      syntax check on the Mac from the commit id. Write the host source files with
      `git show SHA:tools/ios/FILE` into a new folder under `/private/tmp` (no checkout, and only
      the files that the two host files import), then for `BubblePopView.m` and `Probe.m`:
      `xcrun --sdk iphoneos clang -fsyntax-only -fobjc-arc -Wall -Wextra -target
      arm64-apple-ios18.0 -DBUBBLEPOP_VIEW_PROBE -I DIR DIR/FILE`. The commands have no `$(...)`
      and run with no person. Coordinator's reading, not the owner's words: this check compiles
      source text and runs no code of the commit, so it can go before the review; the owner
      still sees the commit id and both review outputs before a file goes into the build tree
      and before code of the commit runs (the Mac tests, the build).
    - After the review, run the Mac tests of the changed host headers before the long build
      step (`python3 tools/ios/test_thread_cpu.py` compiles and runs `test_thread_cpu.m` on a
      Mac).
    - A test line that prints SKIP on Linux is a check that did not run. The report of a gate
      set names each skipped test and the machine that must run it.
    - A host header calls only functions that the public SDK declares. The suffix `_np` does not
      show that: find the declaration in the SDK headers on the Mac before you use the function.
17. **A phone build has a version record on the day of its runs.** The owner judges a build on
    the phone, so the build must be found again. On 2026-12-04, after the first two runs of
    build 13, the owner had to ask (verbatim): "make sure we know which version made it! and
    tagged and merged to main". Rule: the report of a phone run starts with the full commit id;
    the same id goes into the result entry of `CLAUDE.md` and into the record section; the
    branch `wip/ios-build-N` is kept at that commit; the commit is on `main` before the report.
    A cloud session cannot write a tag (`git push` of a tag: HTTP 403; the REST API refuses the
    write): give the owner the tag command in a code block and say in the record that the tag
    is not made.
18. **The order of the runs and their options are part of the measurement.** In build 13 the two
    runs with `-BubblePopMemoryOwners 1` were also the first two runs after the install. Both
    had a frame of 414 to 474 ms in the first 2 s; the other five runs had 168 to 202 ms. Those
    runs cannot say if the option or the first launches after an install is the cause. Rule: a
    run list changes one thing between two runs that are compared; the first run after an
    install is the default launch with only the records that the comparison needs; the list
    says for each run what it shows (`tools/ios/perf/build-14-runs.txt` is the model).
19. **The time estimate of a build chain comes from the log of the last chain.** For build 13 the
    coordinator told the owner 35 minutes, from build 11; the chain took 10 min 27 s with the
    build caches (apply 3 s, precheck 8 s, Lean source 6 min 34 s, device build 3 min 20 s, app
    6 s, install 16 s), and the runs started before the time that the owner was given. Rule:
    read the step times with `status` of the last chain's script before you give a time, and
    tell the owner that the runs start when the install ends.
20. **A failed network load on the phone must say why, and the engine must see the raw error.**
    On 2026-12-07 (build 257debf84) the owner turned Wi-Fi and cellular off and opened w3.org:
    the chrome showed "Load failed", not the offline page; the typed `foafnaut://offline` did
    nothing at all. Causes: (a) `native-core` `route_destination` kept a list of nine built-in
    page names and dropped `offline` and `app` with no error; (b) the host gave the engine only
    a fact named from Rust's `std::io::ErrorKind`. Rust gives some Darwin socket errors as
    `Uncategorized` (`EHOSTDOWN` 64; on Linux 112), and a `getaddrinfo` failure that is not on
    the engine's DNS wire as `Uncategorized` with the text "failed to lookup address
    information" (EAI_NONAME, EAI_AGAIN, EAI_NODATA have no error number). The device run gave
    no console lines that named the class. Fix: the host gives the fact, the raw number and its
    family (`wire_fact.rs`: `darwin`, `linux`); the engine classes the number
    (`WebShell.errnoTransport`: Darwin ENETDOWN 50, ENETUNREACH 51, EHOSTDOWN 64, EHOSTUNREACH
    65, ECONNREFUSED 61, ETIMEDOUT 60, ENOTCONN 57, ECONNRESET 54; the Linux numbers likewise);
    each failed wire writes `bubblepopNetwork` `wireFailed` (error, debug form, fact, errno),
    each failed transfer `transferFailed`, each failed navigation `bubblepopBrowser`
    `loadFailure` with the engine's class and `offline`. Rule: a new host failure path writes
    one console line with the class and the raw error, and a test gives each error form
    (`wire_fact::tests`, `#guard`s of `navigationTransport`). Not measured on the phone yet: the
    exact error that iOS gives with no network; read it from the next run's `wireFailed` line.
21. **A page text control needs its own paste and select path; typing is not enough.** On
    2026-12-08 (build 7f0a13dce9) the owner could type in the Settings pod field ("Although I can
    type in there, I cannot paste or select") but had no way to paste the pod address. Causes:
    (a) a long press on the page asked the engine only for a link menu (`shellPopup` with no
    link: `handled` false), and the engine's edit menu was for the address field only; (b)
    UIKit's `paste:` and `selectAll:` reach the view only from a hardware keyboard, since the
    view shows no UIKit edit menu; (c) UITextInput's `replaceRange:withText:` and
    `setMarkedText:` (dictation, input methods, text replacement) went to
    `bpk_view_address_select`, which does nothing while the address field has not the focus, so
    that text was dropped; (d) the Android host had no `{"paste":MODE}` host action. Fix (issue
    https://github.com/danbri/factoidal-core/issues/1518): the frame loop gives the long press the
    fact `textEntry` (`crate::context_menu`, `Browser::open_popup`); Lean opens the control's edit
    menu (`WebShell.pageEditRows`: Select All, Paste; `pagePopupAccepts`); a row gives
    `popupAction` `pageEdit`, which the frame loop does (`FrameLoop::page_text_edit`): Paste is
    the host action `{"paste":"page"}` (the app reads the pasteboard, `bpk_async_paste` or the
    Android `BubblePopNative.paste` gives it to `bpk_loop_paste`), Select All is Command-A for the
    control. Command-A or Control-A in a text control did nothing before; it is now the
    `selectall` text command (`DOM.Editing.TextKeys.isSelectAllKey`). Typing on iOS goes through
    the same `bpk_loop_key` route as Android and writes the same `bubblepopText` records; the
    engine time of one typed key at the iPhone viewport (1206x2622, zoom 300) is median 3.0 ms,
    max 7.3 ms on Linux (30 keys, `test_page_text_input.py` INFO line). `async_view.rs` types a UITextInput replacement into the page control while it has
    the keyboard, and BubblePopView.m keeps an input method's composition for a page control
    (`_pageMarkedText`) until `unmarkText`. Expected failure: Cut and Copy of the control's
    selection, a caret placed by touch inside its text (`tools/ios/test_page_text_input.py`, case
    10). The menu opens for a long press anywhere on the page while a control has the focus, not
    only on the control: the shell does not know the control's box. Tests:
    `test_start_request.py --runtime`
    (`a_long_press_with_a_focused_page_control_opens_its_edit_menu...`), `test_page_text_input.py
    --lib LIB` (case 10), the `#guard`s after "The edit menu of a page text control" in
    `WebShell.lean`. Not run on a phone when written; the Objective-C methods changed are
    `insertText:`, `setMarkedText:selectedRange:`, `unmarkText` and `showKeyboard:` (run the Mac
    syntax check, trap 16).

### A new view-host module is added to the runtime test crate

The view-host crate as a whole does not build on Linux, but `python3 tools/ios/test_start_request.py
--runtime` builds its Rust modules on Linux in a test crate, one `#[path]` line for each module.
A new module under `tools/ios/view-host/src/` needs its own line there, and the gate is the
`--runtime` run, not the plain run. Cost: on 2026-12-07 commit c7c78a43e added `build_id.rs`; its
agent ran the plain test (45 pass), reported the crate as "not compilable on Linux", and `main`
failed the runtime test (45 pass, 1 fail) until the line was added.

22. **App launch arguments go after `--`.** `devicectl device process launch` reads an argument
that starts with `-` after the app id as its own short options: `-BubblePopStartPage` stops it with
"Missing value for '-t <seconds>'" and the app does not start. `phone.sh run` puts `--` after the app
id. Cost: on 2026-12-08 the first run of 77862f8dd8 gave 0 records. Open: with `--`, a launch still
started on the new tab page, not on the bundled page; cause not found yet.

## Speed work

Checklist for any change to the frame path, the host frame loop or the device build: [`rendering-performance`](../rendering-performance/SKILL.md) (its "Checklist 3: on a device" is for this host). Tracking: [core issue 1381](https://github.com/danbri/factoidal-core/issues/1381) (frame path, 60 to 90 Hz, frame budget gate).

Read [`docs/designissues/2026-12-03-bubblepopview-frame-path.md`](../../docs/designissues/2026-12-03-bubblepopview-frame-path.md) first: the path of one frame call by call, where the time goes, and the plan in order of measured gain. Its section 9.13 has the first runs with sound from load (builds 5 and 6: 16.3, then 55.7 frames per second median at animation scale 2; 25 to 29 at full resolution; sound underruns; footprint 386 to 654 MB) and the order of the open speed work after them. Its section 10 says which thread does each kind of work on the phone (page calls on the main thread, sound on a dedicated Lean task), which session-task exports the iPhone host does not use yet, and which memory fields the record has. The engine's share of a frame is measured on Linux with no Xcode:

```sh
python3 tools/ios/replay-frame-loop.py --lib LIB --html PAGE --points 402x778 --scale 3 --frames 240 --step 50 --record REC
python3 tools/ios/perf/render-loop.py LIB REC 200 230 8          # time of a render call, packet sizes
python3 tools/ios/perf/scene-stats.py LIB REC 150 210            # primitives, rows by kind, items in a tile
tools/ios/perf/callgrind-render.sh LIB REC 205 215 8 OUTDIR      # instructions of 8 render calls
```

On the phone, the host writes a frame record once a second on standard error (`bubblepopFrames`, comment above `flushRecordAt:` in `tools/ios/BubblePopView.m`). Fields: `bubblepopFrames` (frames with a time), `seconds`, `fps`, `frameMsMedian`, `frameMsMax`, `presentationMsMean`, `renderMsMean` (ms), `animated`, `width`, `height` (pixels); `ticks` (display link callbacks), `renders` (`bpk_view_render` calls), `turns` (presentation turns), `skipped` (ticks with no render call); `engineMsMean`, `decodeMsMean`, `planMsMean`, `uploadMsMean`, `acquireMsMean` (includes the wait for a drawable), `encodeMsMean`, `submitMsMean`, `presentMsMean` (ms, from `bpk_view_timing`); `dataBytes`, `tileBytes` (bytes); `gpuPassMs` (GPU time of the render pass from wgpu timestamp queries, at most one frame each 500 ms, -1 when there is no valid sample; new only in a record where `gpuPassSamples` went up), `gpuPassChosen`, `gpuPassSamples`, `gpuPassRejects`, `gpuPassMapFailures`, `gpuPassRejectZero`, `gpuPassRejectMax`, `gpuPassRejectOrder` (counts since start; the last three split `gpuPassRejects` by reason: a word 0, a word with all bits set, end before begin); `tickMsMedian` (ms), `displayHz`; `cpuMs` (process CPU time, ms), `cpuShare` (CPU ms per wall ms); `thermal`, `lowPower`; `scale` (pixels per point of the drawable); `shaderTest` (`none`, or the name of the test shader change that ran); `gpuLoop` (true for redraws of the GPU loop test option); `gpuPassOrderMs` (begin minus end, ms, of the last timer sample rejected for end before begin; 0 when none); `frameLatency` (`desired_maximum_frame_latency` of the surface: 1, 2 or 3; a record without it comes from a host that used 1). When the display link stops: `bubblepopIdle`, then `bubblepopIdleEnded` with the CPU time of the idle period. Read a saved console log with `python3 tools/ios/frame-record.py FILE [--compare OTHER] [--min-frames 3] [--json]`; test `python3 tools/ios/test_frame_record.py` (Linux). The reader prints a limit line ("limit: GPU or display", "limit: CPU (main thread)" or "limit: not clear"; rule in `rendering-performance`, Checklist 3, item 7a). Status: The host compiled on a Mac against the iPhoneOS 27.3 SDK with no warning and ran on the phone on 2026-12-03 (commit d5747adae, 84 records). The GPU pass counts and the render scale option are not yet run on the phone.

Test option for an A/B test of the GPU limit: start the app with the launch argument `-BubblePopRenderScale 1`, `2` or `3` (`xcrun devicectl device process launch ... -- -BubblePopRenderScale 2`). The view reads it through `NSUserDefaults` and uses it in place of the screen scale for `contentScaleFactor`, the layer's `contentsScale`, the drawable size and `zoomUnit`. The page keeps its CSS size and gets a smaller device pixel ratio. The app prints one `bubblepopRenderScale` line, and each record has `scale`. Another value than 0, 1, 2 or 3 is ignored (`"ignored":true`). This is a test option only: a speed number from a scaled run is not a number of the release build unless the report says so.

Frame latency of the surface: the launch argument `-BubblePopFrameLatency 1`, `2` or `3` (`xcrun devicectl device process launch ... -- -BubblePopFrameLatency 1`). The view reads it through `NSUserDefaults` and gives it to the view host (`bpk_view_set_frame_latency`, `tools/ios/view-host/src/lib.rs`), which sets wgpu's `desired_maximum_frame_latency` (`Gpu::set_frame_latency` in `labs/demos/foafnaut/native-desktop/src/gpu.rs`; the surface is configured again at the next frame). With no argument, or another value, the view host's default is used: 2 (the desktop host keeps 1). The app prints `{"bubblepopFrameLatency":{"requested":N,"used":N}}` at the first frame (requested 0: no argument), and each record has `frameLatency`; `frame-record.py --compare` warns when two runs differ in it. Reason, measured on the iPhone on 2026-12-03 (ident page, medians of the one-second records between 5 s and 38 s): with 1 (two drawables) a frame took two display intervals at scale 3 and at scale 2, because the engine call and the wait for the drawable are in sequence on the main thread. Scale 3: 25.8 frames per second, frame 33.2 ms, engine 17.8 ms, wait (`acquireMsMean`) 16.6 ms. Scale 2: 25.8 frames per second, frame 33.2 ms, engine 16.6 ms, wait 18.4 ms. With 2 (one line changed in a test host, same engine): scale 3 35.8 frames per second, frame 24.8 ms, engine 14.3 ms, wait 13.0 ms; scale 2 49.8 frames per second, frame 16.5 ms, engine 9.5 ms, wait 4.8 ms, 15 of 33 seconds at 57 frames per second or more. The GPU pass at scale 3 is about 33 ms (GPU loop test, 4 samples for each pixel), so the GPU limits scale 3 to 30 to 37 frames per second. Cost of 2: one more frame can wait in the queue, so the picture is up to one display interval later after an input (a touch).

Scale while an animation runs: the launch argument `-BubblePopAnimationScale 0`, `1`, `2` or `3` (default 2; 0 turns the rule off; `xcrun devicectl device process launch ... -- -BubblePopAnimationScale 0`). Rule: while an animation runs (the reply has `nativeAnimation` true), or the reply's `compositorNextMs` is at most 1,000 ms after the frame's `timelineMs`, the next frame is drawn at no more than this scale; when nothing moves, at the screen's own scale, so a still picture has full resolution. Lean decides it (`Zoom.nextZoomUnit` and `Zoom.movingSoon` in `formal/lean4/L4Factoidal/Rendering/Animation/Engine.lean`, theorems `nextZoomUnit_le_screen`, `nextZoomUnit_still`, `nextZoomUnit_off`, `nextZoomUnit_ge`); the host obeys the reply. Contract: the render request has `screenZoomUnit` (the screen's `nativeScale` * 100) and `animationZoomUnit` (the cap * 100) only while the rule is on and no fixed scale is set; `zoomUnit` stays the zoom unit of this frame. The reply then has `nextZoomUnit` (`withNextZoomUnit` in `labs/demos/foafnaut/WebDocument.lean`); other hosts send neither field and get nothing new. The view host keeps it (`bpk_view_next_zoom_unit`, 0 = none). Order of the scale of a frame (`renderScale` in `tools/ios/BubblePopView.m`): `-BubblePopRenderScale` (fixed, as before); else the last reply's `nextZoomUnit` / 100; else the screen's `nativeScale`. When a reply asks for another zoom unit, the display link runs for one more frame at that scale; that frame has another drawable size, so the idle rule does not skip it, and after it the loop stops as before. The app prints `{"bubblepopAnimationScale":{"requested":r,"used":u}}` once; the record's `scale` is the scale of the last frame of the period. Reason (2026-12-03): the GPU pass at scale 3 is about 33 ms (GPU loop test), at scale 2 at most 16.7 ms. Linux check: `python3 tools/ios/test_replay_scale.py --lib LIB` (the phone's host rule with the scale rule in `tools/ios/replay-frame-loop.py --host-rule phone`, `--animation-scale`; and a pixel comparison: a frame at zoom unit 200 is byte for byte the frame of a host of scale 2). Caches: the engine's layout memo (`FrameCost.Lru`, 4 keys) and the view host's GPU buffers (kept at their largest size) do not grow at a switch; each switch costs one layout for the new device size (a switch back finds it in the memo) and one surface configuration.

Presentation turns (2026-12-03): the host sends `"full": true` only in the first presentation turn, and takes `commands` from a turn answer only when the answer says `changed: true` (or answers that first turn); touch turns are the same. Before, `full` on every turn put the commands in every answer and the host replaced its commands array each time, so the idle rule (it compares the arrays by identity) saw a change at every turn. Linux check: `FOAFNAUT_AUDIO_SINK=null python3 tools/ios/test_turn_full.py --lib LIB --ticks 40` (ident page, 40 ticks of 25 ms): 11 turns, commands taken 11 against 2, commands JSON 442 against 74 bytes; the render calls have the same classes in both modes (a layout only at the first call and after the one turn that changed the page). On Linux, op `audioEnd` and `web_session_free` of a session with a running audio task did not return (2026-12-03); the test leaves its sessions.

Display rate for animation: the launch argument `-BubblePopDisplayHz 60`, `80`, `90` or `120` (default 60; `xcrun devicectl device process launch ... -- -BubblePopDisplayHz 90`). The view reads it through `NSUserDefaults`; `BubblePopDisplayHzUsed` (`tools/ios/BubblePopDisplay.h`, plain C) decides. Any other value (also text, which reads as 0) is refused and 60 is used. The app prints `{"bubblepopDisplayHz":{"requested":r,"used":N}}` at start (requested 0: no argument; with `"refused":true,"allowed":[60,80,90,120]` for a refused value). N is the preferred value of the animation display link's `preferredFrameRateRange` (30 to 120); the GPU loop still asks for 120. Each record has `preferredHz` (the value in use; 120 in the GPU loop). The display can give fewer ticks than N (Low Power Mode, heat, `CADisableMinimumFrameDurationOnPhone` missing from `tools/ios/signing/Info.plist`), so compare served frames with `ticks`: `frame-record.py` prints `rate:` (ticks/s, served/s, served/tick) and `--compare` warns when two runs differ in `preferredHz`; `tools/ios/perf/phone-records.py` prints ticks/s and served/tick for each part. The frame time of a request is real elapsed time (see the frame time paragraph below), so no fixed 16.67 ms step is in the host; a page's `requestAnimationFrame` still runs on 16 ms slots in the engine (https://github.com/danbri/factoidal-core/issues/495, animation frames fixed at 16 ms). Report heat (`thermal`), `lowPower` and `cpuMs` beside the frames of a run above 60 Hz. Tests on Linux: `python3 tools/ios/test_start_request.py` (compiles the header with cc), `python3 tools/ios/test_frame_record.py`. Status: not yet compiled on the Mac or run on the phone.

Frame time: the launch argument `-BubblePopFrameTime target` (default) or `callback`. The rule is in `tools/ios/BubblePopFrameTime.h` (plain C). `target`: the animation time of a frame (`animationTime`, and `timelineMs`) is the display link's `targetTimestamp`, the time at which the frame is shown, rounded to whole ms; work on the main thread before the callback does not change it. `callback`: the rule up to build 13 (the time when the callback runs, truncated), for comparison runs only. Another value is refused and `target` is used. The app prints `{"bubblepopFrameTime":{"requested":"..","used":".."}}` at start. One origin, taken once at the first presented frame (`_frameOrigin`, `CACurrentMediaTime`); script turns and the GPU loop start keep the callback rule from the same origin, so the frame time is at most one tick after the script clock and the sound stamps (script clock) do not move. Record fields: `tickIntervalMs`, `callbackLateMsMax`, `timeStepMsMin`, `timeStepMsMax`, `timeSteps`, `frameTime`; `frame-record.py` prints `steps:` (seconds whose max - min step is above 2 ms) and `phone-records.py` the same for each part. The engine reads whole ms only: fractions are a later engine change (section 9.24 of `docs/designissues/2026-12-03-bubblepopview-frame-path.md`). Tests on Linux: `python3 tools/ios/test_start_request.py`, `python3 tools/ios/test_frame_record.py`. Status: not yet compiled on the Mac or run on the phone.

Record fields that some records have (after `frameLatency`): `footprintMb`, `footprintPeakMb` (when the SDK and kernel give it) and `threads`, read once for each record (`task_info` `TASK_VM_INFO`, `task_threads`); `frame-record.py` gives first, last, largest and growth for each minute. Sound: `audioState`, `audioContexts`, `audioFramesPlayed`, `audioUnderruns` from the turn answer's `audio` field (engines from `main` 52d916d9a on), and `sinkRuns`, `sinkFramesRead`, `sinkUnderruns`, `sinkSilent` from the engine op `audioRuns` (the counters of `l4_sink_counters`; they have no peak level). A record of a page with no sound context has none of these. The launch argument `-BubblePopFrameStats 1` adds `"stats": true` to each render request and `frameClass` (counts by class over the period, from the reply's `frameClass`) to the record. The `bubblepopTouch` line has `layouts` (layouts that the touch turn made).

CPU by thread group (2026-12-04): the launch argument `-BubblePopThreadCpu 1` adds `threadCpu` to each one-second record (ms of CPU of the groups `main`, `sound`, `gpu`, `unnamed`, `named`; `tools/ios/BubblePopThreads.h`). `unnamed` is the Lean runtime's task threads. Read a console file with `python3 tools/ios/perf/thread-cpu-by-part.py FILE` (ms each second by part of the run) and `python3 tools/ios/perf/record-rows.py FILE` (rows by second, memory owners at the end and at the largest footprint). First use, build 13 at rest: process 695 ms each second = `unnamed` 445 (the sound render task, with no sound to make) + `main` 248; so the split by thread found the largest user before any profile was needed. Report CPU at rest by thread group in each phone report (`rendering-performance`, Checklist 3). The start of the app is one line, `bubblepopStart` (`tools/ios/BubblePopStartup.h`): process start to the first picture, by phase; build 13: 415 to 443 ms, of which `mainToPageRead` 118 to 138 ms and `engineStart` 90 to 149 ms have no split yet. The chain that built and ran build 13 is `tools/ios/perf/build-13-chain.sh` (a record; `/private/tmp` on the Mac is deleted by a restart).

Compositor layers, stage 1 (launch argument `-BubblePopLayers 1`; contract: section 9 of `docs/designissues/2026-12-03-gpu-compositor-layers.md`, version `lean-composite-v1`; tracking https://github.com/danbri/factoidal-core/issues/1383 (compositor layers on the GPU)). The app prints `{"bubblepopLayers":{"requested":1,"used":1}}`. The view host adds `compositeLayers`, `compositeHave`, `compositeShaders` and `layerLimits` to every op request (renders and `bpk_view_query`). A reply with `compositeAbi` is drawn by `gpu::Gpu::present_composite` (`labs/demos/foafnaut/native-desktop/src/layers.rs`): the plans `svg-layer` and `composite-window` are got from Lean and checked in one function (`check_layer_plan`). Then the drawable is got, the rasters (rgba8unorm, transparent clear, no blend) and the composite pass (one draw for each op, binding 2 and 3 with dynamic offsets 512i and 512i+256, scissor for each op) are encoded in one encoder, and there is one submit. `compositeSame` returns 2: no submit, and it is not counted as a frame shown. A frame that the host cannot draw (an unknown op kind, a raster not held, a refused plan, a texture error) follows 9.4: the image shown stays, `compositeErrors` goes up, the textures are freed, and the next requests send `compositeLayers: 0`. The host keeps at most 64 MB of textures and 16 MB for one raster (proposed caps). It evicts the texture used least recently, but never one that an op of the frame uses. The one-second record gets the fields of 9.8; `frame-record.py` adds them in its summary `layers`. Tests on Linux, in `labs/demos/foafnaut/native-desktop`: `cargo test layer` (decode of a hand-made frame from the contract, refusals, the cache, the plans of 9.9), and the GPU tests `VK_ICD_FILENAMES=/usr/share/vulkan/icd.d/lvp_icd.json cargo test layer -- --ignored` (raster, translation, opacity, scale with scissor, rotation, missing raster; on lavapipe). Until the engine has the two plan modes, `web_render_plan` refuses them, so a composite reply is refused by 9.4.

Scripted taps and drags (test only): the launch argument `-BubblePopTaps "X,Y@MS;X1,Y1>X2,Y2@MS+DUR"` (`xcrun devicectl device process launch ... -- -BubblePopTaps "60,300>340,480@21000+600;201,389@24000"`). X and Y are CSS pixels (UIKit points) of the view; MS is milliseconds after the script session starts. A tap is down and up 80 ms apart; a drag is down at X1,Y1, a pointer move each 16 ms on the line, and up at X2,Y2 at MS+DUR. Each event goes through `pointer:phase:at:`, as a finger's touch does, and its `bubblepopTouch` line has `"scripted":true`. The view reads the argument from the launch arguments only (`NSArgumentDomain`), never from stored defaults. A text that does not match the grammar (`tools/ios/touch_script.py`: at most 64 items, 7 digits, coordinates up to 100,000, MS up to 3,600,000, DUR 1 to 60,000) sends no event and prints one line `{"bubblepopTaps":{"refused":"item N (...): ...","spec":"..."}}`; an accepted text prints `{"bubblepopTaps":{"taps":T,"drags":D,"events":E,"lastMs":M}}` at start. `tools/ios/touch-replay.py` takes the same grammar (`--tap`, `--drag`, `--taps`). Tests on Linux: `python3 tools/ios/test_touch_script.py` (the parser cases, which are the specification of the Python and the Objective-C parser), and with `--lib PATH/libweb-render.so` the host's frame loop in page time on `tools/ios/pages/foafnaut-ident-sound-noconv.html` with a drag at 21 s and a tap at 24 s (no touch turn answers an error; the drag and the tap change the page). On the ident page put a drag before a tap, or 20 s after it: a tap starts the story again, and the page's `pointermove` listener does nothing until the story has played (2026-12-03: a tap at 22 s and a drag at 30 s gave 37 moves and 0 changes on every library, and the test failed for a wrong text, not for the engine). Status: Linux checks only; the Objective-C is not yet compiled on the Mac or run on the phone.

Tailscale (2026-12-04). Owner, verbatim: "both devices now in Tailscale, hopefully it keeps connected across LANs for build testing". Tested: with the Mac and the phone on one network, the lock state read from the Mac works. Measured the same day with the two on different networks: the lock state read, the install and the runs all fail with `CoreDeviceError 1011`. Apple's device connection finds the phone with Bonjour on the local network, or uses the cable; a Tailscale link carries no Bonjour. A route that installs a build across networks (an install page served inside the tailnet; it gives no frame record), with what is not tested: `docs/designissues/2026-12-04-ios-delivery-across-networks.md`. The WebDriver gate refuses a Tailscale address today: `isPrivateIPv4` in `formal/lean4/L4Factoidal/WebDriver/Gate.lean` accepts RFC 1918 addresses only. Tracking: https://github.com/danbri/factoidal-core/issues/1386 (remote debugging of BubblePopView).

WebDriver over Wi-Fi (test app only; tracking https://github.com/danbri/factoidal-core/issues/1386 (BubblePopView: remote debugging and automation); owner, 2026-12-03: "2 dangerously webdriver, over wifi not need cable"): the launch arguments `-BubblePopDangerouslyEnableWebDriverOverNetwork CLIENT` (the Mac's address, for example 192.168.1.20) and `-BubblePopWebDriverPort N` (default 4444), read from the launch arguments only. After the script session starts, the app prints the experimental code notice, a warning line and `{"bubblepopWebDriver":{"mode":"network","address","port","client","secret"}}` on standard output (flushed). The view host (`bpk_view_webdriver_start`) asks the engine's gate first (action `webdriverStart` with `dangerouslyEnableNetwork` and `client`; `Risk.webdriverEndpointNetwork`), then binds the listener (`tools/ios/wd-listener`, never 0.0.0.0) on the phone's Wi-Fi address (en0). A timer answers waiting requests every 50 ms (`bpk_view_webdriver_poll`): each is one engine op (action `webdriver` with `peer`); the gate checks the secret, Host, Origin and the client address, and locks the endpoint after 16 refused requests until the app starts again. The record gets `"webdriver":"network"` and `webdriverServed`. iOS asks for local network access (`NSLocalNetworkUsageDescription` in `tools/ios/signing/Info.plist`); the view host makes one TCP attempt to CLIENT port 9 at start, so that iOS asks at once. HTTP over Wi-Fi: the secret and the page's answers are clear text; use it only on a network where each device is trusted. An answer with `navigate` is not yet followed by this host (counted as `navigations`; expected failure in `tools/ios/test_wd_endpoint.py --phone-log`). Client on the Mac: `python3 tools/ios/wd.py --log console.txt status` (then `new-session`, and with `--session ID`: `title`, `url`, `source`, `tap X Y`, `screenshot OUT.png`, `navigate URL`). Tests: `python3 tools/ios/test_wd_endpoint.py` (wd.py), with `--lib PATH/libweb-render.so` the engine's gate in the network mode through the ops that the view host sends, with `--phone-log console.txt` live requests to the phone. Status: Linux checks only (`cargo test` of `tools/ios/wd-listener`, `cargo check --target aarch64-apple-ios` of the view host, clang `-fsyntax-only` with stub headers); not yet compiled on the Mac or run on the phone.

Test option to split the GPU time of a frame (test only): the launch argument `-BubblePopShaderTest NAME` (`xcrun devicectl device process launch ... -- -BubblePopShaderTest flat`). The view host changes the WGSL from the engine by text substitution before it makes the pipeline (`ShaderTest` in `labs/demos/foafnaut/native-desktop/src/gpu.rs`); SVG.lean does not change. `flat`: the fragment returns a constant colour; this is the control (cost of the pass with no scene work). `tile-only`: `samplePixel` stops after the tile and list bounds (cost of the tile lookup). `arrays-only`: `samplePixel` declares the opacity group arrays and returns with no item loop (cost of the arrays in the GPU's memory). `depth8`: the group arrays have 9, 8 and 8 entries in place of 65, 64 and 64 (a scene with more than 8 nested opacity groups draws wrong). `one-sample`: the fragment returns its first sample only (one `samplePixel` call for each pixel in place of 4 or 16). `arrays-only` and `depth8` need the grouped shader (a page with opacity groups). The app prints `{"bubblepopShaderTest":"NAME","applied":true|false,"reason":"..."}`; when the text is not found, `applied` is false and the normal shader runs. Each record has `shaderTest`, and `frame-record.py` notes a record with a name other than `none`. The picture of a variant is not correct. A number from a variant is never a frame rate of the product. The tests (`cargo test`, naga's WGSL front end and validator on each variant of both shader forms) read fixtures made by `python3 tools/ios/make-shader-fixtures.py --lib PATH/libweb-render.so`; make them again after a change to the shader in SVG.lean. Status: tested on Linux; not yet compiled on the Mac or run on the phone.

Test option to measure the GPU pass by itself (test only): the launch argument `-BubblePopGpuLoop SECONDS` (`xcrun devicectl device process launch ... -- -BubblePopGpuLoop 10`). The app runs as normal until SECONDS after the first presented frame, so the scene is at a known point of the animation. Then the view stops script turns (touch turns too) and engine render calls, and on every display tick calls `bpk_view_redraw` (`tools/ios/view-host/src/lib.rs`), which draws the last scene again with `Gpu::redraw` (`labs/demos/foafnaut/native-desktop/src/gpu.rs`): the same pipeline, bind group and kept buffers, no engine call, no upload, the same surface configuration and number of drawables. The idle rule does not apply in the loop. In the loop the display link asks for `kDisplayMaximumHz` (120) in place of 60, so that a rate above 60 Hz can show. The app prints `{"bubblepopGpuLoop":"start","afterSeconds":N}` at the switch; the records after it have `gpuLoop` true, `turns` 0, `engineMsMean` 0, `presentationMsMean` 0, `uploadMsMean` 0. The redraw rate (`fps`, frame interval 1000 / `fps`) is set by the larger of the GPU pass time and the display interval; with FIFO present mode and 2 drawables the interval is a whole number of display intervals. `frame-record.py` keeps only the loop records of such a log, prints the note "gpuLoop: frames are redraws of one scene; ...", a loop verdict (display, GPU pass or not clear; never CPU), and `--compare` warns when two runs differ in `gpuLoop`. It works with `-BubblePopShaderTest` and `-BubblePopRenderScale`. A number from the loop is never a frame rate of the product.

On-screen test label: when `-BubblePopShaderTest` (applied or not) or `-BubblePopGpuLoop` is set, the view shows a `UILabel` at the top left inside the safe area for the whole run (`TEST: shader NAME`; `TEST: GPU loop after N s`, then `TEST: GPU loop`). System font 12, white on black at 60% opacity, no touches. No label with no test option. Reason: on 2026-12-03 the white page of a shader test variant was read as a failure. Status of both: Linux checks only (cargo check for `aarch64-apple-ios`, the reader tests, clang `-fsyntax-only` with stub headers); not yet compiled on the Mac or run on the phone.

Traps of that record: a shape with `opacity:0` or off the canvas was still compiled and sent in every frame (finding 4.1); a render module without `import L4Factoidal.Prim.FloatOfNat` parses a 16-digit literal in every Nat to Float conversion (finding 4.2); the phone's "render ms" includes the wait for the drawable; the phone build had lower optimisation levels than the Linux build that was profiled, and its Lean core had no `-ffp-contract=off` (finding 4.5).

The device build is one script: `tools/ios/build-device.sh` (helper `tools/ios/build_device_lib.py`, test `python3 tools/ios/test_build_device.py`, which runs on Linux). **Status on 2026-12-03: the steps `runtime` (35 files), `libuv`, `core-c`, `core` (907 files: 862 of Lean core and 45 of Std.Time, about 4 minutes) and `engine` (706 files, about 12 minutes with 6 jobs) ran on a Mac for `--sdk iphoneos`. The steps `fetch`, `inputs`, `app`, `install` and `console` are not yet run on a Mac, and no step is run for `--sdk iphonesimulator`.** Do not call a step proven until it has run on a Mac. The `engine` step with `--audio device` needs the iOS audio sink (`formal/lean4/ffi/audio_sink.c` of `main` from commit ef0582406); an older tree has the macOS-only sink and fails with `'CoreAudio/CoreAudio.h' file not found`. Steps: `fetch core-c runtime libuv core engine inputs app install console`; `all` runs the build steps. Each step can be run again and compiles only the files whose source or command line changed. All C that Lean generates, and the hand-written C of the engine, is compiled with `-O3 -DNDEBUG -fwrapv -ffp-contract=off`; the runtime C++ with `-O3 -DNDEBUG -ffp-contract=off`; the flags are defined in one function (`flag_groups`). `BUBBLEPOP_OPT` lowers the level for a quick-check build only; such a build gives no speed number. `--print-commands` prints every command and runs nothing. How to use it: `tools/ios/signing/README.md`. The six build scripts of 2026-12-02 and 2026-12-03 were on one Mac in `/private/tmp` (runtime at `-O2`, Init and Std at `-O1` with no `-fwrapv`); they are replaced by this script (item 6 of https://github.com/danbri/factoidal-core/issues/1381, frame path). The later scripts of the routine (review, apply, Lean source build, host checks, app, install, runs) are replaced by `tools/ios/phone.sh`: see "Phone build routine" below.

## Phone build routine

One entry script on the Mac: `tools/ios/phone.sh` (helper `tools/ios/phone_lib.py`, Linux test `python3 tools/ios/test_phone.py`). Variables and defaults: `tools/ios/signing/README.md`, "Phone build routine". Each subcommand takes `--print-commands`, writes a log under `OUT/logs/`, and ends with `PHONE_<STEP>_DONE rc=N`. The device id comes from `BUBBLEPOP_DEVICE` (or the env file `BUBBLEPOP_PHONE_ENV` outside the repository) and is printed as `<id>`. Status 2026-12-03: tested on Linux only; no subcommand has run on a Mac yet. Tracking: [core issue 1337](https://github.com/danbri/factoidal-core/issues/1337) (iOS host and BubblePopView).

Steps in order, one command each:

1. `tools/ios/phone.sh review BRANCH`: fetch, print the full commit id (SHA), save the full raw diff against HEAD with its counts (paths, mode-160000 lines, quoted names), print the diff of agent-instruction and git-control paths in full.
2. **A person reads the review output and the saved diff file.** Show the owner the commit id, the counts, every mode-160000 line, every quoted name and the instruction-path diff. `apply` refuses a commit that has no review.
3. `tools/ios/phone.sh apply SHA [--base SHA]`: write the files of SHA under `formal/lean4`, `labs/demos/foafnaut` and `tools` into the build tree. It never writes `.claude*`, `CLAUDE.md`, `AGENTS.md`, `.gitmodules`, `.gitattributes` or `.mcp.json`; a deleted path stays; a file with a local change is held (`--force-local` replaces it and keeps a backup). It prints `written= same= held=`.
4. `tools/ios/phone.sh source`: the Lean source build (`build-web-render.sh --source-only`, `LAB_SKIP=1`, from a copy without its test lines) under `BUBBLEPOP_LEAN_LOCK`.
5. `tools/ios/phone.sh build --sha SHA --page-sha256 HEX`: `host` (host files of SHA into the host tree, page sha256 check, `clang -fsyntax-only` of `BubblePopView.m` and `Probe.m`, `test_frame_record.py`, `cargo build --locked` of the view host), `engine` (`build-device.sh runtime engine`) and `app` (`build-device.sh inputs app`, then the sha256 of `FirstPage.html` in the `.app`). The three also run one by one. The page sha256 is that of the repository file at SHA (trap 8).
6. `tools/ios/phone.sh install`: install a kept copy of the app (`OUT/apps/`). It refuses when the app step did not finish, and never removes the app from the phone (trap 1).
7. `tools/ios/phone.sh lockstate`, then `tools/ios/phone.sh run NAME SECONDS [--window] [-- LAUNCH ARGUMENTS]`, or `tools/ios/phone.sh runs FILE` (one run for each line: `NAME SECONDS [--window] ARGS...`). A run refuses when the phone is locked, saves `OUT/console-NAME.txt`, prints the count of `bubblepopFrames` records and the first 6 error lines, pulls the window picture with `--window`, and runs `tools/ios/perf/phone-records.py`. Exit 124 of the time limit is the normal end.
8. `tools/ios/phone.sh wait-for LOG 'PHONE_ENGINE_DONE rc=' SECONDS`: the Mac stops a background command after 30 minutes and does not tell the session (trap 5, trap 12); start long steps in the background and poll the log for the marker.

Sound setting (2026-12-09, https://github.com/danbri/factoidal-core/issues/1528): Settings shows
"Sound: on" or "Sound: off" (Lean: `L4Factoidal.WebAudio.Sound`, `WebState.Settings.sound`); the view
host gives the saved value to the engine with op `sound` and writes
`{"bubblepopAudio":"setting",...}`. With "Sound: off" the CoreAudio sink gets silence of the same size
(`Sound.gate_off_silent`). Launch option for measured runs: `-BubblePopSound off` (the app sets
`FOAFNAUT_SOUND`; it wins over Settings and prints `{"bubblepopAudio":"launchSound",...}`). Op
`audioRuns` has `sound` (`sound`, `label`, `from`). Test on Linux: `python3 tools/ios/test_sound_setting.py
--lib LIB`. Not yet run on the phone.

Build identity (2026-12-07, https://github.com/danbri/factoidal-core/issues/1473): Settings ends with the read-only line `Build: <first 9 characters of the source commit>` (`-dirty` after it when the tree had changes; `Build: unknown` with no fact). The commit comes from `source_commit` in `tools/ios/build_device_lib.py` (`BUBBLEPOP_SOURCE_COMMIT` of a plain tree, else `git rev-parse HEAD`); `step_app` passes it to xcodebuild as `FOAFNAUT_SOURCE_COMMIT`, `tools/ios/signing/Info.plist` stores it as `FoafnautSourceCommit`, `BubblePopView.m` (`readBuildCommit`) gives it to `bpk_view_set_build_commit` (`view-host/src/build_id.rs`), the host adds `buildCommit` to the `desktopSettingsPage` request, and Lean (`WebShell.buildLabel`) words the line. Check on the phone: open `foafnaut://settings`; the console prints `{"bubblepopBuild":{"commit":...}}` at start. Tests on Linux: `python3 tools/ios/test_build_device.py` (checks f), `python3 tools/ios/test_phone.py`, the `#guard`s of `WebShell.lean`. The view host's own `cargo test` runs on the Mac only (it needs `xcrun`); the Objective-C is not compiled on Linux.

**Trap, phone routine (2026-12-04, phone build 10).** The build chain stopped at a compile check after the Lean source build (14.5 minutes), with no person at the Mac. Cause 1: the check compiled `Probe.m` without the define `BUBBLEPOP_VIEW_PROBE` that the app build sets in `tools/ios/signing/BubblePopView.xcconfig`. Cause 2: the host file list was a fixed list and did not have three new headers. Rule: a compile check of a host file uses the defines of the app build, read from the xcconfig of the commit. The host headers are found from the `#import` lines of the commit, not from a fixed list. Check: `python3 tools/ios/test_phone.py`. Rule for an unattended chain: do the cheap checks of every later step (file lists, compile checks of host files, page hash) before the first long step. So run `host` before `source`.

Tell the owner before a run: the phone is unlocked and lies on a table (trap 2, trap 13); the run restarts the app (`--terminate-existing`); what each run of the list shows (its launch options, and which state of the page: first play, after a scripted tap, with sound; trap 9, trap 11); that a touch during a run makes the run unusable.

**Progress bar (2026-12-08).** Owner, 2026-12-07, on build a6a1794fb: "progress bar was a green
pixel-thick line". The engine draws the bar `edge` high, 3 points (9 backing pixels at scale 3), along
the bottom edge of the chrome; with the shell's `platform` "ios" and Boring mode on it is UIKit
`systemBlue` (0 122 255; dark 10 132 255; `WebShell.progressColor`), else the theme's accent. The view
host now puts `platform` and `boringMode` in the shell (`frame_fields`). Checked on Linux by `#guard`s
in `WebShell.lean` and by a CPU render of the shell at scale 3 (rows 108 to 116 of a 1170 px wide
frame are systemBlue). The green one-pixel line was not reproduced on Linux: the engine draws no green
in the chrome in the light or dark theme. The offline page (Particle Rex) draws a green ground line
(`line: "#6f9a63"`, 1.6 px); a phone picture with the chrome and the page is the next check.

**Trap, engine stack (2026-12-07, build a6a1794fb).** The app crashed while the Guardian home
page loaded in a tab: `EXC_BAD_ACCESS KERN_PROTECTION_FAILURE`, "Could not determine thread index
for stack guard region", on the main thread, in `Layout.layoutTask` / `flexRow` / `gridLayoutH`
recursion. Cause: the host called the engine on the iOS main thread, which has 1 MiB of stack
(other threads 512 KiB); layout uses about 26 KiB of stack for each level of element nesting
(measured on Linux, `tests/stack/layout_depth_stack.py --table`: depth 32 needs 943 KiB, depth 48
1.36 MB), so a page about 35 levels deep overflowed it. The desktop hosts call the engine on
threads with 8 MiB or more. Four seconds before the crash iOS also logged "Blown CA Fence Hang",
"1008ms handling fence": the main thread was busy for 1.01 s in engine work while a Core
Animation transaction waited. Fix (stack): every engine call of the view host runs on a
companion thread with 64 MiB of stack (`tools/ios/view-host/src/engine_thread.rs`: session calls
through `SESSION_API`, fonts, images, resource and document decode, the render plan); the
companion calls `lean_initialize_thread`. The caller waits for the answer, so the order of calls
is as before and the hang is not fixed: https://github.com/danbri/factoidal-core/issues/1505 (the
main thread waits for engine layout). Rules: (a) no engine call on a thread that the app did not
make with a large stack (UIKit's main thread, a Rust `std::thread` with its 2 MiB default, a
Java thread); call through `engine_thread::run`. (b) A layout change that adds stack for each
level fails `tests/stack/layout_depth_stack.py --lib LIB` (budget 40 KiB a level). The page depth
limit and its whole-page refusal: https://github.com/danbri/factoidal-core/issues/1506.

**The asynchronous host (2026-12-08, https://github.com/danbri/factoidal-core/issues/1505, the main
thread waits for engine layout).** In browser mode (the app's default) the main thread no longer calls
the engine. `tools/ios/view-host/src/async_loop.rs` runs the loop of `frame_loop.rs` (the loop of the
Android host) on one render thread with 64 MiB of stack (`engine_thread::spawn`); `async_view.rs` gives
the C functions `bpk_async_*`. The display link callback posts the tick facts and returns
(`bpk_async_tick`); a tick that comes while the render thread is still busy is counted (`ticksBusy`)
and not queued, so the next tick uses the newest facts. Touches (with UIKit's tap count), keys, pans,
pinches, long presses, address field edits and pastes go into the same queue, so the loop sees them in
the order they came. The keyboard focus, the host action and a copy of the address field come back in
a shared state that the main thread reads at its next tick; UIKit text input sees an engine edit one
tick later than before. Rules: (a) after `bpk_async_create` no `bpk_view_*` call is made on the main
thread until `bpk_async_destroy` (checked by `python3 tools/ios/test_start_request.py`: the
asynchronous part of `BubblePopView.m` calls no `bpk_view_` function); (b) a new input of the iOS host
becomes a message of `async_view.rs`, not a direct call. Records: `bubblepopFrames` of
`frame_policy.rs` (with `compositeSame`), `bubblepopFrameSplit`, and once a second
`{"bubblepopMain":{"mainBlockedMsMax",...,"ticksBusy","renderMessageMsMax","inputQueueWaitMsMax"}}`:
`mainBlockedMsMax` is the longest call of the main thread into the view host (a lock and a copy),
`renderMessageMsMax` the longest tick or input on the render thread (the layout that held the main
thread before). `-BubblePopAsyncLoop 0` keeps the main-thread loop of `BubblePopView.m`; only that loop
writes the layers, sound, memory, trace, snapshot, WebDriver and GPU-loop records, so a run that needs
them passes it. `-BubblePopBrowser 0` (the plain bundled page) also uses that loop. Trap found on the
way: `frame_loop.rs` read `clock_gettime(1)` and `clock_gettime(2)`, the Linux ids of
CLOCK_MONOTONIC and CLOCK_PROCESS_CPUTIME_ID; on Darwin they are no clocks, the call fails, and every
time of the loop read 0 (the first presented frame looked like the first one at every frame). Apple
ids: CLOCK_UPTIME_RAW 8 (the clock of `CADisplayLink.timestamp` and `CACurrentMediaTime`) and
CLOCK_PROCESS_CPUTIME_ID 12. The process facts of the record (`rssMb`, `threads`) come from
`/proc/self/status` and are 0 on iOS. Not yet compiled on the Mac or run on the phone when written:
run `phone.sh host` (trap 16) before a build with it.

**When the asynchronous host posts a tick (2026-12-09, https://github.com/danbri/factoidal-core/issues/1553,
empty ticks at rest).** A display tick posts an engine tick only when one is wanted
(`frame_policy::post_tick`): the first tick, the last tick answered TICK_AGAIN, an input that changes the
frame was posted, or the view size or scale changed. The display link stays on only while a tick is
queued or running, an input is queued, or a tick is wanted (`frame_policy::link_stays_on`). The device
facts of each second (`Input::Device`) post no tick (`Target::input_needs_tick`). A pod sync or a feed
fetch that runs keeps the loop ticking (`INPUT_BACKGROUND` of `bpk_view_poll_pod`), so that its result
is read. Cost of the earlier rule: each display tick posted a tick and the answer kept the link on while
that tick was queued, so the loop paused only when the render thread won a race with the main thread:
1,623 `bubblepopIdle` lines in 5 to 8 minutes on the new tab page at rest (build 35406141ea). Records:
`bubblepopIdle` and `bubblepopIdleEnded` have `t` (monotonic seconds) and `wake` (`first`, `again`,
`input:KIND`, `size`, `host`); `bubblepopMain` has `wakes` (ticks posted by reason) and `ticksNotPosted`.
Test: the `async_loop` tests (`a_loop_at_rest_makes_one_tick_and_the_display_link_pauses`). A wake of
the display link with nothing to do (`layoutSubviews`) now gives one display callback and no engine call. Second
cost, the same day (build 11ec7ae4bf): with no empty ticks nothing polled the pod or the feeds, so the
pod load that `podDue` gives at start and the feed fetches never ran. Now the render thread ticks by
itself at `Target::next_wake` (`frame_policy::background_wake`: Lean's next due time of a pod sync or a
feed check from `PodHost::next_due_ms` and `FeedHost::next_due_ms`, or each 0.5 s while one runs), only
when the UI thread posted no tick for 100 ms; the record says `"wake":"timer"`. Test:
`a_due_background_job_runs_with_no_input`. The Android host (synchronous) has no timer wake yet. Third cost,
the same build: the app showed only the start stripes and never drew the new tab page; the empty
ticks had also been the only retry of a first frame that did not present. Now the loop keeps ticking
until the document has a presented frame (`Activity::starting`), and a failed render call or a tick
that panicked is tried again after `RETRY_SECONDS` by the timer. Gate: `test_start_request.py
--runtime` builds `async_loop.rs` with `frame_policy.rs`; 9e295a8cd broke it by a new import (trap
above), found and fixed in the same issue. Fourth item (2026-12-09): `-BubblePopTrace 1` wrote frame records only
in the main-thread loop; the async loop now writes `native-html-frame` and `native-html-script` itself
(`bpk_view_set_trace`, `frame_policy::frame_trace_record`). A render thread message of more than 2 s
gives `bubblepopRenderBusy` (from the UI thread, while it runs, with `doing`: `tick:first`, `tick`,
`timer`, `input:KIND`) and `bubblepopRenderBusyEnded`; use them before you guess why records stop. Fifth item (2026-12-09): scripted drags (`-BubblePopTaps`) reached only
the page touch path, and UIKit's pan recognizer, which scrolls, never sees synthetic touches; so a
scripted drag did not scroll and every frame was "same" (`presented` 0). Now `scriptedPan:` does what
UIKit does for a finger (cancel the page touch at the first move, then `bpk_async_pan`). And queued
pointer moves and pan steps merge (`Target::merge`, `inputsMerged` in `bubblepopMain`): each touch
move cost the render thread about 50 ms (an engine touch turn), so moves waited 55 to 84 ms and ticks
waited behind them. Sixth item (2026-12-09): `phone.sh run --start bundled|newtab|rex` names the
start page of a measured run (`rex`: `-BubblePopStartPage offline`, the browser opens Particle Rex
after its first frame, `bpk_view_set_start_page`); with no `--start` the run still starts on the
bundled ident page. The trace flag writes three start lines: `bubblepopTrace` (Objective-C),
`bubblepopTraceHost` (view host) and `bubblepopTraceLoop` (frame loop); the first one that is missing
names where the flag stopped. The pod sync and the feed fetch share one socket worker with one queue
slot: a wire now takes `WIRE_LANE` in `pod_carrier.rs` for its exchange, so the other job waits and
is not refused ("HTTP socket worker is busy"). Seventh item (2026-12-09): on the iPhone (build
cb4f59ee6a) the new tab page after drags made about 58 frames a second with a presentation turn in
each (CPU about 457 ms a second). On Linux the engine answers that page idle with the iOS request
fields, at rest and after the drag's touch sequence (`tools/ios/test_newtab_idle.py --lib`). The host
had two rules that can make such a loop: any `nextWake`, however far ahead, kept the display link on;
and a presentation turn with no answer left a due wake due (or the first full turn unsent), so the
next tick tried again. Now a wake more than `SCRIPT_WAKE_LINK_MS` (100) ahead is a timer tick
(`frame_policy::script_wake_plan`), a failed turn is tried again 250 ms later
(`failed_turn_wake`, record `bubblepopTurnFailed`), and the view host writes why a presentation
turn gave no answer (no runtime session, an error, a panic). If a phone log still shows a turn in
each frame, read `bubblepopTurnWake` (the engine asks) and `bubblepopTurnFailed` (the host failed).

**Text input in page controls (2026-12-08, https://github.com/danbri/factoidal-core/issues/1473).**
Owner, on the iPhone: "Settings field for Bookmarks Pod is tiny, not selectable, therefore no way to
post/paste/type or save, despite button. Same for token." Three causes: (a) the engine gave a text
control no focus on a touch tap (only a mouse press ran the focus steps; now the tap runs them before
the click, as the compatibility `mousedown` of Touch Events §8 does: `lowPointer` in
`WasmVM/Hosts/PageEvents.lean`); (b) the phone hosts sent keys only to the address field and never
followed a turn's `navigate` (form submission); (c) Settings had no viewport `meta`, so boring mode
laid it out at 980 CSS px. Now each script turn has `textEntry` `{type}` while the focus is in a text
control or an editing host (`WebScripts.textEntryFields`); `frame_loop.rs` (iOS asynchronous host and
Android) sets the keyboard bit while a turn has it, sends text, Return, Backspace and a paste to the
page (`bpk_view_page_key`, action `key`, the desktop key wire), hides the keyboard on Escape until the
next touch, and routes `navigate` through the engine (`bpk_view_page_form`, `BrowserView::form`, the
desktop's `form_input`). The UITextInput copy is empty for a page control, with its type (URL
keyboard for `url`, secure entry for `password`). Paste and Select All in a page control: a long
press opens the engine's edit menu for it (trap 21). Not done: the main-thread loop
(`-BubblePopAsyncLoop 0`) sends no keys to the page; the control's value and caret are not in the
UITextInput copy (autocorrection has no context). Test: `python3 tools/ios/test_page_text_input.py
--lib LIB`. A typed `foafnaut://settings?pod=...` in the address bar is refused ("no such page"): a
typed address or a link never changes a setting; only the Settings form does.
A tap on a scrolled page carries the page scroll of the frame on the screen (`scroll` of the
`actions` request; trap 29 of `skills/foafnaut-android/SKILL.md`, issue
https://github.com/danbri/factoidal-core/issues/1518): without it the iOS and Android hosts gave the
engine a viewport point that `hitAt` read as a page point.

**New pictures and `compositeSame` (2026-12-08, https://github.com/danbri/factoidal-core/issues/1511,
ident page frame rate on the phone).** A render call that answers 2 (`compositeSame`) shows no new
picture because the engine's composite ops are byte for byte those of the picture on screen, with no
new raster and no release. On Linux with 16 ms ticks the ident page gives a new picture at every tick of
the intro and about 17 for each 60 ticks after about 20 s, when little moves; checked `compositeSame`
ticks have the CPU picture of the last drawn frame (`tools/ios/test_ident_frame_rate.py`, check 2). The
records now count it: `compositeSame` in `bubblepopFrames` of `frame_policy.rs` (asynchronous host),
`compositeSameFrames` in the layers fields of the main-thread loop. Before you report a frame-rate drop,
split the seconds of the run into the intro and after it, and give `renders - compositeSame` for each.
Trap 29 of `skills/rendering-performance` says why a replay on the wall clock gave a lower count.

**Reading fps on the phone (2026-12-08, builds b9d9fe4efe and 7f0a13dce9; record section 9.30 of
`docs/designissues/2026-12-03-bubblepopview-frame-path.md`).** Served pictures fall when the page makes
fewer changes: a tick with no change gives `compositeSame` and no picture. Judge a run by changed pictures
presented against changes that the page makes, not against ticks. The ident page after 20 s changes only
by `step-end` `boil` steps (240 ms apart for each group), blinks and hops: 16 to 17 changes each second
between blinks and hops on Linux. 7f0a13dce9 gave 19.6 after 25 s and 37.4 at 20-25 s; the Linux replay
gave 36.8 at 20-25 s; pixel checks of `compositeSame` ticks whose values changed gave 0 pixels. Two
traps: (1) build 13's "60.0 of 60 after 25 s" (section 9.27) counted `compositeSame` ticks as served, so do
not compare it with a new-pictures count; (2) `turns` 30 each second does not limit CSS animation, whose
values come from `timelineMs` (the intro gives 62 of 62 new pictures with 31 turns each second). To get the
changes that the page makes, run the replay with `--step 16 --host-rule phone --composite --record R` and
count the ticks whose `composited.animated` differs from the tick before.

**Traps of 2026-12-06 and 2026-12-07 (integration candidate `8dd60bea` to the browser builds of issue 1473).** Each cost a build cycle on the Mac:

1. **The build tree must be a git checkout at the commit.** `build-web-render.sh` takes the engine identity from git at its root (`ENGINE_COMMIT`, `ENGINE_DIRTY`). A plain staged tree (`phone.sh apply`) can embed an empty or wrong commit. Use a git worktree at the full commit id as `BUBBLEPOP_PHONE_TREE`, check `engine-build.txt` (`commit=`, `dirty=false`) after `source`, and check the string in the app binary (`strings BubblePopView | grep ^commit=`). Later host-only builds may bring newer `tools/ios` files into that worktree (`git checkout <sha> -- tools/ios`): the engine identity was recorded at `source` time and does not change.
2. **The host tree takes every file that a host test runs.** `test_frame_record.py` runs `tools/ios/perf/phone-records.py`; `HOST_FIXED` did not list it, so the host step gave 3 failures while the full checkout passed (fixed in `3ae709b3`, checked by `test_phone.py`).
3. **`build-web-render.sh --source-only` must build every Lean C file that `native-extra-c-files.txt` lists.** It listed `HTTP.ClientH1` and `ClientH1Wire` but built them only in `--native` mode, so `build-device.sh engine` stopped with "listed source file(s) do not exist" (fixed in `50dab43e`).
4. **The iOS core library must hold every toolchain `Std` module that the engine imports.** The network build linked `L4Factoidal.HTTP.ClientH1`, which imports `Std.Http.Protocol.H1`; `core-c` compiled only Init, Std.Data, Std.Classes, Std.Do and Std.Time, so the app link failed with undefined `Std_Http_Protocol_H1` symbols (fixed in `a1eb9529`: a second closure root). Check before a phone build that imports a new `Std` module: `grep -rh "^import Std" formal/lean4/L4Factoidal labs/demos/foafnaut/*.lean | sort -u` against the roots in `build_device_lib.py`.
5. **The `fetch` copies in `/private/tmp` can be incomplete.** `/private/tmp/foafnaut-ios-lean-src` and `foafnaut-ios-mimalloc` lacked `runtime/debug.cpp` and `src/static.c`. Let `build-device.sh fetch` clone the pinned versions (Lean `v4.33.1` sparse, mimalloc `v2.2.7`, libuv `v1.48.0`) into `BUBBLEPOP_WORK/src` instead of setting `BUBBLEPOP_*_SRC` to an old copy.
6. **No signing team in the repository.** `xcodebuild -allowProvisioningUpdates` needs `DEVELOPMENT_TEAM`. Give it through `XCODE_XCCONFIG_FILE` pointing at a one-line file outside the repository (`DEVELOPMENT_TEAM = <team>`), not by editing the project. The phone routine does this from the env file key `BUBBLEPOP_SIGNING_XCCONFIG` (`tools/ios/signing/README.md`). Cost of not having it: on 2026-12-07 the coordinator ran the build steps without the variable and the app step failed after a 15-minute Lean source and engine build.
6a. **A moved device build folder is rebuilt.** The objects record the paths of their flags, and libuv's CMake cache records its folder. After a move of `BUBBLEPOP_WORK` (2026-12-07: `/private/tmp/bubblepop-ios-build` to `~/Library/Caches/foafnaut-phone/ios-build`) the `app` step stops with "objects were built with other flags", and `libuv` stops with "CMakeCache.txt directory ... is different". Remove `libuv-build`, then run `build-device.sh runtime libuv core-c core` before `phone.sh engine app install` (about 8 minutes on the owner's Mac).
7. **A background load must start the display link that polls it.** The view polls the navigation thread only from display-link ticks, and the idle rule stops the link. A Go press that gave the loading bit but no redraw bit left the link off, so the loaded page was never taken and nothing showed (owner: "These are now accepted, and yet nothing loads"; fixed in `6205f6b4`). Rule: any bit that means "work in progress" (loading, fling, scroll) restarts the link.
8. **Objective-C that no Linux check compiles fails on the Mac first.** A class extension redeclared `inputDelegate` and `markedTextStyle`, which `UITextInput` declares (`illegal redeclaration of property in class extension`; fixed in `09f5a0c8` with `@synthesize`). Run `phone.sh host` (the clang syntax check) for every commit that changes `BubblePopView.m`, before the long steps, as trap 16 says.
9. **A framework that a new host source uses must be in both link lines.** The system font inventory (`system_fonts`, commit 302bb4b06) calls CoreText; the app link failed on the Mac with undefined `CTFont*` symbols. Fix 6a09b66ba: `-framework CoreText` in `OTHER_LDFLAGS` of `tools/ios/signing/BubblePopView.xcconfig` and in `tools/ios/build-probe.sh`. Cost: one app build cycle. Check: when a host source adds an Apple framework call, grep both files for the framework before the Mac build.
10. **A host that does not send `layers:true` must still get page canvases.** Until 2026-12-07 the engine gave Canvas 2D pixels only as `gpu` commands of a script turn, for a host that uploads them and blits them at the `canvases` rectangles of a `layers:true` answer (the Deno host, the Hub). The Rust desktop host and the iOS view host do neither, so no canvas of any page was drawn: `foafnaut://offline` (Particle Rex, a full-page canvas) was white on the iPhone (build 0cebe6ba9; owner: "a white mage with possible a yellowish-greenish line of pixels across the top"). An earlier agent saw the game's console lines on Linux and did not draw a frame. Fix: the engine draws each drawn canvas as an image in the frame of a host with no `layers` (`WebDocument.canvasImageNodes`, `withCanvasNodes`), and sends the canvas `gpu` commands only to a host that replays them (`gpuReplay`). Rule: a page check for a host is a picture of a frame, not console lines (`tools/ios/test_offline_page_draws.py`). Cost left open: each frame copies the whole canvas into the scene (Linux: render 128 ms and 5.7 MB for the game's 804x1748 canvas, against 7.5 ms with no canvas), and one script turn of the game is 72 to 85 ms, which is the 20 Hz that the phone showed before the fix: https://github.com/danbri/factoidal-core/issues/1502 (canvas page frame cost in hosts with no layers). Repair, 2026-12-08 (issue 1502): a host with compositor layers that sends `compositeCanvas: true` (`native-core` `LayerRequest::augment`) gets each page canvas as a pixel raster that it keeps and changes by the rectangle drawn since the last frame (contract 9.11 of `docs/designissues/2026-12-03-gpu-compositor-layers.md`); the image nodes are made only for a plain frame (`WebDocument.canvasPlanOf`). Two causes found on the way, each with its cost: (a) the turn answer reset the canvas damage after every turn (`WebScripts.drained`), so a frame never saw a drawn rectangle; now only a `gpuReplay` host's turn resets it (`canvasAfterTurn`). (b) Canvas text is shaped with the fonts held when it is drawn, and the view host loaded fonts at the first frame, after the scripts had started: Particle Rex rasters each emoji sprite once at start, found no colour emoji face, and kept a ball for the dinosaur (owner, iPhone, build 0d1c53a7c: "the dino is a ball"). Now `bpk_view_document_start` loads the bundled fonts before the script session starts, and `bundledFonts` reads the string literals of inline canvas scripts (`WebDocument.canvasScriptFonts`). A script that builds its text at run time or comes from a `src` file is not seen by that scan.

## Evidence record

See [`docs/20261201-ios-bubblepopview.md`](../../docs/20261201-ios-bubblepopview.md) for the dated build record and limits. It is linked to [core issue 1337](https://github.com/danbri/factoidal-core/issues/1337). State on 2026-12-03: BubblePopView draws the bundled ident page (CSS and SVG animation) on a physical iPhone, at a frame rate far below the display rate ([core issue 1381](https://github.com/danbri/factoidal-core/issues/1381)). Not verified on a device: sound, touch input, scrolling, link activation, a network request, tabs.

- Where bookmarks and history are stored (no local LWS server, no loopback listener):
  `docs/designissues/2026-12-08-foafnaut-profile-storage.md`.
- Start page (owner, 2026-12-08): the app starts on the new tab page with its feeds; the ident
  page is `foafnaut://app/first`. Measured runs need `-BubblePopStartPage bundled`, which
  `tools/ios/phone.sh run` and `runs` add unless the run names a start page. Record:
  `docs/designissues/2026-12-08-foafnaut-start-page-feeds.md`.

## Trap: a dropped loop answer loses the host action (2026-12-09)

`FrameLoop::take_browser_bits` ends with `wake_bits`, which clears the "host action waits" flag and
returns it as `LOOP_HOST_ACTION`. A caller that drops the answer loses the action. `follow_page_form`
did this, so the pod token that the Settings form saves (`{"podToken":...}`) never reached
`takeHostAction`, and the Keychain kept nothing: Settings showed "Access token: set", then "not set"
after a restart. Cost: one owner test round on the phone (2026-12-09). Fix 35406141ea: a caller that
does not answer the bits calls `note_browser_bits`, which keeps the flag for the tick. Confirmed on the
iPhone the same day: "Access token: set" after the app was closed and opened again.

## Text size, autosizing and the pinch (issue 1568, 2026-12-09)

Record: `docs/designissues/2026-12-09-mobile-text-size.md`; tracking
https://github.com/danbri/factoidal-core/issues/1568 (text size in Settings, readable default, fast
pinch). Settings has `Text size: N%` with Safari's page zoom steps; a pinch saves the website's own
size; the Dynamic Type category goes to the view host (`bpk_set_os_text_category`,
`view-host/src/text_facts.rs`) and the engine multiplies by it. A page with no viewport `meta` in
Boring mode is autosized in Lean (`Layout.autosizeStyles`): 16 px text shows at 17 pt. While the
fingers pinch, the view's transform scales the frame on the screen (no engine call); the scale stays
until the new frame is presented. Records: `bubblepopPinchUpdate`, `bubblepopPinchEnd`,
`bubblepopPinchSettle`, `bubblepopTextSize`. Linux test: `python3 tools/ios/test_text_autosize.py
--lib LIB`. The Objective-C is checked only by `tools/ios/phone.sh host` on the Mac.

## iPhone over Wi-Fi from the Mac: not working yet (2026-12-09)

Xcode 27.3 beta 2, iPhone 17 Pro, same Wi-Fi as the Mac. Off the cable, `devicectl` shows the phone as "unavailable" (CoreDeviceError 1011, "not currently reachable"). Checked and not the cause: the Mac's Tailscale VPN (turned off), Local Network permission (on for claude, Claude, Ghostty, python), the router (mDNS works: AirPlay, Google Cast, Sonos and the Moto's `_adb` service are seen). Re-pairing in Device Hub (the Devices window of Xcode 27) makes the phone advertise `_remotepairing._tcp`, but only on the USB network interfaces; after unplugging it is unreachable again. Still open: a network option for the device in Device Hub. Until then, iPhone installs and runs use the cable. Search for "Device Hub" in Xcode's help when this is next tried.

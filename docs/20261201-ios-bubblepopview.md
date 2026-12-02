# Foafnaut on iPhone and BubblePopView

The Foafnaut iOS host and BubblePopView are tracked in
[core issue 1337](https://github.com/danbri/factoidal-core/issues/1337). The
related native mobile library work is tracked in
[Factoidal issue 1198](https://github.com/danbri/factoidal/issues/1198). The browser
host work uses the existing BubblePopKit session ABI. The native probe builds
both Apple Silicon Simulator and device app bundles with Xcode's clang.
The probe checks UIKit linking, the scene entry point, the bundle plist and
the Mach-O platform. It has no dependency on the engine.

## Toolchain

On the shared Mac, Xcode 27.2 resolves both iOS SDKs. Complete the selected Xcode’s first-launch setup and download the iOS
Simulator runtime from Xcode Settings if `xcrun simctl list runtimes` does
not show an installed iOS runtime. The terminal equivalent is:

```sh
sudo xcodebuild -runFirstLaunch
xcodebuild -downloadPlatform iOS -architectureVariant arm64
xcrun simctl list runtimes
```

An Apple Developer Program membership is unnecessary for this Simulator
probe. Device installation needs signing and a suitable provisioning profile.
The Rust targets for BubbleWrap are `aarch64-apple-ios-sim` for Simulator and
`aarch64-apple-ios` for devices. They are unnecessary for the UIKit-only probe.

```sh
tools/ios/build-probe.sh --check
tools/ios/build-probe.sh iphonesimulator /tmp/foafnaut-ios-simulator
tools/ios/build-probe.sh iphoneos /tmp/foafnaut-ios-device
xcrun simctl list devices available
UDID='replace-with-the-identifier-of-an-available-iPhone'
xcrun simctl bootstatus "$UDID" -b
xcrun simctl install "$UDID" "/tmp/foafnaut-ios-simulator/Foafnaut iOS Probe.app"
xcrun simctl launch "$UDID" org.factoidal.foafnaut.ios-probe
```

On Xcode 27, choose Xcode → Open Developer Tool → Device Hub to view an
iPhone simulator. Select or add the device there if it has not appeared in
the sidebar. The terminal commands above can boot and launch without the
Xcode canvas. Use a fresh output directory for each build. The device artefact is an SDK
compile/link check and has no device provisioning. iOS 18.0 is the probe's
initial deployment target.

On 1 December 2026, both arm64 bundles linked on Xcode 27.2 and passed
plist and Mach-O inspection. The repository's rendering and HTTP/1.1 C
shims also compiled separately to object files on both SDKs with the
Lean 4.33.1 headers. This checks their source-level SDK compatibility.
The Simulator bundle also installed and displayed its UIKit probe screen
on an iPhone Duo running iOS 27.2. The engine runtime and generated Lean C
have yet to be linked for either iOS target.

## Engine and embeddable view

The practical Xcode and cross-compilation notes are in
[`skills/foafnaut-ios/SKILL.md`](../skills/foafnaut-ios/SKILL.md).

Next, compile the generated Lean C and its matching runtime, Init, Std and
native dependencies for the Simulator. Produce a static library with the
existing C session interface and statically link it into a test target.
Use a bundled fixture to create a session, call the engine and release the
reply and session. Package device and Simulator archives as separate slices
when both link successfully. Keep the archive ABI internal until this test
passes.

BubblePopView is the proposed UIKit surface for BubblePopKit's embeddable
WebView API. One view owns one engine session. UIKit owns the view lifecycle,
viewport size and display scale, input delivery and presentation. BubblePopKit
owns the document, navigation decisions, layout, hit testing, drawing plans
and web content execution. Rust may supply networking and other OS services
through the existing host interface.

The first public API should have a navigation request, loading supplied HTML
with a base URL, stopping a load, and delegate events for commit, completion
and failure. Closing the view must cancel outstanding work and release its
session. Keep raw engine command JSON and platform GPU handles private.
Add history and script evaluation once the lifecycle and resource policies
have a tested contract. The view should execute web content through
BubblePopJS and BubblePopWASM.

Use an offline fixture to verify resize, scroll and link input, view
destruction during a load, and isolation between two concurrent views.
Only then add network navigation. The Simulator and device library slices
can serve the trial app and the embeddable view.

## 1 December 2026: Simulator engine compile checkpoint

- Installed Rust standard-library targets `aarch64-apple-ios-sim` and
  `aarch64-apple-ios` for the active Rust 1.100 toolchain. Xcode supplies
  the iOS 27.2 SDKs and Simulator runtime.
- The existing `native-desktop` crate uses `wgpu` 29.0.4 with `metal` and
  `wgsl`. Cargo compiled its iOS Metal dependencies. The crate itself does
  not compile for iOS: its `Window::open` only constructs AppKit or Linux
  handles, its file chooser and popup methods have no UIKit implementation,
  and it has no iOS app lifecycle or view entry point.
- `build-web-render.sh --source-only` completed successfully. Its 820-job
  and 649-job Lean builds, generated Foafnaut C modules, and focused
  renderer checks passed.
- Cross-compiled 703 generated renderer, engine shim and HACL* C sources for
  `arm64-apple-ios18.0-simulator`. The archive is
  `/private/tmp/factoidal-1198-ios-sdk-check/simulator/libweb-render-c-objects.a`.
  `lipo` reports arm64 and `vtool` reports `IOSSIMULATOR`, minimum iOS 18.0,
  SDK 27.2. The build used `L4_AUDIO_NO_DEVICE`; iOS audio output is not
  provided by this archive.
- This is an archive of engine C objects only. It is **not** a linkable
  BubblePopKit library or Foafnaut app. The matching Lean `Init`, `Std` and
  runtime libraries still need iOS target builds. A UIKit lifecycle and
  input bridge also need implementation. No page render, touch, navigation,
  networking or iPhone app has been verified by this checkpoint.
- The first UIKit-only app remains the visible probe built by the previous
  two commits. The Mac and Simulator can use the same Lean render plan and
  WGSL through `wgpu`'s Metal backend; this does not require a new Metal
  renderer plugin.

## Simulator document session

The earlier SVG showcase object references NativeSVG directly. A separate
probe in `tools/ios/SessionProbe.c` exercises the document session ABI.
The local Simulator runtime archives were present by the time this probe
ran. Linking the renderer archive against them exposed missing
`Std.Time.DateTime.Timestamp` initialisation and timestamp arithmetic
symbols. Generating the pinned Lean 4.33.1 `Std/Time` sources and archiving
the resulting Simulator objects let the linker select the needed modules.

To reproduce the probe with matching Simulator archives:

```sh
sdk=$(xcrun --sdk iphonesimulator --show-sdk-path)
xcrun --sdk iphonesimulator clang++ \
  -target arm64-apple-ios18.0-simulator -isysroot "$sdk" \
  -x c tools/ios/SessionProbe.c -x none \
  "$renderer_archive" "$std_time_archive" "$lean_core_archive" \
  "$lean_runtime_archive" "$libuv_archive" -o "$probe"
xcrun vtool -show-build "$probe"
xcrun simctl spawn "$simulator_udid" "$probe" |
  jq -e '.abi == "lean-svg-v1" and .width == 200 and .height == 100
         and .primitiveCount > 0 and (.data | length) > 0'
```

The linked binary targets iOS Simulator 18.0 using SDK 27.2. On a booted
iPhone Duo running iOS 27.2, a session compiled `<p>Foafnaut</p>` into a
200 by 100 scene with 39 painted primitives. This covered session
creation, document compilation and destruction. UIKit presentation, Rust
frame scheduling and animation still need a view integration.

The first view fixture will load the animated cut-paper Foafnaut identity
as HTML or SVG document content. Route the desktop `PageAnimation` clock
and the renderer's animation receipt through the UIKit frame scheduler.
Keep CSS and SMIL evaluation in the engine and exercise the same fixture
through the public view entry.

## Simulator UIKit document view

The probe can also instantiate `BubblePopView` for a bundled HTML file.
UIKit owns the view and display link. The Rust host owns the Lean session
and elapsed time since the first frame, and forwards it as
`animationTime`. Lean supplies rasterised RGBA and the
`nativeAnimation` receipt, which determines whether the view schedules
another frame. The view uses CoreGraphics to present those bytes.

Set the following inputs to build an app for the Simulator:

```sh
export BUBBLEPOP_FIRST_PAGE=/path/to/first-page.html
export BUBBLEPOP_RENDERER="$renderer_archive" BUBBLEPOP_STD_TIME="$std_time_archive"
export BUBBLEPOP_LEAN_CORE="$lean_core_archive" BUBBLEPOP_LEAN_RT="$lean_runtime_archive"
export BUBBLEPOP_LIBUV="$libuv_archive"
tools/ios/build-probe.sh iphonesimulator "$output"
app="$output/BubblePopView Probe.app"
codesign --force --sign - "$app"
xcrun simctl install "$simulator_udid" "$app"
xcrun simctl launch "$simulator_udid" org.factoidal.foafnaut.ios-view-probe
```

The SMIL frame scheduler uses the Lean `nativeAnimation` receipt from
`4cec4660f`. With the earlier Simulator renderer,
the view displayed a static HTML control and the first frame of the
unmodified cut-paper Foafnaut HTML on the primary display. The branch
does not bundle the external artwork. Presentation uses the existing CPU
raster response at UIKit point resolution. Timed capture and device
presentation remain to be checked.

The cut-paper document from the supplied Foafnaut identity ZIP uses CSS
keyframes on inline SVG. On iPhone Duo Simulator, the pre-receipt renderer
returned identical binary answers for the unchanged document at 0, 2000,
6000 and 12000 ms. A separate page script session started at 22 ms and
advanced to 2022 ms with `nextWake:null`, no animated values and no document
commands. Thus the saved image is evidence of the initial frame only. The
engine needs to discover and sample automatic CSS animation for visible
frames independently of page script layout reads. The SVG SMIL clock uses
a separate engine path.

A separate diagnostic copy added a layout read on each
`requestAnimationFrame`. The same Simulator renderer then returned 140
animated overrides and a non-null `nextWake` at both sampled times.
This confirms that the existing CSS animation session can discover the
identity's rules when it measures the document. The original remains
untouched. A fix should reuse `Page.Host.measureNow` or its existing
animation discovery and sampling for presentation, leaving the script
event and layout-read semantics intact.

A browser reference captured at 18 seconds shows four faces and the
Foafnaut word mark. The Simulator screenshot from the unsampled renderer
shows only the vertical colour bands. In a disposable Simulator
diagnostic, sampling the original CSS produced 140 overrides and a wake
receipt, then the Lean document render returned
`unsupported attribute on g: opacity` with zero pixel sections. The
retained group nodes encode transforms and clipping. Fractional group
opacity also needs group compositing so overlapping children receive
opacity once for their combined output. An existing per-leaf SMIL fade
does not preserve that property for overlapping children. The diagnostic
did not change the source artwork.

## CSS presentation and SVG opacity candidate

The view asks the Lean script session for a presentation turn before its
first frame and at subsequent wake receipts. That turn reuses the engine's
measured layout and animation sampling. The host passes animated values
back by their existing render input. Page scripts do not need a layout
read to start the visual timeline.

For SVG groups, the CPU renderer retains each non-opaque group's scope on
its painter-ordered leaves. It composites the members of each scope over
transparent, scales their combined RGBA once, then composites the group
onto its parent. Scopes include SVG placements and use instances so
adjacent groups in separate source trees stay distinct. Ungrouped CPU
scenes still select the flat raster. GPU artifacts refuse scoped opacity
until the GPU renderer can implement it too.

The overlap guard uses a blue rectangle fully covering a red rectangle in
an opacity-0.5 group. Over white the result is RGB 128, 128, 255. This
checks a case a per-child fade would get wrong. It passed during the Lean
raster source build. The retained primitive comparison includes the scopes
so a retained frame cannot reuse a primitive with a different group opacity.


## 2 December 2026: original Foaflets running in the view

After CSS sampling and group opacity worked, the viewport still showed
stripes. The SVG adapter omitted the winning CSS transforms. The document
renderer now resolves animated 2D SVG transforms through the existing
CSS cascade, serialises its affine matrix for the SVG reader and keeps
SVG presentation attributes where there is no supported animated winner.

The original `foafnaut-ident/cut-paper/index.html` (in this repository as
`tools/ios/pages/foafnaut-ident-cut-paper.html`) ran locally as the
first document in BubblePopView on iPhone 17 Pro Simulator, iOS 27.2.
The bundled page retained SHA-256
`0a778c4f717d05ca96666ca0a0463683e8242f9bbea6a2fdf043e0e7c26cc492`.
Captured frames show rain and puddles, the purple and green faces, and
the final four Foaflets, word mark and replay hint. Frame pairs 06–07,
07–10 and 10–12 differ by 272,618, 754,222 and 144,650 pixels respectively.
Local captures are in `/private/tmp/ios1337-animation-v2-frames/`, with
contact sheets `/private/tmp/ios1337-v2-sheet.png` and
`/private/tmp/ios1337-v2-ending.png`.

The SVG's square is aligned at the top in the portrait Simulator. The
browser reference centres it vertically. View input and the hint's tap
action are still pending. Large generated Layout, WebRender and
WebDocument objects used `-O0` in this Simulator preview to get around a
long optimisation pass. Frame rate was not benchmarked.

The package script also builds the Rust glue and links the engine
archives for `iphoneos`. An arm64 device bundle linked successfully and
reached the connected iPhone 17 Pro installer. The phone refused the
ad-hoc signature with `0xe8008014`. Install needs an Apple Development
certificate and the corresponding provisioning profile.

## 2 December 2026: native WebGPU surface bring-up

The UIKit view now uses a `CAMetalLayer` and the Rust view host constructs a
`wgpu` surface with `SurfaceTargetUnsafe::CoreAnimationLayer`. It imports
the desktop `gpu.rs` renderer directly, so Lean's `lean-svg-v1` scene and
render-plan contract and the Rust WebGPU command path are shared. The iOS
host supplies the UIKit surface and the A19 Pro Metal device limits.

An Xcode run on the connected iPhone 17 Pro selected
`Apple A19 Pro GPU (Metal, IntegratedGpu)`. The animated cut-paper fixture
then reached Lean's expected rejection for SVG group opacity. Issue
[factoidal-core#1363](https://github.com/danbri/factoidal-core/issues/1363)
tracks implementing that compositing in the Lean-planned WebGPU path,
including CPU parity and proof requirements. The source artwork remains
unchanged.

For surface bring-up, `tools/ios/fixtures/native-gpu-smoke.html` contains a
small opacity-free document. Its Xcode run selected the same Metal adapter
and produced no Lean or WebGPU frame error. The first view was undersized:
the host passed device-pixel dimensions while Lean defaulted to a 1x CSS
viewport. `BubblePopView` now sends the screen's `zoomUnit` to page layout,
script-session measurement and rendering (3x on the iPhone), matching
Lean's device-pixel contract. The rebuilt app launched; Simulator capture
is currently unavailable because CoreSimulatorService is disconnected.

This verifies the native Metal surface and scene path on hardware, but does
not yet establish frame rate or the original artwork's GPU rendering. Those
remain gated on correct SVG group compositing in Lean.

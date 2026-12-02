---
name: foafnaut-ios
description: Build and inspect the Foafnaut iOS toolchain, generated engine C, and UIKit host. Covers Xcode Simulator setup, target triples, the UIKit probe, current link boundary, BubblePopView design, and the checks required before calling an iOS browser build usable. Read before iOS or iPadOS work on Foafnaut or BubblePopKit.
---

# Foafnaut for iOS

Tracking: [core issue 1337](https://github.com/danbri/factoidal-core/issues/1337) for the Foafnaut host and BubblePopView. The wider native Lean library is in [Factoidal issue 1198](https://github.com/danbri/factoidal/issues/1198).

Read [`skills/foafnaut/AGENT-BRIEF.md`](../foafnaut/AGENT-BRIEF.md), [`skills/foafnaut/SKILL.md`](../foafnaut/SKILL.md), and [`skills/local-lean-rules/SKILL.md`](../local-lean-rules/SKILL.md) first. Follow the repository's shared-Mac build lock and disk rules. Never run a Lake command outside `formal/lean4/`.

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

## Evidence record

See [`docs/20261201-ios-bubblepopview.md`](../../docs/20261201-ios-bubblepopview.md) for the dated build record and limits. It is linked to [core issue 1337](https://github.com/danbri/factoidal-core/issues/1337). No browser rendering, touch handling, network request or physical-device browser session has been verified yet.

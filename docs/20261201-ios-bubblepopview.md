# Foafnaut on iPhone and BubblePopView

The native mobile library is tracked in
[Factoidal #1198](https://github.com/danbri/factoidal/issues/1198). The browser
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

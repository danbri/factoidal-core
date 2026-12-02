# BubblePopView on a physical iPhone

The `BubblePopView` application target compiles the same Objective-C view
and links the Rust bridge and the Lean renderer. Use `iphoneos` archives
here. The Simulator probe remains available through `../build-probe.sh`.

From the repository root, use the same `BUBBLEPOP_FIRST_PAGE` and five
archive variables as the direct build script, pointing to device builds.
Then run:

```sh
tools/ios/signing/prepare-inputs.sh
open tools/ios/signing/BubblePopView.xcodeproj
```

The script stages the assets and archives in
`/private/tmp/bubblepopview-signing`. To use another directory, pass it to
the script and override `BUBBLEPOP_INPUTS` in Xcode.

In Xcode Settings → Accounts, add the Apple account for local development.
Select the BubblePopView target and open Signing & Capabilities. Keep
automatic signing enabled and choose your Personal Team. Select the
connected iPhone as the run destination and run the app. If Xcode reports
that the bundle identifier is already registered to another team, use a
unique local bundle identifier in the target settings. The iPhone must
trust the Mac and have Developer Mode enabled. Keep local team and bundle
identifier selections out of source commits.

For a build check without an account or an attached iPhone:

```sh
xcodebuild -project tools/ios/signing/BubblePopView.xcodeproj \
  -scheme BubblePopView -destination 'generic/platform=iOS' \
  -derivedDataPath /private/tmp/bubblepopview-device-build \
  CODE_SIGNING_ALLOWED=NO build
```

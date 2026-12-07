#!/usr/bin/env bash
set -euo pipefail

# Set the explicit matching static archives to build the document view.
# This leaves the SDK-only probe available for both Apple targets.
usage() {
  printf 'Usage: %s --check | <iphonesimulator|iphoneos> <output-directory>\n' "$0" >&2
  exit 2
}

if [[ ${1:-} == --check && $# -eq 1 ]]; then
  xcodebuild -version
  for sdk in iphonesimulator iphoneos; do
    printf '%s SDK: %s\n' "$sdk" "$(xcrun --sdk "$sdk" --show-sdk-path)"
  done
  if ! xcrun simctl list runtimes; then
    printf 'Simulator unavailable. Install Xcode’s iOS platform components and runtime to launch the probe.\n' >&2
    exit 1
  fi
  exit 0
fi

[[ $# -eq 2 ]] || usage
minimum=18.0
case "$1" in
  iphonesimulator)
    triple="arm64-apple-ios${minimum}-simulator"
    platform=IOSSIMULATOR
    bundle_platform=iPhoneSimulator
    rust_target=aarch64-apple-ios-sim
    ;;
  iphoneos)
    triple="arm64-apple-ios${minimum}"
    platform=IOS
    bundle_platform=iPhoneOS
    rust_target=aarch64-apple-ios
    ;;
  *) usage ;;
esac

source_dir=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
sdk_path=$(xcrun --sdk "$1" --show-sdk-path)
mkdir -p "$2"
output_dir=$(cd "$2" && pwd)
app_name='Foafnaut iOS Probe'
bundle_identifier=org.factoidal.foafnaut.ios-probe
if [[ -n ${BUBBLEPOP_FIRST_PAGE:-} ]]; then
  app_name='BubblePopView Probe'
  bundle_identifier=org.factoidal.foafnaut.ios-view-probe
fi
app="$output_dir/$app_name.app"
if [[ -e "$app" || -L "$app" ]]; then
  printf 'Refusing to replace %s\n' "$app" >&2
  exit 1
fi

stage=$(mktemp -d "$output_dir/.foafnaut-ios-probe.XXXXXX")
trap 'rm -rf -- "$stage"' EXIT
bundle="$stage/$app_name.app"
mkdir "$bundle"
binary="$bundle/FoafnautIOSProbe"
sources=("$source_dir/Probe.m")
link=()
if [[ -n ${BUBBLEPOP_FIRST_PAGE:-} ]]; then
  cp -- "$BUBBLEPOP_FIRST_PAGE" "$bundle/FirstPage.html"
  cargo build --release --manifest-path "$source_dir/view-host/Cargo.toml" \
    --target "$rust_target" --target-dir "$output_dir/cargo-target"
  cp -- "$output_dir/cargo-target/$rust_target/release/libbubblepop_ios_view_host.a" \
    "$stage/libview_host.a"
  sources+=(-DBUBBLEPOP_VIEW_PROBE "$source_dir/BubblePopView.m")
  link+=("$stage/libview_host.a" "${BUBBLEPOP_RENDERER:?}" "${BUBBLEPOP_STD_TIME:?}"
    "${BUBBLEPOP_LEAN_CORE:?}" "${BUBBLEPOP_LEAN_RT:?}" "${BUBBLEPOP_LIBUV:?}" -lc++)
fi

xcrun --sdk "$1" clang -target "$triple" -isysroot "$sdk_path" -fobjc-arc \
  -Wall -Wextra -Werror "${sources[@]}" "${link[@]}" -framework UIKit -framework Foundation -framework CoreGraphics -framework QuartzCore -framework Metal -framework Security -framework CoreFoundation -framework CoreText -o "$binary"

cat > "$bundle/Info.plist" <<PLIST
<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">
<plist version="1.0">
<dict>
    <key>CFBundleIdentifier</key><string>$bundle_identifier</string>
    <key>CFBundleName</key><string>$app_name</string>
    <key>CFBundleExecutable</key><string>FoafnautIOSProbe</string>
    <key>CFBundlePackageType</key><string>APPL</string>
    <key>CFBundleShortVersionString</key><string>1.0</string>
    <key>CFBundleVersion</key><string>1</string>
    <key>CFBundleSupportedPlatforms</key><array><string>$bundle_platform</string></array>
    <key>MinimumOSVersion</key><string>$minimum</string>
    <key>UIDeviceFamily</key><array><integer>1</integer><integer>2</integer></array>
    <key>UILaunchScreen</key><dict/>
    <key>UIApplicationSceneManifest</key>
    <dict>
        <key>UIApplicationSupportsMultipleScenes</key><false/>
        <key>UISceneConfigurations</key>
        <dict>
            <key>UIWindowSceneSessionRoleApplication</key>
            <array><dict>
                <key>UISceneConfigurationName</key><string>Probe</string>
                <key>UISceneDelegateClassName</key><string>ProbeSceneDelegate</string>
            </dict></array>
        </dict>
    </dict>
</dict>
</plist>
PLIST

plutil -lint "$bundle/Info.plist"
actual_platform=$(xcrun vtool -show-build "$binary" | awk '$1 == "platform" { print $2 }')
if [[ "$actual_platform" != "$platform" ]]; then
  printf 'Expected Mach-O platform %s, got %s\n' "$platform" "$actual_platform" >&2
  exit 1
fi
mv "$bundle" "$app"
printf 'Built arm64 %s probe at %s\n' "$platform" "$app"

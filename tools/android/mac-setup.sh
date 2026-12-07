#!/usr/bin/env bash
# Install the smallest Android toolchain that builds Foafnaut for Android on a Mac
# (https://github.com/danbri/factoidal-core/issues/1495). No Android Studio, no emulator image,
# no sudo. Skill: skills/foafnaut-android/SKILL.md, "Build on the Mac".
#
#   tools/android/mac-setup.sh [--print-commands]
#
# Installs, smallest first, under $ANDROID_HOME (default ~/Library/Android/sdk):
#   command-line tools (sdkmanager), platform-tools (adb), build-tools;35.0.0, platforms;android-35,
#   ndk;27.2.12479018 (NDK r27c, the version of the Linux build), and the Rust target
#   aarch64-linux-android. A debug signing key goes to ~/.android/debug.keystore (outside the
#   repository) when there is none. Prints the disk space used at the end.
# Needs: Java 17 or later (sdkmanager), curl, unzip, rustup. Each step that is already done is
# skipped, so the script can run again.
set -euo pipefail

PRINT=0
[ "${1:-}" = "--print-commands" ] && PRINT=1
SDK=${ANDROID_HOME:-$HOME/Library/Android/sdk}
CLT_ZIP=commandlinetools-mac-11076708_latest.zip
NDK_VERSION=27.2.12479018
PACKAGES=("platform-tools" "build-tools;35.0.0" "platforms;android-35" "ndk;$NDK_VERSION")

run() {
  if [ "$PRINT" = 1 ]; then printf '%s\n' "$*"; else printf '+ %s\n' "$*"; "$@"; fi
}

if [ "$PRINT" = 0 ]; then
  [ "$(uname -s)" = Darwin ] || { echo "mac-setup: this script is for macOS (uname: $(uname -s))" >&2; exit 2; }
  JV=$(java -version 2>&1 | awk -F'"' '/version/ {print $2}' | cut -d. -f1 || true)
  if [ -z "$JV" ] || [ "$JV" -lt 17 ]; then
    echo "mac-setup: sdkmanager needs Java 17 or later (found: ${JV:-none}). One way: brew install openjdk@17" >&2
    exit 2
  fi
  command -v rustup >/dev/null || { echo "mac-setup: rustup not found (https://rustup.rs)" >&2; exit 2; }
fi

echo "# Android SDK directory: $SDK"
run mkdir -p "$SDK/cmdline-tools"
if [ "$PRINT" = 1 ] || [ ! -x "$SDK/cmdline-tools/latest/bin/sdkmanager" ]; then
  run curl -fL -o "$SDK/$CLT_ZIP" "https://dl.google.com/android/repository/$CLT_ZIP"
  run rm -rf "$SDK/cmdline-tools/latest" "$SDK/cmdline-tools/cmdline-tools"
  run unzip -q "$SDK/$CLT_ZIP" -d "$SDK/cmdline-tools"
  run mv "$SDK/cmdline-tools/cmdline-tools" "$SDK/cmdline-tools/latest"
  run rm -f "$SDK/$CLT_ZIP"
fi
# sdkmanager asks to accept each licence; `yes` accepts them (the Android SDK licence terms).
if [ "$PRINT" = 1 ]; then
  echo "yes | $SDK/cmdline-tools/latest/bin/sdkmanager --sdk_root=$SDK ${PACKAGES[*]}"
else
  echo "+ yes | sdkmanager --sdk_root=$SDK ${PACKAGES[*]}"
  RC=0; yes | "$SDK/cmdline-tools/latest/bin/sdkmanager" --sdk_root="$SDK" "${PACKAGES[@]}" >/dev/null || RC=$?
  # yes ends with SIGPIPE when sdkmanager ends; only sdkmanager's own status counts.
  [ "$RC" = 0 ] || [ "$RC" = 141 ] || { echo "mac-setup: sdkmanager failed (exit $RC)" >&2; exit 1; }
fi
run rustup target add aarch64-linux-android

NDK="$SDK/ndk/$NDK_VERSION"
CLANG="$NDK/toolchains/llvm/prebuilt/darwin-x86_64/bin/clang"
if [ "$PRINT" = 1 ]; then
  echo "lipo -archs $CLANG   # arm64 in the list: runs on Apple Silicon with no Rosetta"
else
  ARCHS=$(lipo -archs "$CLANG" 2>/dev/null || file -b "$CLANG")
  echo "NDK clang architectures: $ARCHS"
  case "$ARCHS" in
    *arm64*) ;;
    *) if [ "$(uname -m)" = arm64 ] && ! /usr/bin/pgrep -q oahd; then
         echo "mac-setup: the NDK clang has no arm64 slice and Rosetta is not running: softwareupdate --install-rosetta" >&2
         exit 2
       fi ;;
  esac
fi

KEY="$HOME/.android/debug.keystore"
if [ "$PRINT" = 1 ] || [ ! -f "$KEY" ]; then
  run mkdir -p "$HOME/.android"
  run keytool -genkeypair -keystore "$KEY" -storepass android -alias androiddebugkey -keypass android \
    -keyalg RSA -keysize 2048 -validity 10000 -dname CN=debug
fi

if [ "$PRINT" = 1 ]; then
  echo "du -sh $SDK $HOME/.rustup/toolchains/*/lib/rustlib/aarch64-linux-android"
else
  echo "# disk used:"
  du -sh "$SDK" "$HOME"/.rustup/toolchains/*/lib/rustlib/aarch64-linux-android 2>/dev/null || true
  echo "# next: tools/android/mac-build.sh (export ANDROID_HOME=$SDK ANDROID_NDK_HOME=$NDK)"
fi

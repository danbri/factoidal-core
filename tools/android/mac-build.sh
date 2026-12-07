#!/usr/bin/env bash
# Build Foafnaut for Android on a Mac and install it on a phone over USB-C
# (https://github.com/danbri/factoidal-core/issues/1495). Run tools/android/mac-setup.sh first.
# Skill: skills/foafnaut-android/SKILL.md, "Build on the Mac" (the steps on the phone are there).
#
#   tools/android/mac-build.sh [--print-commands] [--web-render-dir DIR] [--no-install]
#                              [--jobs N] [--clean]
#
# 1. The engine C lists: --web-render-dir names the directory that
#    labs/demos/foafnaut/build-web-render.sh wrote (for example the iOS phone build tree,
#    /private/tmp/factoidal-<commit>/labs/demos/foafnaut/.build/web-render). Without it this
#    script runs `build-web-render.sh --source-only` in this checkout (a Lean build: more than
#    1 GB in formal/lean4/.lake). The lists and the hand-written C come from that tree; the Rust
#    host comes from this checkout, so both must be of the same commit (trap 5 of the skill).
# 2. tools/android/build-device.sh fetch core-c runtime libuv core engine host apk, at -O3, with
#    the NDK's darwin-x86_64 directory (universal binaries). Output in $BUBBLEPOP_WORK
#    (default ~/Library/Caches/foafnaut-android/arm64-v8a, 3 to 4 GB).
# 3. adb install -r of the APK when one device is connected, then 60 s of logcat.
# --clean removes the build output (not the APK and the symbols) at the end.
set -euo pipefail

HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
REPO=$(cd "$HERE/../.." && pwd)
PRINT=0; WR=""; INSTALL=1; JOBS=""; CLEAN=0
while [ $# -gt 0 ]; do
  case "$1" in
    --print-commands) PRINT=1 ;;
    --web-render-dir) WR=$2; shift ;;
    --no-install) INSTALL=0 ;;
    --jobs) JOBS=$2; shift ;;
    --clean) CLEAN=1 ;;
    *) echo "mac-build: unknown option $1" >&2; exit 2 ;;
  esac
  shift
done

export ANDROID_HOME=${ANDROID_HOME:-$HOME/Library/Android/sdk}
export ANDROID_NDK_HOME=${ANDROID_NDK_HOME:-$ANDROID_HOME/ndk/27.2.12479018}
export BUBBLEPOP_WORK=${BUBBLEPOP_WORK:-$HOME/Library/Caches/foafnaut-android/arm64-v8a}
export BUBBLEPOP_NDK_HOST=${BUBBLEPOP_NDK_HOST:-darwin-x86_64}
export PATH="$HOME/.elan/bin:$HOME/.cargo/bin:$PATH"
JOBS=${JOBS:-$( (sysctl -n hw.ncpu 2>/dev/null || nproc) )}
ADB="$ANDROID_HOME/platform-tools/adb"

run() {
  if [ "$PRINT" = 1 ]; then printf '%s\n' "$*"; else printf '+ %s\n' "$*"; "$@"; fi
}

# build-device.sh prints its own commands in print mode.
build_device() {
  if [ "$PRINT" = 1 ]; then "$HERE/build-device.sh" --print-commands "$@"
  else printf '+ build-device.sh %s\n' "$*"; "$HERE/build-device.sh" "$@"; fi
}

if [ "$PRINT" = 0 ]; then
  for need in "$ANDROID_NDK_HOME/toolchains/llvm/prebuilt/$BUBBLEPOP_NDK_HOST/bin/clang" \
              "$ANDROID_HOME/build-tools/35.0.0/apksigner" "$ANDROID_HOME/platforms/android-35/android.jar"; do
    [ -e "$need" ] || { echo "mac-build: $need not found: run tools/android/mac-setup.sh" >&2; exit 2; }
  done
  command -v lean >/dev/null || { echo "mac-build: lean not found (elan)" >&2; exit 2; }
  echo "# free disk before the build:"; df -h "$HOME" | tail -1
fi

if [ -z "$WR" ]; then
  WR="$REPO/labs/demos/foafnaut/.build/web-render"
  run "$REPO/labs/demos/foafnaut/build-web-render.sh" --source-only
fi

build_device --jobs "$JOBS" --web-render-dir "$WR" \
  fetch core-c runtime libuv core engine host apk
APK="$BUBBLEPOP_WORK/apk/Foafnaut.apk"
[ "$PRINT" = 0 ] && ls -l "$APK"

if [ "$INSTALL" = 1 ]; then
  if [ "$PRINT" = 1 ]; then
    echo "$ADB devices -l   # one device in state 'device' (not 'unauthorized': accept the key on the phone)"
  else
    COUNT=$("$ADB" devices | awk 'NR>1 && $2=="device"' | wc -l | tr -d ' ')
    if [ "$COUNT" != 1 ]; then
      "$ADB" devices -l
      echo "mac-build: $COUNT devices ready; connect the phone with USB debugging on (skill, 'On the phone')" >&2
      exit 3
    fi
  fi
  build_device install logcat 60
fi

if [ "$CLEAN" = 1 ]; then
  run rm -rf "$BUBBLEPOP_WORK/core-obj" "$BUBBLEPOP_WORK/time-obj" "$BUBBLEPOP_WORK/engine-obj" \
    "$BUBBLEPOP_WORK/rt-obj" "$BUBBLEPOP_WORK/cargo-target" "$BUBBLEPOP_WORK/libuv-build"
fi
[ "$PRINT" = 0 ] && { echo "# disk used by the build:"; du -sh "$BUBBLEPOP_WORK"; }
exit 0

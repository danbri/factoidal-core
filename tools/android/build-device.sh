#!/usr/bin/env bash
# Build the Foafnaut engine and the Android host (https://github.com/danbri/factoidal-core/issues/1495).
#
#   tools/android/build-device.sh [--print-commands] [--jobs N] [--page FILE] STEP...
#
# Steps: fetch core-c runtime libuv core engine check host apk install logcat [SECONDS] all
# Flags come from tools/ios/build_device_lib.py (function flag_groups); this file only starts
# tools/android/build_android_lib.py, which changes the target words. Environment:
# ANDROID_NDK_HOME (NDK r27c), ANDROID_HOME (SDK with platforms;android-35, build-tools;35.0.0).
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
exec python3 "$here/build_android_lib.py" "$@"

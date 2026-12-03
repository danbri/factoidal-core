#!/usr/bin/env bash
# Build the Foafnaut engine and the BubblePopView app for an iPhone from one set of flags.
#
#   tools/ios/build-device.sh [--sdk iphoneos|iphonesimulator] [--print-commands] [--jobs N]
#       [--audio device|none] [--compile-commands FILE] STEP...
#
# Steps: fetch core-c runtime libuv core engine inputs app install console [SECONDS] all
# `all` runs fetch core-c runtime libuv core engine inputs app (not install, not console).
# Each step can be run again; a compile is skipped when its object is newer than its source and
# the command line is the same as the recorded one.
#
# This file only starts tools/ios/build_device_lib.py, which holds every flag (function
# `flag_groups`) and every step. Python 3 is /usr/bin/python3 on macOS. Steps runtime, libuv, core-c,
# core and engine ran on a Mac (2026-12-03); fetch, inputs, app, install and console are not yet run on a Mac. Environment variables: see tools/ios/signing/README.md.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
exec python3 "$here/build_device_lib.py" "$@"

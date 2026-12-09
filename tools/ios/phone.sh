#!/usr/bin/env bash
# The iPhone build-and-run routine of the Foafnaut test app (BubblePopView).
#
#   tools/ios/phone.sh [--print-commands] SUBCOMMAND ARGS...
#
#   review BRANCH                         fetch; print the full commit id and the review diffs
#   apply SHA [--base SHA] [--force-local] write the commit's files into the build tree
#   host --sha SHA --page-sha256 HEX [--page PATH]   host files of SHA, page check, compile checks
#                                         (cheap: run before `source`)
#   source                                Lean source build (build-web-render.sh, no tests)
#   engine                                build-device.sh runtime engine
#   app                                   build-device.sh inputs app; page check in the .app
#   build --sha SHA --page-sha256 HEX     host, engine, app
#   install                               install a kept copy of the app (never uninstalls)
#   lockstate                             lock state of the phone (read only)
#   run NAME SECONDS [--window] [--start bundled|newtab|rex] [-- LAUNCH ARGUMENTS]
#   runs FILE [--window]                  one run for each line: NAME SECONDS [--window] ARGS...
#   wait-for FILE PATTERN SECONDS         wait for a marker line in a log
#
# Each subcommand writes a log under $BUBBLEPOP_PHONE_WORK/out/logs and ends with the line
# PHONE_<STEP>_DONE rc=N. A person reads the output of `review` before `apply`.
#
# This file only starts tools/ios/phone_lib.py, which holds every step. Variables:
# tools/ios/signing/README.md, section "Phone build routine". Test (Linux, no Xcode):
# python3 tools/ios/test_phone.py. Status 2026-12-03: not yet run on a Mac.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
exec python3 "$here/phone_lib.py" "$@"

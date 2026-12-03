#!/bin/bash
# buildslot.sh [-w SECONDS] [-p PRIORITY] COMMAND...
# Run COMMAND while this process holds one of two build slots of the cloud container.
#
# Why two: measured 2026-12-03 17:10 UTC, the Lean part of a lab build is one `lean` process at
# 99% of one core and 0.7 GB resident, on a machine with 4 cores and 14 GB available. One build at
# a time left 3 cores idle and made a queue of 4 builds (25 to 45 minutes each).
#
# Slot 1 is /tmp/factoidal-lean-build.lock, the lock of the builds that were started with
# `flock -w N /tmp/factoidal-lean-build.lock`: those keep working and count as slot 1.
# Slot 2 is /tmp/factoidal-lean-build-2.lock.
# Slot 3 is /tmp/factoidal-lean-build-3.lock, for a build with priority 1 only.
#
# The command gets COMPILE_JOBS=2 and CARGO_BUILD_JOBS=2 unless they are set, so that the C parts
# of two builds use 4 jobs together. The command does not inherit the lock descriptor.
# Exit code: that of COMMAND; 75 when no slot was free in SECONDS (default 5400).
#
# PRIORITY (default 5; a lower number goes first): a waiting build does not take a free slot while
# a live waiter with a lower number is registered in /tmp/factoidal-build-queue. Use 1 for the
# build of an open speed win on the device (CLAUDE.md, owner, 2026-12-03: work on a tool, a record
# or a new surface never takes the build of the largest open speed win), 8 for a tool, a record or
# a new surface. Cost of not having this: at 17:35 UTC on 2026-12-03 four builds waited for two
# slots, and the build of a new surface could take a slot before the build that decides the GPU
# layers work. A waiter started with an older copy of this script has no entry and is not seen.
# A time that goes into a record is measured when `uptime` shows a load under 2, or the record
# gives the load. Counts (layouts, instructions, render calls) do not depend on the load.
set -u
wait_s=5400
prio=5
while :; do
  case "${1:-}" in
    -w) wait_s=$2; shift 2;;
    -p) prio=$2; shift 2;;
    *) break;;
  esac
done
[ $# -ge 1 ] || { echo "usage: buildslot.sh [-w SECONDS] [-p PRIORITY] COMMAND..." >&2; exit 64; }
case "$prio" in [1-9]) ;; *) echo "buildslot.sh: PRIORITY is 1 to 9" >&2; exit 64;; esac
# For tools/test_buildslot.sh only: BUILDSLOT_DIR (default /tmp) and BUILDSLOT_POLL (seconds, 10).
dir=${BUILDSLOT_DIR:-/tmp}
poll=${BUILDSLOT_POLL:-10}
queue=$dir/factoidal-build-queue
mkdir -p "$queue"
me="$queue/$prio.$$"
: > "$me"
trap 'rm -f "$me"' EXIT
# 0 when a live waiter with a lower number is registered; entries of dead processes are removed.
lower_waits() {
  local f base p pid
  for f in "$queue"/*; do
    [ -e "$f" ] || continue
    base=${f##*/}; p=${base%%.*}; pid=${base#*.}
    if ! kill -0 "$pid" 2>/dev/null; then rm -f "$f"; continue; fi
    if [ "$p" -lt "$prio" ]; then return 0; fi
  done
  return 1
}
end=$(( $(date +%s) + wait_s ))
export COMPILE_JOBS=${COMPILE_JOBS:-2}
export CARGO_BUILD_JOBS=${CARGO_BUILD_JOBS:-2}
while :; do
  slots=("$dir/factoidal-lean-build.lock" "$dir/factoidal-lean-build-2.lock")
  # Slot 3 is for priority 1 only (owner, 2026-12-03: "Just ship layers"): at 18:11 UTC the layers
  # build waited while two builds used 2 of 4 cores (one `lean`, one `clang` on one file).
  if [ "$prio" -eq 1 ]; then slots+=("$dir/factoidal-lean-build-3.lock"); fi
  for slot in "${slots[@]}"; do
    if lower_waits; then break; fi
    exec 9>>"$slot"
    if flock -n 9; then
      rm -f "$me"
      echo "BUILD_SLOT $slot $(date -u +%H:%M:%S)"
      rc=0
      "$@" 9>&- || rc=$?
      echo "BUILD_SLOT_DONE rc=$rc $(date -u +%H:%M:%S)"
      exit "$rc"
    fi
    exec 9>&-
  done
  if [ "$(date +%s)" -ge "$end" ]; then
    echo "BUILD_SLOT no slot free in ${wait_s}s" >&2
    exit 75
  fi
  sleep "$poll"
done

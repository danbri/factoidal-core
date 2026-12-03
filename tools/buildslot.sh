#!/bin/bash
# buildslot.sh [-w SECONDS] COMMAND...
# Run COMMAND while this process holds one of two build slots of the cloud container.
#
# Why two: measured 2026-12-03 17:10 UTC, the Lean part of a lab build is one `lean` process at
# 99% of one core and 0.7 GB resident, on a machine with 4 cores and 14 GB available. One build at
# a time left 3 cores idle and made a queue of 4 builds (25 to 45 minutes each).
#
# Slot 1 is /tmp/factoidal-lean-build.lock, the lock of the builds that were started with
# `flock -w N /tmp/factoidal-lean-build.lock`: those keep working and count as slot 1.
# Slot 2 is /tmp/factoidal-lean-build-2.lock.
#
# The command gets COMPILE_JOBS=2 and CARGO_BUILD_JOBS=2 unless they are set, so that the C parts
# of two builds use 4 jobs together. The command does not inherit the lock descriptor.
# Exit code: that of COMMAND; 75 when no slot was free in SECONDS (default 5400).
# A time that goes into a record is measured when `uptime` shows a load under 2, or the record
# gives the load. Counts (layouts, instructions, render calls) do not depend on the load.
set -u
wait_s=5400
if [ "${1:-}" = -w ]; then wait_s=$2; shift 2; fi
[ $# -ge 1 ] || { echo "usage: buildslot.sh [-w SECONDS] COMMAND..." >&2; exit 64; }
end=$(( $(date +%s) + wait_s ))
export COMPILE_JOBS=${COMPILE_JOBS:-2}
export CARGO_BUILD_JOBS=${CARGO_BUILD_JOBS:-2}
while :; do
  for slot in /tmp/factoidal-lean-build.lock /tmp/factoidal-lean-build-2.lock; do
    exec 9>>"$slot"
    if flock -n 9; then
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
  sleep 10
done

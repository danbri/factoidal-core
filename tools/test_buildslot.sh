#!/bin/bash
# Test of tools/buildslot.sh: the exit code of the command, exit 75 with no free slot, and the
# priority rule (a waiter with a lower number takes a free slot first). Uses its own directory,
# not the real slots. Run: bash tools/test_buildslot.sh   (exit 0 = pass; about 10 s)
set -u
here=$(cd "$(dirname "$0")" && pwd)
d=$(mktemp -d)
trap 'kill $(jobs -p) 2>/dev/null; rm -rf "$d"' EXIT
export BUILDSLOT_DIR=$d BUILDSLOT_POLL=1
fail=0
check() { if [ "$2" = "$3" ]; then echo "ok   $1"; else echo "FAIL $1: got '$2', want '$3'"; fail=1; fi; }

rc=0; bash "$here/buildslot.sh" bash -c 'exit 7' >/dev/null || rc=$?
check "exit code of the command" "$rc" 7

# hold both slots
flock "$d/factoidal-lean-build.lock" sleep 4 &
flock "$d/factoidal-lean-build-2.lock" sleep 30 &
sleep 0.5
rc=0; bash "$here/buildslot.sh" -w 1 true >/dev/null 2>&1 || rc=$?
check "exit 75 when no slot is free in time" "$rc" 75

# a waiter with priority 8 starts first, then one with priority 1; slot 1 becomes free after 4 s
bash "$here/buildslot.sh" -p 8 bash -c "echo low >> $d/order" >/dev/null &
sleep 0.5
bash "$here/buildslot.sh" -p 1 bash -c "echo high >> $d/order; sleep 2" >/dev/null &
wait %3 %4
check "priority 1 runs before priority 8" "$(tr '\n' ' ' < "$d/order")" "high low "
check "queue entries are removed" "$(ls "$d/factoidal-build-queue" | wc -l)" 0
rc=0; bash "$here/buildslot.sh" -p 0 true >/dev/null 2>&1 || rc=$?
check "a priority that is not 1 to 9 is refused" "$rc" 64
exit $fail

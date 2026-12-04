#!/usr/bin/env bash
# Count the instructions of chosen engine calls with callgrind: web_session_new, the start query,
# and the script turn and the render call of each chosen request (one dump for each, threads apart).
# Usage: callgrind-gates.sh LIB RECORDING TARGETS OUTDIR
#   LIB        engine library (libweb-render.so of a lab build)
#   RECORDING  file written by tools/ios/replay-frame-loop.py --record
#   TARGETS    request indexes, separated by commas: "0" is turn 1 of the page, "11" a later turn
#   OUTDIR     result directory (made; old dumps in it are removed)
# Result: OUTDIR/callgrind.out.<N>-<T>, where N is the line number of the call in OUTDIR/labels.txt
# and T the thread (01 is the thread that makes the call; the others are Lean workers). Read with
#   grep '^summary:' OUTDIR/callgrind.out.3-01
#   callgrind_annotate --inclusive=yes OUTDIR/callgrind.out.3-01
# OUTDIR/run.jsonl has one line for each gated call (time under callgrind, answer head).
# Sample result: tools/ios/perf/callgrind-gates-sample.txt. Record of the method:
# docs/designissues/2026-12-03-bubblepopview-frame-path.md section 9.25; issue
# https://github.com/danbri/factoidal-core/issues/1398 (the first second of a page serves 1 frame).
# Exit 0 when the driver ends with code 0, 1 on a failure, 2 on a usage error.
set -euo pipefail
[ $# -eq 4 ] || { sed -n '4,8p' "$0"; exit 2; }
LIB=$(realpath "$1"); REC=$(realpath "$2"); T=$3; OUT=$(realpath -m "$4")
HERE=$(cd "$(dirname "$0")" && pwd); REPO=$(cd "$HERE/../../.." && pwd)
rm -rf "$OUT"; mkdir -p "$OUT"; cd "$OUT"
echo "start $(date -u +%T) load: $(cut -d' ' -f1-3 /proc/loadavg)"
REPO=$REPO FOAFNAUT_AUDIO_SINK=null timeout 3000 valgrind --tool=callgrind --separate-threads=yes \
  --callgrind-out-file="$OUT/callgrind.out" \
  python3 "$HERE/callgrind-gates.py" "$LIB" "$REC" "$T" > run.jsonl 2> run.err &
VPID=$!
k=0
while true; do
  until [ -f ready ] || [ -f done ] || ! kill -0 $VPID 2>/dev/null; do sleep 0.5; done
  [ -f ready ] || break
  read -r PID LABEL < ready; rm -f ready
  case "$PID" in ''|*[!0-9]*) echo "bad pid '$PID'"; kill $VPID; exit 1;; esac
  callgrind_control -z "$PID" > /dev/null
  touch go
  until [ -f ran ]; do sleep 0.2; done
  rm -f ran go
  callgrind_control -d "$PID" > /dev/null
  k=$((k+1)); echo "$k $LABEL" >> labels.txt
  touch next
done
RC=0; wait $VPID || RC=$?
echo "end $(date -u +%T) load: $(cut -d' ' -f1-3 /proc/loadavg) rc=$RC dumps=$k"
[ "$RC" -eq 0 ] || exit 1

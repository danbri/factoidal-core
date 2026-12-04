#!/usr/bin/env bash
# Count the instructions of N steady render calls of the engine library with callgrind.
# Usage: callgrind-render.sh LIB RECORDING FIRST LAST CALLS OUTDIR
#   RECORDING is a file written by tools/ios/replay-frame-loop.py --record.
#   FIRST LAST select the recorded requests to send (LAST not included).
# Instrumentation starts after three warm-up calls, so the first layout is not counted.
# Result: OUTDIR/callgrind.out.1; read it with
#   callgrind_annotate --inclusive=yes --threshold=99.9 OUTDIR/callgrind.out.1
# OUTDIR may be relative to the current directory. Exit 0 when the dump is written, else 1.
set -euo pipefail
LIB=$(realpath "$1"); REC=$(realpath "$2"); FIRST=$3; LAST=$4; CALLS=$5; OUT=$(realpath -m "$6")
HERE=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$OUT"; cd "$OUT"; rm -f ready go ran quit callgrind.out*
valgrind --tool=callgrind --instr-atstart=no --callgrind-out-file="$PWD/callgrind.out" \
  python3 "$HERE/callgrind-loop.py" "$LIB" "$REC" "$FIRST" "$LAST" "$CALLS" > run.log 2>&1 &
for _ in $(seq 1 1200); do [ -f ready ] && break; sleep 0.5; done
[ -f ready ] || { echo "engine did not reach the warm-up end; see $OUT/run.log" >&2; exit 1; }
PID=$(cat ready)
callgrind_control -i on "$PID" > /dev/null
touch go
for _ in $(seq 1 3600); do [ -f ran ] && break; sleep 0.5; done
[ -f ran ] || { echo "render calls did not finish; see $OUT/run.log" >&2; exit 1; }
callgrind_control -d "$PID" > /dev/null
callgrind_control -i off "$PID" > /dev/null
touch quit
# the job exits with the status of python under valgrind; the dump decides the result
JOB_RC=0; wait || JOB_RC=$?
[ -f "$OUT/callgrind.out.1" ] || { echo "no dump of the measured calls (job exit $JOB_RC); see $OUT/run.log" >&2; exit 1; }
ls -la "$OUT"/callgrind.out.1

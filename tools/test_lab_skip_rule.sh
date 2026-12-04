#!/bin/bash
# Test of the LAB_SKIP rule of labs/demos/foafnaut/build-web-render.sh (lab_module_current) on a small
# file fixture, with no Lean compile (https://github.com/danbri/factoidal-core/issues/1390).
# The function is read from the script itself, so the test checks the code that the build runs.
# Cases: a complete module is skipped; a module named in lab-compiling.txt (a compile that did not end,
# so its .c can be truncated) is compiled again; an empty .olean or .c is compiled again; a formal
# .trace newer than the module compiles it again with the time rule and not with an equal fingerprint.
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
SCRIPT="$ROOT/labs/demos/foafnaut/build-web-render.sh"
FN=$(awk '/^lab_module_current\(\)\{/{p=1} p{print} p&&/^\}/{exit}' "$SCRIPT")
[ -n "$FN" ] || { echo "lab_module_current not found in $SCRIPT" >&2; exit 2; }
eval "$FN"

T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
BUILD="$T/build"; LAB="$T/lab"; PROJECT="$T/project"
mkdir -p "$BUILD/olean" "$BUILD/ir" "$LAB" "$PROJECT/.lake/build/lib/lean"
touch -d '2026-12-01 10:00' "$PROJECT/.lake/build/lib/lean/F.olean" "$PROJECT/.lake/build/lib/lean/F.trace"
printf 'def a := 1\n' > "$LAB/A.lean"; touch -d '2026-12-02 10:00' "$LAB/A.lean"
printf 'olean' > "$BUILD/olean/A.olean"; printf 'c' > "$BUILD/ir/A.c"
touch -d '2026-12-03 10:00' "$BUILD/olean/A.olean" "$BUILD/ir/A.c"

PASS=0; FAIL=0
check(){ # name expected(0 skip, 1 compile)
  local got=0
  lab_module_current A || got=1
  if [ "$got" = "$2" ]; then PASS=$((PASS + 1)); echo "pass  $1"; else FAIL=$((FAIL + 1)); echo "FAIL  $1 (expected $2, got $got)"; fi
}
LAB_NEWEST=; FORMAL_SAME=0; LAB_INTERRUPTED=
check "complete module, no newer formal file: skipped" 0
LAB_INTERRUPTED=A
check "module named in lab-compiling.txt (compile did not end): compiled again" 1
LAB_INTERRUPTED=B
check "another module named in lab-compiling.txt: this one skipped" 0
LAB_INTERRUPTED=
: > "$BUILD/ir/A.c"; touch -d '2026-12-03 10:00' "$BUILD/ir/A.c"
check "empty .c: compiled again" 1
printf 'c' > "$BUILD/ir/A.c"; touch -d '2026-12-03 10:00' "$BUILD/ir/A.c"
touch -d '2026-12-03 11:00' "$PROJECT/.lake/build/lib/lean/F.trace"
check "formal .trace newer, time rule: compiled again" 1
FORMAL_SAME=1
check "formal .trace newer, fingerprint equal: skipped" 0
LAB_INTERRUPTED=A
check "fingerprint equal but compile did not end: compiled again" 1
echo "test_lab_skip_rule: $PASS pass, $FAIL fail (out of $((PASS + FAIL)))"
[ "$FAIL" = 0 ]

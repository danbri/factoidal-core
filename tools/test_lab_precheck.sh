#!/bin/bash
# Test of tools/lab-precheck.py on a small lab tree of three modules (A, B imports A, C imports B).
# It needs `lean` (PATH or ~/.elan/bin/lean); with no lean it prints SKIP and exits 0.
set -u
here=$(cd "$(dirname "$0")" && pwd)
lean=$(command -v lean || true)
[ -n "$lean" ] || lean="$HOME/.elan/bin/lean"
[ -x "$lean" ] || { echo "SKIP test_lab_precheck: no lean"; exit 0; }
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
lab="$t/labs/demos/foafnaut"
mkdir -p "$lab/.build/web-render/olean" "$t/formal/lean4/.lake/build/lib/lean" "$t/formal/lean4/L4Factoidal"
cp "$here/../formal/lean4/lean-toolchain" "$t/formal/lean4/" 2>/dev/null
printf 'LAB_MODULES=(A B C)\n' > "$lab/build-web-render.sh"
printf 'def a : Nat := 1\n' > "$lab/A.lean"
printf 'import A\ndef b : Nat := a + 1\n' > "$lab/B.lean"
printf 'import B\ndef c : Nat := b + 1\n' > "$lab/C.lean"
printf 'import A\nimport B\nimport C\n' > "$lab/LabHygiene.lean"
pass=0; fail=0
check() { # NAME EXPECTED_RC EXPECTED_TEXT ARGS...
  local name=$1 want=$2 text=$3; shift 3
  local out rc=0
  out=$(python3 "$here/lab-precheck.py" --root "$t" "$@" 2>&1) || rc=$?
  if [ "$rc" = "$want" ] && printf '%s' "$out" | grep -q -- "$text"; then
    echo "pass  $name"; pass=$((pass + 1))
  else
    echo "FAIL  $name: rc=$rc (want $want), output:"; printf '%s\n' "$out"; fail=$((fail + 1))
  fi
}
check "no earlier build: exit 2" 2 "no earlier lab build"
for m in A B C; do
  (cd "$t/formal/lean4" && LEAN_PATH="$lab/.build/web-render/olean" "$lean" -R "$lab" -o "$lab/.build/web-render/olean/$m.olean" "$lab/$m.lean") || { echo "FAIL  setup: lean $m"; exit 1; }
done
check "nothing changed: 0 modules" 0 "0 of 3 lab modules"
sleep 1
printf 'import A\ndef b : Nat := a + 2\n' > "$lab/B.lean"
check "B changed: B and C are listed, A is not" 0 "2 of 3 lab modules to compile: B C" --list
check "B changed: B and C compile, with hygiene" 0 "PASS (2 modules, hygiene)" --hygiene
printf 'import B\ndef c : Nat := { x := 1,\n' > "$lab/C.lean"
check "syntax error in C: exit 1, names C" 1 "FAIL at C"
printf 'import B\ndef c : Nat := b + 1\n' > "$lab/C.lean"
printf 'import A\nimport B\n' > "$lab/LabHygiene.lean"
check "LabHygiene misses C: exit 1" 1 "does not import: C" --hygiene
if [ -n "$(ls "$lab/.build/web-render/olean" | grep -v -E '^(A|B|C)\.olean$')" ]; then
  echo "FAIL  the build's olean directory was written to"; fail=$((fail + 1))
else
  echo "pass  the build's olean directory has only the three files of the build"; pass=$((pass + 1))
fi
echo "$pass pass, $fail fail (out of $((pass + fail)))"
[ "$fail" = 0 ]

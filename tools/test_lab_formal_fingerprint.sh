#!/bin/bash
# Test of labs/demos/foafnaut/formal-fingerprint.py (the LAB_SKIP=1 rule of build-web-render.sh for
# the formal tree, https://github.com/danbri/factoidal-core/issues/1390) on a small Lake project:
#   1. Lake writes the .trace and .hash files again, with equal .olean bytes (the first build with
#      the cache variables of tools/lean-shared-cache.sh, and a .trace whose time is new):
#      the fingerprint does not change, so the lab modules are not compiled again.
#   2. A module's .olean bytes change (its source changed): the fingerprint changes, so the lab
#      modules are compiled again.
#   3. An .olean with no .hash: `none`, so the script uses the file-time rule.
# Needs `lake` (PATH or ~/.elan/bin); with no lake it prints SKIP and exits 0.
set -u
here=$(cd "$(dirname "$0")" && pwd)
fp="$here/../labs/demos/foafnaut/formal-fingerprint.py"
export PATH="$HOME/.elan/bin:$PATH"
command -v lake >/dev/null || { echo "SKIP test_lab_formal_fingerprint: no lake"; exit 0; }
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
mkdir -p "$t/p/Toy"
cp "$here/../formal/lean4/lean-toolchain" "$t/p/"
printf 'import Lake\nopen Lake DSL\npackage toy\n@[default_target] lean_lib Toy\n' > "$t/p/lakefile.lean"
printf 'def a : Nat := 1\n' > "$t/p/Toy/A.lean"
printf 'import Toy.A\ndef b : Nat := a + 1\n' > "$t/p/Toy/B.lean"
printf 'import Toy.B\n' > "$t/p/Toy.lean"
lib="$t/p/.lake/build/lib/lean"
pass=0; fail=0
ok() { pass=$((pass + 1)); echo "PASS $1"; }
bad() { fail=$((fail + 1)); echo "FAIL $1"; }
build() { (cd "$t/p" && lake build >/dev/null 2>&1); }

env -u LAKE_CACHE_DIR -u LAKE_ARTIFACT_CACHE -u LAKE_RESTORE_ARTIFACTS bash -c "cd '$t/p' && lake build" >/dev/null 2>&1 || { echo "FAIL lake build"; exit 1; }
f1=$(python3 "$fp" "$lib")
[ "${#f1}" = 64 ] && ok "fingerprint of a built tree" || bad "fingerprint of a built tree: $f1"

# Case 1: the first build with the cache variables, then .trace and .hash written again (new time,
# same text), as Lake did for 14 modules of a worktree on 2026-12-03.
sleep 1
LAKE_CACHE_DIR="$t/cache" LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true build || bad "cached build"
for f in "$lib"/Toy/*.trace "$lib"/Toy/*.hash; do cp "$f" "$f.tmp" && mv "$f.tmp" "$f"; done
f2=$(python3 "$fp" "$lib")
newer=$(find "$lib" -name '*.trace' -newer "$lib/Toy/B.olean" | wc -l)
[ "$newer" -gt 0 ] && ok "case 1: .trace files are newer than the .olean files ($newer)" || bad "case 1: no newer .trace"
[ "$f2" = "$f1" ] && ok "case 1: equal .olean bytes, equal fingerprint" || bad "case 1: fingerprint changed ($f1 -> $f2)"

# Case 2: a source change that changes the .olean bytes.
printf 'def a : Nat := 2\n' > "$t/p/Toy/A.lean"
build || bad "build after the change"
f3=$(python3 "$fp" "$lib")
[ "$f3" != "$f1" ] && ok "case 2: changed .olean bytes, changed fingerprint" || bad "case 2: fingerprint did not change"

# Case 3: no .hash beside an .olean.
rm "$lib/Toy/A.olean.hash"
f4=$(python3 "$fp" "$lib")
[ "$f4" = none ] && ok "case 3: an .olean with no .hash gives none" || bad "case 3: got $f4"

echo "test_lab_formal_fingerprint: $pass pass, $fail fail (out of $((pass + fail)))"
[ "$fail" = 0 ]

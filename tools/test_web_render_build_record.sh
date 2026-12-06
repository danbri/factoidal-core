#!/usr/bin/env bash
# Exercise build-web-render.sh on a tiny checkout with fake Lean and Lake commands.
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
FIXTURE="$T/fixture"
LAB="$FIXTURE/labs/demos/foafnaut"
PROJECT="$FIXTURE/formal/lean4"
export BUILD="$LAB/.build/web-render" TRACE="$T/lean.log" FRESH="$T/fresh.log" FIRST="$T/first-record"
export LAKE_TRACE="$T/lake.log" LAKE_CALLS="$T/lake-calls.log"
unset FOAFNAUT_LAKE_TARGETS_FILE
mkdir -p "$LAB" "$PROJECT/.lake/build/bin" "$PROJECT/.lake/build/lib/lean" "$FIXTURE/npm/factoidal" "$T/bin"
cp "$ROOT/labs/demos/foafnaut/"{build-web-render.sh,formal-fingerprint.py} "$LAB/"
cp "$ROOT/formal/lean4/lean-toolchain" "$PROJECT/"
SCRIPT="$LAB/build-web-render.sh"

# Read the production lists so the fixture exercises the actual compile order and all tests.
read -r -a MODULES <<< "$(sed -n 's/^LAB_MODULES=(\(.*\))$/\1/p' "$SCRIPT")"
read -r -a CORE <<< "$(sed -n 's/^CORE=(\(.*\))$/\1/p' "$SCRIPT")"
read -r -a TESTS <<< "$(awk '/^LAB_TEST_FILES=\(/{reading=1} reading {sub(/^LAB_TEST_FILES=\(/, ""); printf "%s ", $0; if (/\)$/) exit}' "$SCRIPT" | tr -d ')')"
for module in "${MODULES[@]}"; do
  touch "$LAB/$module.lean"
  printf 'import %s\n' "$module" >> "$LAB/LabHygiene.lean"
done
printf 'def record := include_str ".build/web-render/engine-build.txt"\n' > "$LAB/WebBuild.lean"
for module in "${CORE[@]}"; do
  source="$PROJECT/${module//.//}.lean"
  mkdir -p "$(dirname "$source")"
  touch "$source"
done
printf 'fixture\n' > "$PROJECT/.lake/build/lib/lean/F.olean"
printf '123\n' > "$PROJECT/.lake/build/lib/lean/F.olean.hash"
printf '#!/usr/bin/env bash\nexit 0\n' > "$PROJECT/.lake/build/bin/bubblepop-realm"
chmod +x "$PROJECT/.lake/build/bin/bubblepop-realm"

cat > "$T/bin/lake" <<'SH'
#!/usr/bin/env bash
set -euo pipefail
[[ "$PWD" == */formal/lean4 && "$1" == build ]]
shift
printf '%s\n' "$@" >> "$LAKE_TRACE"
printf 'build\n' >> "$LAKE_CALLS"
if [ "$(wc -l < "$LAKE_CALLS" | tr -d ' ')" = "${FAIL_LAKE_CALL:-0}" ]; then exit 76; fi
SH
cat > "$T/bin/date" <<'SH'
#!/usr/bin/env bash
printf '%s\n' "$BUILD_TIME"
SH
cat > "$T/bin/df" <<'SH'
#!/usr/bin/env bash
printf 'Filesystem 1024-blocks Used Available Capacity Mounted-on\nmock 10000000 0 10000000 0%% /\n'
SH
cat > "$T/bin/lean" <<'SH'
#!/usr/bin/env bash
set -euo pipefail
if [ "$1" = --version ]; then
  if [ -n "${REMOVE_RECEIPT_PARENT:-}" ]; then rmdir -- "$REMOVE_RECEIPT_PARENT"; fi
  printf 'Lean (version 4.33.1, fixture, commit 819816b, Release)\n'
  exit 0
fi
if [ "$1" = --print-prefix ]; then
  # Stop after the Lean phase unless the test supplies a library for the link.
  [ -n "${FIXTURE_LIBRARY:-}" ] || exit 73
  printf '%s\n' "$BUILD/fixture-toolchain"
  exit 0
fi
module=$(basename "${@: -1}" .lean)
printf '%s\n' "$module" >> "$TRACE"
[ "$module" != "${FAIL_MODULE:-}" ] || exit 75
case "$module" in LabHygiene|WebHttp1Hygiene) cat "$FRESH" ;; esac
while [ "$#" -gt 1 ]; do
  case "$1" in
    -c|-o)
      if [ "$module" = WebBuild ]; then
        [ -e "$FIRST" ] || cp "$BUILD/engine-build.txt" "$FIRST"
        cp "$BUILD/engine-build.txt" "$2"
      else
        printf 'fake output\n' > "$2"
      fi
      shift
      ;;
  esac
  shift
done
SH
chmod +x "$T/bin/"*
export PATH="$T/bin:$PATH"

package_version(){ printf '{\n  "version": "%s"\n}\n' "$1" > "$FIXTURE/npm/factoidal/package.json"; }
fixture_commit(){
  git -C "$FIXTURE" add npm/factoidal/package.json
  git -C "$FIXTURE" -c core.hooksPath=/dev/null -c commit.gpgsign=false \
    -c user.name=Fixture -c user.email=fixture@example.test commit -qm "Fixture $1"
  git -C "$FIXTURE" -c tag.gpgSign=false tag "v$1"
  git -C "$FIXTURE" rev-parse HEAD
}
git -C "$FIXTURE" init -q
package_version 0.0.1
COMMIT1=$(fixture_commit 0.0.1)

COUNTS4='{"lab":{"modules":63,"unsafe":0,"implemented_by":0,"partial_def":0,"extern":0,"opaque":4},"formal":{"modules":500,"unsafe":0,"implemented_by":0,"partial_def":0,"extern":0,"opaque":0}}'
COUNTS3=${COUNTS4/opaque\":4/opaque\":3}
fresh(){ printf 'HYGIENE_JSON %s\n' "$1" > "$FRESH"; }
fail(){ echo "FAIL $CASE: $*" >&2; cat "$T/build.log" >&2; exit 1; }
run_build(){
  CASE=$1
  local status=0
  : > "$TRACE"
  : > "$LAKE_TRACE"
  : > "$LAKE_CALLS"
  rm -f "$FIRST"
  (cd "$T" && unset LAB_TESTS && LAB_SKIP="${5:-0}" LAB_CCACHE=0 FOAFNAUT_CC_LAUNCHER= BUILD_TIME="$2" bash "$SCRIPT" "$3") > "$T/build.log" 2>&1 || status=$?
  [ "$status" = "$4" ] || fail "expected exit $4, got $status"
}
calls(){
  local count
  count=$(awk -v module="$1" '$0 == module {n++} END {print n+0}' "$TRACE")
  [ "$count" = "$2" ] || fail "expected $1 to run $2 times, ran $count"
}
late_compiles(){
  local in_suffix=0 module
  for module in "${MODULES[@]}"; do
    if [ "$module" = WebBuild ]; then in_suffix=1; fi
    if [ "$in_suffix" = 1 ]; then calls "$module" "$1"; fi
  done
}
field(){ grep -qxF "$2" "$1" || fail "missing $2 in $1"; }
first_has_no_counts(){
  if grep -q '^hygiene' "$FIRST"; then fail 'first compile embedded invalid prior counts'; fi
}
successful_source_build(){
  local expected="$1" check
  calls LabHygiene 1
  calls WebHttp1Hygiene 0
  for check in "${TESTS[@]}" SVGRasterChecks WebRenderCLI; do calls "$check" 1; done
  grep -qxF WEB_RENDER_SOURCE_RC=0 "$T/build.log" || fail 'source build did not complete'
  field "$BUILD/hygiene.json" "$expected"
  cmp -s "$BUILD/engine-build.txt" "$BUILD/ir/WebBuild.c" || fail 'compiled record differs from final record'
}
check_targets(){
  local call_count
  call_count=$(wc -l < "$LAKE_CALLS" | tr -d ' ')
  [ "$call_count" = "$2" ] || fail "expected $2 Lake calls, got $call_count"
  python3 - "$T/lake-targets.json" "$LAKE_TRACE" "$1" "$COMMIT2" "$BUILD" <<'PY' || fail 'incorrect Lake targets receipt'
import hashlib
import json
from pathlib import Path
import sys

receipt_path, trace, mode, commit, build = sys.argv[1:]
receipt = json.loads(Path(receipt_path).read_text())
assert receipt['format'] == 'foafnaut-lake-targets-v1'
assert receipt['targets'] == Path(trace).read_text().splitlines()
assert receipt['mode'] == mode
assert receipt['coreSha'] == commit
assert receipt['labTests'] is True
assert receipt['leanToolchain'] == 'leanprover/lean4:v4.33.1'
assert receipt['buildRecordSha256'] == hashlib.sha256((Path(build) / 'engine-build.txt').read_bytes()).hexdigest()
if mode == '--native':
    assert receipt['sourceWitnessSha256'] == hashlib.sha256((Path(build) / 'source-witness.json').read_bytes()).hexdigest()
    assert receipt['compilers'] == {name: 'fixture compiler' for name in ('leanc', 'cc', 'haclCc')}
else:
    assert receipt['sourceWitnessSha256'] is None
    assert receipt['compilers'] is None
PY
}

fresh "$COUNTS4"
run_build cold 2026-12-06T10:00:00Z --source-only 0
successful_source_build "$COUNTS4"
late_compiles 2
first_has_no_counts
field "$BUILD/engine-build.txt" version=0.0.1
field "$BUILD/engine-build.txt" "commit=$COMMIT1"
field "$BUILD/engine-build.txt" builtAt=2026-12-06T10:00:00Z
field "$BUILD/engine-build.txt" dirty=false
field "$BUILD/engine-build.txt" release=true
[ "$(wc -l < "$LAKE_CALLS" | tr -d ' ')" = 3 ] || fail 'no-receipt run did not make the three Lake calls (realm, core, HTTP codec of native-extra-c-files.txt)'
[ ! -e "$T/lake-targets.json" ] || fail 'published an unrequested receipt'
if grep -q 'WARNING: optional Lake targets receipt' "$T/build.log"; then fail 'warned about an unrequested receipt'; fi
echo 'PASS cold record and tests'

package_version 0.0.2
COMMIT2=$(fixture_commit 0.0.2)
printf '\n' >> "$FIXTURE/npm/factoidal/package.json"
run_build warm 2026-12-06T10:00:01Z --source-only 0 1
successful_source_build "$COUNTS4"
late_compiles 1
calls Graphics 0
field "$FIRST" version=0.0.2
field "$FIRST" "commit=$COMMIT2"
field "$FIRST" builtAt=2026-12-06T10:00:01Z
field "$FIRST" dirty=true
field "$FIRST" release=false
cmp -s "$FIRST" "$BUILD/engine-build.txt" || fail 'equal counts changed the record'
echo 'PASS equal fresh counts reuse the first pass and retain current identity'

fresh "$COUNTS3"
run_build changed 2026-12-06T10:00:02Z --source-only 0 1
successful_source_build "$COUNTS3"
late_compiles 2
field "$FIRST" 'hygieneLab=63 modules: 0 unsafe, 0 implemented_by, 0 partial def, 0 extern, 4 opaque'
field "$BUILD/engine-build.txt" 'hygieneLab=63 modules: 0 unsafe, 0 implemented_by, 0 partial def, 0 extern, 3 opaque'
echo 'PASS changed fresh counts rebuild the late modules'

printf '{"lab":\n' > "$BUILD/hygiene.json"
run_build malformed-prior 2026-12-06T10:00:03Z --source-only 0 1
successful_source_build "$COUNTS3"
late_compiles 2
first_has_no_counts
echo 'PASS malformed prior counts fall back to the cold path'

for invalid in missing malformed wrong-type; do
  printf '%s\n' "$COUNTS3" > "$BUILD/hygiene.json"
  case "$invalid" in
    missing) : > "$FRESH" ;;
    malformed) fresh '{"lab":' ;;
    wrong-type) fresh "${COUNTS3/opaque\":3/opaque\":true}" ;;
  esac
  run_build "$invalid-fresh" 2026-12-06T10:00:04Z --source-only 1 1
  calls LabHygiene 1
  calls WebRenderCLI 0
  late_compiles 1
  [ ! -e "$BUILD/hygiene.json" ] || fail 'a failed ratchet left prior evidence'
  grep -q 'HYGIENE_JSON.*build refused' "$T/build.log" || fail 'missing build refusal'
  echo "PASS $invalid fresh counts refuse the build"
done

printf '%s\n' "$COUNTS3" > "$BUILD/hygiene.json"
fresh "$COUNTS3"
FAIL_MODULE=WebAbout run_build interrupted 2026-12-06T10:00:05Z --source-only 75 1
calls LabHygiene 0
field "$BUILD/lab-compiling.txt" WebAbout
[ ! -e "$BUILD/hygiene.json" ] || fail 'interrupted build left prior evidence'
run_build retry 2026-12-06T10:00:06Z --source-only 0 1
successful_source_build "$COUNTS3"
late_compiles 2
first_has_no_counts
echo 'PASS retry takes fresh evidence after a compile stops before hygiene'

run_build native 2026-12-06T10:00:07Z --native 73 1
calls LabHygiene 1
calls WebHttp1Hygiene 1
late_compiles 1
field "$BUILD/hygiene-http1.log" "HYGIENE_JSON $COUNTS3"
echo 'PASS native HTTP hygiene runs on the warm path'

FOAFNAUT_LAKE_TARGETS_FILE=lake-targets.json run_build source-targets 2026-12-06T10:00:07Z --source-only 0 1
successful_source_build "$COUNTS3"
check_targets --source-only 3
echo 'PASS source-only receipt records the exact Lake target arguments at the caller-relative path'
FOAFNAUT_LAKE_TARGETS_FILE=lake-targets.json FAIL_LAKE_CALL=3 run_build lake-target-failure 2026-12-06T10:00:07Z --native 76 1
[ ! -e "$T/lake-targets.json" ] || fail 'failed Lake request left a receipt'
echo 'PASS failed Lake request invalidates an earlier receipt'

FOAFNAUT_LAKE_TARGETS_FILE=missing-parent/receipt.json run_build receipt-missing-parent 2026-12-06T10:00:08Z --source-only 0 1
successful_source_build "$COUNTS3"
field "$T/build.log" "WARNING: optional Lake targets receipt has no parent directory; receipt disabled for this build ($T/missing-parent/receipt.json)"
[ ! -e "$T/missing-parent" ] || fail 'created a destination for the missing receipt parent'
echo 'PASS missing receipt parent preserves the successful source build'

mkdir "$T/occupied-receipt"
printf 'preserve me\n' > "$T/occupied-receipt/marker"
FOAFNAUT_LAKE_TARGETS_FILE=occupied-receipt run_build receipt-invalidation-failure 2026-12-06T10:00:09Z --source-only 0 1
successful_source_build "$COUNTS3"
field "$T/build.log" "WARNING: optional Lake targets receipt could not clear the previous path; receipt disabled for this build ($T/occupied-receipt)"
field "$T/occupied-receipt/marker" 'preserve me'
echo 'PASS receipt invalidation failure preserves the occupied path and source build'

mkdir "$T/disappearing-parent"
FOAFNAUT_LAKE_TARGETS_FILE=disappearing-parent/receipt.json REMOVE_RECEIPT_PARENT="$T/disappearing-parent" \
  run_build receipt-publication-failure 2026-12-06T10:00:10Z --source-only 0 1
successful_source_build "$COUNTS3"
field "$T/build.log" "WARNING: optional Lake targets receipt could not publish; receipt skipped ($T/disappearing-parent/receipt.json)"
[ ! -e "$T/disappearing-parent/receipt.json" ] || fail 'publication failure left a receipt'
echo 'PASS receipt publication failure preserves the successful source build'

if [ "$(uname -s)" = Linux ]; then
  # Keep the real ELF readers and budget checker. Stand in for engine objects and
  # the linker, using the system C compiler to make two small, real libraries.
  mkdir -p "$FIXTURE/tools" "$LAB/web-render"
  cp "$ROOT/tools/"{binary-budget.py,binary-budget.json,hacl-cc.sh} "$FIXTURE/tools/"
  printf 'void l4_audio_sink_open(void) {}\n' > "$T/clean.c"
  printf 'void initialize_Lean_Elab_BudgetFixture(void) {}\n' > "$T/forbidden.c"
  cc -c "$T/clean.c" -o "$T/audio.o"
  cc -shared -fPIC "$T/clean.c" -o "$T/clean.so"
  cc -shared -fPIC "$T/clean.c" "$T/forbidden.c" -o "$T/forbidden.so"
  cat > "$T/bin/leanc" <<'SH'
#!/usr/bin/env bash
set -euo pipefail
if [ "$1" = --version ]; then
  if [ "${FAIL_COMPILER_VERSION:-0}" = 1 ]; then exit 74; fi
  printf 'fixture compiler\n'
  exit 0
fi
while [ "$1" != -o ]; do shift; done
output=$2
case "$output" in
  */hacl_audio_sink.o) cp "$FIXTURE_AUDIO" "$output" ;;
  *.o) touch "$output" ;;
  *.so) cp "$FIXTURE_LIBRARY" "$output" ;;
  *) printf '#!/bin/sh\nexit 0\n' > "$output"; chmod +x "$output" ;;
esac
SH
  printf '#!/bin/sh\nexit 0\n' > "$T/bin/node"
  printf '#!/bin/sh\necho fixture-runtime.a\n' > "$LAB/build-leanrt-no-gmp.sh"
  cat > "$LAB/web-render/write-witness.py" <<'PY'
import os
from pathlib import Path

(Path(os.environ["BUILD"]) / "source-witness.json").write_text("{}\n")
print("FIXTURE_WITNESS_WRITTEN")
PY
  chmod +x "$T/bin/leanc" "$T/bin/node" "$LAB/build-leanrt-no-gmp.sh"
  export CC="$T/bin/leanc" L4_HACL_CC="$T/bin/leanc" FIXTURE_AUDIO="$T/audio.o"

  status=0
  (
    FOAFNAUT_LAKE_TARGETS_FILE=lake-targets.json FIXTURE_LIBRARY="$T/clean.so" run_build native-budget-clean 2026-12-06T10:00:11Z --native 0 1
    cmp -s "$T/clean.so" "$BUILD/engines/libweb-render.so" || fail 'wrong library linked'
    bytes=$(stat -c '%s' "$BUILD/engines/libweb-render.so")
    grep -Eq "^(note|ok) libweb-render\.so: measured_bytes=$bytes " "$T/build.log" || fail 'missing real binary budget receipt'
    field "$T/build.log" FIXTURE_WITNESS_WRITTEN
    check_targets --native 3
    cp "$T/lake-targets.json" "$T/prior-native-targets.json"
    echo 'PASS Linux binary budget scans and measures the linked library'
    echo 'PASS native receipt covers the three Lake calls and names the completed build witness'
  ) || status=1
  (
    FOAFNAUT_LAKE_TARGETS_FILE=lake-targets.json FAIL_COMPILER_VERSION=1 FIXTURE_LIBRARY="$T/clean.so" \
      run_build native-receipt-compiler-failure 2026-12-06T10:00:12Z --native 0 1
    cmp -s "$T/clean.so" "$BUILD/engines/libweb-render.so" || fail 'wrong library linked'
    field "$T/build.log" FIXTURE_WITNESS_WRITTEN
    field "$T/build.log" 'WEB_RENDER_BUILD_RC=0 2026-12-06T10:00:12Z'
    field "$T/build.log" "WARNING: optional Lake targets receipt could not query the native C compiler versions; receipt skipped ($T/lake-targets.json)"
    [ ! -e "$T/lake-targets.json" ] || fail 'compiler query failure left an earlier receipt'
    echo 'PASS failed compiler version query preserves the successful native build and witness'
  ) || status=1
  (
    cp "$T/prior-native-targets.json" "$T/lake-targets.json"
    FOAFNAUT_LAKE_TARGETS_FILE=lake-targets.json FIXTURE_LIBRARY="$T/forbidden.so" run_build native-budget-forbidden 2026-12-06T10:00:13Z --native 1 1
    cmp -s "$T/forbidden.so" "$BUILD/engines/libweb-render.so" || fail 'wrong library linked'
    grep -Eq '^FAIL libweb-render\.so: links 1 modules .*initialize_Lean_Elab_BudgetFixture' "$T/build.log" || fail 'missing compiler-symbol rejection'
    if grep -qxF FIXTURE_WITNESS_WRITTEN "$T/build.log"; then fail 'published a witness for the rejected library'; fi
    [ ! -e "$T/lake-targets.json" ] || fail 'rejected library left a receipt'
    echo 'PASS Linux binary budget refuses the library with a compiler symbol'
  ) || status=1
  [ "$status" = 0 ]
fi

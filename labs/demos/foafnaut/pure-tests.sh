#!/bin/bash
# The Deno steps of test.sh that need no window library, with the list and the command lines of
# test.sh: the type check, the pure tests (--allow-read only), and the checks of the test files that
# open the native library (run when .build/web-render/engines/libweb-render.{dylib,so} is there).
# About 1 minute. Use it in a cloud session before a commit that adds or changes a *_test.ts, and
# before a release commit; CI reaches the same steps about 60 minutes after its dispatch.
#
# Needs: deno on the PATH at the version of toolchain-versions.env (`npm install deno@VERSION` in a
# scratch directory gives it with no other set-up), and .build/engines (a lab build, or the
# `foafnaut-engines` artifact of a build.yml run).
# A test that reads .build/native-artifact.json fails where the Lean native job's output is absent.
#
# usage: bash pure-tests.sh          exit 0 when every step passes
set -u
LAB="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
. "$LAB/toolchain-versions.env"
have=$(deno --version 2>/dev/null | sed -n 's/^deno \([0-9.]*\).*/\1/p')
[ -n "$have" ] || { echo "pure-tests.sh: no deno on the PATH" >&2; exit 2; }
[ "$have" = "$DENO_VERSION" ] || echo "pure-tests.sh: deno $have, test.sh and CI use $DENO_VERSION" >&2
# The list is the line of test.sh itself, so that the two cannot differ.
line=$(grep -n '^for test in "\$LAB/"\*_test.ts' "$LAB/test.sh" | cut -d: -f1)
[ -n "$line" ] || { echo "pure-tests.sh: the list line of test.sh was not found" >&2; exit 2; }
TESTS=()
eval "$(sed -n "${line}p" "$LAB/test.sh")"
[ "${#TESTS[@]}" -gt 0 ] || { echo "pure-tests.sh: the list is empty" >&2; exit 2; }
echo "pure tests in the list: ${#TESTS[@]}"
SESSION_LIB=""
for f in "$LAB/.build/web-render/engines/libweb-render.dylib" "$LAB/.build/web-render/engines/libweb-render.so"; do
  [ -f "$f" ] && { SESSION_LIB=$f; break; }
done
# Say which library the checks run with: a checkout can hold a library of an older build.
if [ -n "$SESSION_LIB" ]; then
  sum=$( (sha256sum "$SESSION_LIB" 2>/dev/null || shasum -a 256 "$SESSION_LIB") | cut -c1-16)
  echo "native library: $SESSION_LIB sha256 $sum... $(date -u -r "$SESSION_LIB" +%Y-%m-%dT%H:%MZ)"
else
  echo "native library: none"
fi
FAILED=()
step() { local name=$1; shift; echo "== $name"; local rc=0; "$@" || rc=$?; echo "== $name: exit $rc"; [ "$rc" -eq 0 ] || FAILED+=("$name"); }
step "deno check (hosts and pure tests)" deno check --no-config --no-npm --node-modules-dir=none --unstable-webgpu --unstable-ffi \
  "$LAB/run_ui.ts" "$LAB/run_lean.ts" "$LAB/run_svg.ts" "$LAB/run_foaf_svg.ts" "${TESTS[@]}" \
  "$LAB/promise_rejection_test.ts" "$LAB/group_depth_gpu_test.ts"
step "deno test (pure tests)" deno test --no-check --no-config --no-npm --node-modules-dir=none --unstable-webgpu --allow-read "${TESTS[@]}"
if [ -n "$SESSION_LIB" ]; then
  step "promise_rejection_test.ts" env WEB_RENDER_LIB="$SESSION_LIB" deno test --no-check --no-config --no-npm --node-modules-dir=none \
    --unstable-ffi --allow-read --allow-write --allow-ffi --allow-env "$LAB/promise_rejection_test.ts"
  step "group_depth_gpu_test.ts" env WEB_RENDER_DYLIB="$SESSION_LIB" deno run --no-check --no-config --no-npm --node-modules-dir=none \
    --unstable-webgpu --unstable-ffi --allow-read --allow-env --allow-ffi "$LAB/group_depth_gpu_test.ts"
else
  echo 'NOT RUN: promise_rejection_test.ts and group_depth_gpu_test.ts need the native library (build-web-render.sh --native)'
fi
if [ "${#FAILED[@]}" -gt 0 ]; then printf 'pure-tests.sh: FAILED %s\n' "${FAILED[@]}"; exit 1; fi
echo "pure-tests.sh: every step passed"

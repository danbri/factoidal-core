#!/usr/bin/env bash
# Drive the renderer's own compile pool with controlled children, without compiling.
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
SCRIPT="$ROOT/labs/demos/foafnaut/build-web-render.sh"
# Apple Bash 3.2 can replace an asynchronous function's shell on `command sleep`.
SLEEP=$(type -P sleep)
POOL=$(awk '/^compile_bg\(\)\{/{p=1} p{print} /^compile_wait\(\)\{/{last=1} last&&/^\}/{exit}' "$SCRIPT")
[ -n "$POOL" ]
eval "$POOL"

await_file(){
  local path="$1" alternate="${2:-$1}" deadline=$((SECONDS + 5))
  while [ ! -e "$path" ] && [ ! -e "$alternate" ]; do
    if [ "$SECONDS" -ge "$deadline" ]; then
      echo "Timed out waiting for $path" >&2
      return 1
    fi
    "$SLEEP" 0.02
  done
}

blocked_compile(){
  : > "$TRIAL/first-started"
  await_file "$TRIAL/release-first"
  : > "$TRIAL/first-finished"
}
short_compile(){
  await_file "$TRIAL/first-started"
  return "$1"
}
release_compile(){
  [ "$1" = 'file with spaces.c' ]
  [ ! -e "$TRIAL/first-finished" ]
  : > "$TRIAL/release-first"
}
refill(){
  COMPILE_JOBS=2
  compile_bg blocked_compile
  compile_bg short_compile "$1"
  compile_bg release_compile 'file with spaces.c'
  compile_wait
}

capacity_worker(){
  : > "$TRIAL/started-$1"
  await_file "$TRIAL/pool-waiting" "$TRIAL/next-started"
  [ -e "$TRIAL/pool-waiting" ]
}
next_worker(){
  : > "$TRIAL/next-started"
  [ -e "$TRIAL/pool-waiting" ]
}
capacity(){
  local i other status=0
  COMPILE_JOBS=$1
  (exit 17) &
  other=$!
  for ((i=1; i<=COMPILE_JOBS; i++)); do
    compile_bg capacity_worker "$i"
    await_file "$TRIAL/started-$i"
  done
  # Occupied workers are released by the pool's idle wait. An early launch
  # is detected before the final drain can wake them instead.
  sleep(){ : > "$TRIAL/pool-waiting"; "$SLEEP" "$@"; }
  compile_bg next_worker
  unset -f sleep
  compile_wait
  wait "$other" || status=$?
  [ "$status" = 17 ]
}

stopped(){
  local child deadline=$((SECONDS + 5))
  COMPILE_JOBS=1
  set -m
  compile_bg "$BASH" -c 'kill -STOP "$$"; : > "$1/resumed"' bash "$TRIAL"
  child=${COMPILE_PIDS[0]}
  trap 'if [ ! -e "$TRIAL/resumed" ]; then kill -CONT "$child" 2>/dev/null || true; wait "$child" 2>/dev/null || true; fi' EXIT
  # Check the OS stop independently of the scheduler's Bash job table.
  while [[ $(ps -o stat= -p "$child") != *T* ]]; do
    if [ "$SECONDS" -ge "$deadline" ]; then
      echo 'Timed out waiting for the compiler to stop' >&2
      return 1
    fi
    "$SLEEP" 0.02
  done
  sleep(){
    if [ ! -e "$TRIAL/released" ]; then
      : > "$TRIAL/released"
      kill -CONT "$child"
    fi
    "$SLEEP" "$@"
  }
  compile_bg test -e "$TRIAL/resumed"
  unset -f sleep
  compile_wait
  [ -e "$TRIAL/released" ]
  trap - EXIT
}

if [ "$#" -gt 0 ]; then
  TRIAL=$1
  shift
  COMPILE_PIDS=()
  COMPILE_FAILED=0
  COMPILE_LOG="$TRIAL/commands"
  : > "$COMPILE_LOG"
  "$@"
  exit
fi

T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
fail_case(){
  local name="$1" message="$2"
  printf 'FAIL %s on Bash %s: %s\n' "$name" "$BASH_VERSION" "$message" >&2
  ls -l "$T/$name" >&2
  cat "$T/$name/log" "$T/$name/commands" >&2
  exit 1
}
run_case(){
  local name="$1" expected="$2" status=0
  shift 2
  mkdir "$T/$name"
  "$BASH" -x "$0" "$T/$name" "$@" > "$T/$name/log" 2>&1 || status=$?
  if [ "$status" != "$expected" ]; then
    fail_case "$name" "expected exit $expected, got $status"
  fi
}

run_case refill 0 refill 0
[ -e "$T/refill/first-finished" ] || fail_case refill 'first compiler had not finished at drain'
printf '%s\n' 'blocked_compile ' 'short_compile 0 ' 'release_compile file\ with\ spaces.c ' | cmp - "$T/refill/commands" ||
  fail_case refill "quoted compile log comparison failed (pipeline statuses ${PIPESTATUS[*]})"
echo 'PASS refill'
run_case failed-compile 1 refill 17
[ -e "$T/failed-compile/first-finished" ] || fail_case failed-compile 'first compiler had not finished at drain'
grep -qxF 'A C compile failed (its error is above); build refused' "$T/failed-compile/log" ||
  fail_case failed-compile 'aggregate build refusal was missing'
echo 'PASS failed-compile'
run_case two-worker-cap 0 capacity 2
echo 'PASS two-worker-cap'
run_case one-worker-serial 0 capacity 1
echo 'PASS one-worker-serial'
run_case stopped-worker-retains-slot 0 stopped
echo 'PASS stopped-worker-retains-slot'

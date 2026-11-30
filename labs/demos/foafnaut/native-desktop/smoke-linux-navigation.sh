#!/usr/bin/env bash
# Check real pointer input and Back on the native HTTPS window.
set -euo pipefail

mode=${4:-}
if [[ $# != 3 && ( $# != 4 || $mode != --chrome ) ]]; then
  echo "Usage: $0 RUST_HOST LIBWEB_RENDER LIBNATIVE_WINDOW [--chrome]" >&2
  exit 2
fi
if [[ ${FOAFNAUT_NAVIGATION_SMOKE_DISPLAY:-} != private ]]; then
  exec xvfb-run -a -s '-screen 0 800x600x24' \
    env FOAFNAUT_NAVIGATION_SMOKE_DISPLAY=private "$0" "$@"
fi

scratch=$(mktemp -d)
host=''
cleanup() {
  local result=$?
  if (( result != 0 )); then cat "$scratch/host.log" >&2; fi
  if [[ -n $host ]]; then
    kill -TERM "$host" 2>/dev/null || true
    local deadline=$((SECONDS + 3))
    while kill -0 "$host" 2>/dev/null && (( SECONDS < deadline )); do sleep 0.1; done
    kill -KILL "$host" 2>/dev/null || true
    wait "$host" 2>/dev/null || true
  fi
  rm -rf -- "$scratch"
}
trap cleanup EXIT

first=https://httpbin.org/links/2/0
second=https://httpbin.org/links/2/1
entry=--url
if [[ $mode == --chrome ]]; then entry=--browser; fi
FOAFNAUT_NATIVE_PERF=1 FOAFNAUT_NO_STATE=1 SDL_VIDEODRIVER=x11 \
  "$1" "$2" --window "$3" "$entry" "$first" > "$scratch/host.log" 2>&1 &
host=$!

wait_for_url() {
  local expected=$1 minimum=$2 deadline=$((SECONDS + 30))
  until jq -es --arg url "$expected" --argjson minimum "$minimum" \
    'any(.[]; .type == "foafnaut-native-frame" and .presented == true and
      .frame >= $minimum and .url == $url)' "$scratch/host.log" >/dev/null 2>&1; do
    if ! kill -0 "$host" 2>/dev/null || (( SECONDS >= deadline )); then
      echo "Expected a presented frame for $expected" >&2
      exit 1
    fi
    sleep 0.1
  done
}
wait_for_url "$first" 1
deadline=$((SECONDS + 30))
until window=$(xdotool search --onlyvisible --limit 1 --pid "$host"); do
  if ! kill -0 "$host" 2>/dev/null || (( SECONDS >= deadline )); then
    echo "Expected a visible X11 window for native host PID $host" >&2
    exit 1
  fi
  sleep 0.1
done
xdotool windowfocus --sync "$window"
if [[ $mode == --chrome ]]; then
  xdotool key ctrl+l
  xdotool type --clearmodifiers "$second"
  xdotool key Return
else
  # The first content page has one link here at 480 × 240 backing pixels.
  xdotool mousemove --window "$window" 43 17 click 1
fi
wait_for_url "$second" 2
last=$(jq -ser --arg url "$second" '[.[] | select(.url == $url) | .frame] | max' "$scratch/host.log")
if [[ $mode == --chrome ]]; then
  xdotool mousemove --window "$window" 18 18 click 1
else
  xdotool key alt+Left
fi
wait_for_url "$first" "$((last + 1))"
echo 'PASS: the native navigation and Back returned to the first HTTPS page'

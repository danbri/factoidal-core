#!/usr/bin/env bash
# Verify the displayed frame on an isolated X11 screen, including native mouse delivery.
set -euo pipefail

if [[ $# != 3 && $# != 4 && ( $# != 5 || $5 != --type ) ]]; then
  echo "Usage: $0 RUST_HOST LIBWEB_RENDER LIBNATIVE_WINDOW [FIXTURE_HTML [--type]]" >&2
  exit 2
fi

backend=${FOAFNAUT_WINDOW_SMOKE_BACKEND:-x11}
if [[ $backend != x11 && $backend != wayland ]]; then
  echo "Unknown Linux window test backend: $backend" >&2
  exit 2
fi
if [[ ${FOAFNAUT_WINDOW_SMOKE_DISPLAY:-} != private ]]; then
  exec xvfb-run -a -s '-screen 0 800x600x24' \
    env FOAFNAUT_WINDOW_SMOKE_DISPLAY=private "$0" "$@"
fi

scratch=$(mktemp -d)
processes=()
cleanup() {
  local result=$? pid deadline
  if (( result != 0 )); then
    for log in "$scratch/weston.log" "$scratch/host.log"; do
      if [[ -f $log ]]; then
        cat "$log" >&2
      fi
    done
  fi
  for pid in "${processes[@]}"; do
    kill -TERM "$pid" 2>/dev/null || true
  done
  deadline=$((SECONDS + 3))
  for pid in "${processes[@]}"; do
    while kill -0 "$pid" 2>/dev/null && (( SECONDS < deadline )); do
      sleep 0.1
    done
    kill -KILL "$pid" 2>/dev/null || true
    wait "$pid" 2>/dev/null || true
  done
  rm -rf -- "$scratch"
}
trap cleanup EXIT

launch=(env SDL_VIDEODRIVER="$backend" FOAFNAUT_NATIVE_GPU_TRACE=1)
if [[ $backend == wayland ]]; then
  # Xvfb drives and samples the compositor. The client connects only to Wayland.
  export XDG_RUNTIME_DIR="$scratch" WAYLAND_DISPLAY=foafnaut-test
  weston --backend=x11 --shell=kiosk --renderer=pixman --no-config \
    --socket="$WAYLAND_DISPLAY" --width=640 --height=480 --idle-time=0 \
    >"$scratch/weston.log" 2>&1 &
  weston_pid=$!
  processes+=("$weston_pid")
  deadline=$((SECONDS + 10))
  while [[ ! -S $scratch/$WAYLAND_DISPLAY ]]; do
    if ! kill -0 "$weston_pid" 2>/dev/null || (( SECONDS >= deadline )); then
      echo "Weston did not start the test Wayland display" >&2
      exit 1
    fi
    sleep 0.1
  done
  launch=(env -u DISPLAY -u WAYLAND_SOCKET SDL_VIDEODRIVER=wayland FOAFNAUT_NATIVE_GPU_TRACE=1)
fi
launch+=("$1" "$2" --window "$3")
if (( $# >= 4 )); then
  launch+=(--file "$4")
fi
"${launch[@]}" >"$scratch/host.log" 2>&1 &
host=$!
processes+=("$host")

require_host() {
  if ! kill -0 "$host" 2>/dev/null; then
    echo 'Foafnaut exited before the expected frame' >&2
    exit 1
  fi
}

window=''
deadline=$((SECONDS + 30))
while (( SECONDS < deadline )); do
  require_host
  if [[ $backend == wayland ]]; then
    window=$(sed -nE 's/.*x11 output [0-9]+x[0-9]+, window id ([0-9]+).*/\1/p' "$scratch/weston.log" | head -n 1)
  else
    window=$(xdotool search --onlyvisible --name '^Foafnaut$' 2>/dev/null | head -n 1) || true
  fi
  [[ -z "$window" ]] || break
  sleep 0.1
done
if [[ -z "$window" ]]; then
  echo 'Foafnaut did not show a window' >&2
  exit 1
fi

wait_for_pixel() {
  local wanted_r=$1 wanted_g=$2 wanted_b=$3 pixel=''
  local r g b deadline=$((SECONDS + 20))
  while (( SECONDS < deadline )); do
    require_host
    # Read from the X server after presentation. The point is inside the swatch.
    pixel=$(import -window "$window" -crop 1x1+30+120 -depth 8 rgb:- 2>/dev/null | od -An -tu1) || pixel=''
    read -r r g b <<<"$pixel"
    if [[ "$r" =~ ^[0-9]+$ && "$g" =~ ^[0-9]+$ && "$b" =~ ^[0-9]+$ ]] &&
       (( (r - wanted_r)**2 + (g - wanted_g)**2 + (b - wanted_b)**2 <= 12 )); then
      return
    fi
    sleep 0.1
  done
  printf 'Expected RGB %d %d %d at the swatch. Last pixel was %s\n' \
    "$wanted_r" "$wanted_g" "$wanted_b" "$pixel" >&2
  exit 1
}

wait_for_pixel 176 48 48
xdotool mousemove --window "$window" 30 30 click 1
if (( $# == 5 )); then
  xdotool type --clearmodifiers foaf
  wait_for_pixel 32 80 160
  echo 'PASS: trusted native text input changed the displayed Foafnaut swatch from red to blue'
else
  wait_for_pixel 32 80 160
  echo "PASS: the native pointer click changed the displayed Foafnaut swatch from red to blue ($backend)"
fi

#!/usr/bin/env bash
# Run an existing Linux x86-64 Foafnaut archive from an Apple Silicon Mac.
set -euo pipefail

usage() {
  echo "Usage: $0 --check NATIVE_ARCHIVE | --browser LINUX_BROWSER_TARBALL [URL] | --diagnose" >&2
  exit 2
}

mode=${1:-}
case "$mode" in
  --check) [[ $# == 2 ]] || usage ;;
  --browser) [[ $# == 2 || $# == 3 ]] || usage ;;
  --diagnose) [[ $# == 1 ]] || usage ;;
  *) usage ;;
esac

podman_cmd=(podman)
if [[ -n ${FOAFNAUT_PODMAN_CONNECTION:-} ]]; then
  podman_cmd+=(--connection "$FOAFNAUT_PODMAN_CONNECTION")
fi
if ! perl -e 'alarm 10; exec @ARGV' "${podman_cmd[@]}" info >/dev/null; then
  echo 'The Linux VM did not answer. Run podman machine list and check the guest boot log before retrying.' >&2
  exit 1
fi

if [[ $mode == --diagnose ]]; then
  container=$("${podman_cmd[@]}" ps --format '{{.ID}} {{.Ports}}' |
    awk '/127[.]0[.]0[.]1:5909->5900/ && !found { print $1; found = 1 }')
  [[ -n $container ]] || { echo 'No running browser container forwards 127.0.0.1:5909.' >&2; exit 1; }
  printf 'Foafnaut browser container: %s\n' "$container"
  "${podman_cmd[@]}" top "$container"
  "${podman_cmd[@]}" logs --tail 60 "$container" 2>&1 | sed '/VNC password:/d'
  exit
fi

archive=$2
url=${3:-https://example.org/}
[[ -f $archive ]] || { echo "Archive does not exist: $archive" >&2; exit 1; }
case $archive in
  /*) ;;
  *) archive=$PWD/$archive ;;
esac

run_args=(run --rm -i --platform linux/amd64)
if [[ $mode == --browser ]]; then
  run_args+=(-p 127.0.0.1:5909:5900)
fi

guest_script=$(cat <<'GUEST'
set -euo pipefail
test "$(uname -m)" = x86_64
work=$(mktemp -d)
tar -xzf - -C "$work"
if [[ $1 == --check ]]; then
  cd "$work/foafnaut-native-linux-x86_64"
  sha256sum -c SHA256SUMS
  if ldd ./foafnaut-native-desktop | awk '/libcurl\.so.*not found/ { missing = 1 } END { exit !missing }'; then
    apt-get update -qq
    apt-get install -qy --no-install-recommends libcurl4t64 ca-certificates
  fi
  exec ./foafnaut-native-desktop ./libweb-render.so --check-render-plan
fi

cd "$work/foafnaut-linux-x86_64"
sha256sum -c SHA256SUMS
echo 'Installing Linux display runtime. Wait for the temporary VNC password before connecting.'
export DEBIAN_FRONTEND=noninteractive
apt-get update -qq
apt-get install -qy --no-install-recommends \
  libsdl2-2.0-0 libvulkan1 mesa-vulkan-drivers xvfb xauth x11vnc
echo 'Display runtime installed. Starting Xvfb.'
export SDL_VIDEODRIVER=x11
export VK_DRIVER_FILES="$(find /usr/share/vulkan/icd.d -name 'lvp_icd*.json' -print -quit)"
test -n "$VK_DRIVER_FILES"
export XDG_RUNTIME_DIR="$(mktemp -d)"
# Poll the X socket because the X server skips signalling a parent at PID 1.
export DISPLAY=:99 XAUTHORITY="$work/Xauthority"
touch "$XAUTHORITY"
cookie=$(od -An -N16 -tx1 /dev/urandom | tr -d '[:space:]')
xauth add "$DISPLAY" . "$cookie"
Xvfb "$DISPLAY" -screen 0 1280x900x24 -nolisten tcp -noreset -auth "$XAUTHORITY" &
xvfb_pid=$!
for ((attempt = 0; attempt < 100; attempt++)); do
  [[ -S /tmp/.X11-unix/X99 ]] && break
  kill -0 "$xvfb_pid" || { echo "Xvfb exited during startup" >&2; exit 1; }
  sleep 0.1
done
[[ -S /tmp/.X11-unix/X99 ]] || { echo "Xvfb did not open its X socket" >&2; exit 1; }

password=$(od -An -N4 -tx1 /dev/urandom | tr -d '[:space:]')
password_file=$(mktemp "$work/vnc-password.XXXXXX")
printf '%s\n' "$password" > "$password_file"
x11vnc -display "$DISPLAY" -rfbport 5900 -passwdfile "rm:$password_file" -forever -shared -quiet -bg
printf 'On the Mac, open vnc://127.0.0.1:5909 in Screen Sharing. Temporary VNC password: %s\n' "$password"
echo 'Starting the packaged Foafnaut browser.'
exec ./foafnaut --url "$2" --no-state --no-splash --perf-summary
GUEST
)

archive_stream() {
  case $archive in
    *.zip) unzip -p "$archive" foafnaut-native-linux-x86_64.tar.gz ;;
    *) cat "$archive" ;;
  esac
}
archive_stream | "${podman_cmd[@]}" "${run_args[@]}" docker.io/library/ubuntu:24.04 bash -ec "$guest_script" guest "$mode" "$url"

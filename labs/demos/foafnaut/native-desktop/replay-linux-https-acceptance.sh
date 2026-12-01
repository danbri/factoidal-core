#!/usr/bin/env bash
# Exercise the existing Linux x86-64 package in a sealed Docker container.
set -euo pipefail

if [[ $# != 1 && ( $# != 2 || ( $2 != --browser && $2 != --cancel-click && $2 != --wayland-cancel-click ) ) ]]; then
  echo "Usage: $0 LINUX_X86_64_ARCHIVE [--browser | --cancel-click | --wayland-cancel-click]" >&2
  exit 2
fi

archive=$(basename -- "$1")
directory=$(cd -- "$(dirname -- "$1")" && pwd -P)
desktop=$(cd -- "$(dirname -- "$0")" && pwd -P)
shift
test -f "$directory/$archive"

image=foafnaut-https-acceptance:ubuntu24
fixture="$desktop/fixtures/https-acceptance"
build_options=()
if [[ ${1:-} == --wayland-cancel-click ]]; then
  image=foafnaut-https-acceptance:ubuntu24-wayland
  build_options+=(--build-arg WITH_WESTON=true)
fi
docker build --platform linux/amd64 -f "$fixture/Containerfile" -t "$image" "${build_options[@]}" "$fixture"
capture_options=()
if [[ -n ${FOAFNAUT_CAPTURE_DIR:-} ]]; then
  # This optional directory is a disposable CI path writable by the test guest.
  capture=$(cd -- "$FOAFNAUT_CAPTURE_DIR" && pwd -P)
  capture_options+=(--mount "type=bind,src=$capture,dst=/capture"
                    -e FOAFNAUT_CAPTURE_DIR=/capture)
fi
tar --format=ustar -cf - \
  -C "$directory" "$archive" \
  -C "$desktop" run-https-acceptance-isolated.sh smoke-linux-https-acceptance.py https_acceptance.py \
  serve-https-acceptance.py fixtures/https-acceptance |
  docker run --rm -i --platform linux/amd64 --network none --cap-add NET_ADMIN \
    "${capture_options[@]}" -e FOAFNAUT_NATIVE_GPU_TRACE=1 "$image" bash -ec '
      work=$(mktemp -d)
      # Python imports the sibling fixture helper as the unprivileged guest.
      chmod o+rx "$work"
      cd "$work"
      tar -xf -
      tar -xzf "./$1"
      shift
      export VK_DRIVER_FILES=$(find /usr/share/vulkan/icd.d -name "lvp_icd*.json" -print -quit)
      test -n "$VK_DRIVER_FILES"
      bash ./run-https-acceptance-isolated.sh ./foafnaut-native-linux-x86_64 "$@"
    ' replay "$archive" "$@"

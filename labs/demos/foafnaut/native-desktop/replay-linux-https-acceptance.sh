#!/usr/bin/env bash
# Exercise the existing Linux x86-64 package in a sealed Docker container.
set -euo pipefail

if [[ $# != 1 && ( $# != 2 || ($2 != --browser && $2 != --address) ) &&
      ( $# != 3 || ($2 != --controls && $2 != --tabs && $2 != --long-links && $2 != --vk-present-comparison) || ! $3 =~ ^[0-9a-f]{40}$ ) ]]; then
  echo "Usage: $0 LINUX_X86_64_ARCHIVE [--browser | --address | {--controls|--tabs|--long-links|--vk-present-comparison} SOURCE_SHA]" >&2
  exit 2
fi

archive=$(basename -- "$1")
directory=$(cd -- "$(dirname -- "$1")" && pwd -P)
desktop=$(cd -- "$(dirname -- "$0")" && pwd -P)
shift
test -f "$directory/$archive"

image=foafnaut-https-acceptance:ubuntu24
fixture="$desktop/fixtures/https-acceptance"
docker build --platform linux/amd64 -f "$fixture/Containerfile" -t "$image" "$fixture"
replay() {
  local present_mode=$1
  shift
  tar --format=ustar -cf - \
    -C "$directory" "$archive" \
    -C "$desktop" run-https-acceptance-isolated.sh smoke-linux-https-acceptance.py smoke-linux-controls.py https_acceptance.py \
    serve-https-acceptance.py fixtures/https-acceptance |
    docker run --rm -i --platform linux/amd64 --network none --cap-add NET_ADMIN \
      -e FOAFNAUT_NATIVE_GPU_TRACE=1 -e "MESA_VK_WSI_PRESENT_MODE=$present_mode" \
      -e FOAFNAUT_NATIVE_BOOTSTRAP_URL -e FOAFNAUT_EXPECT_ENGINE_SHA "$image" bash -ec '
        work=$(mktemp -d)
        # The unprivileged Python fixture discovers sibling modules in this directory.
        chmod o+rx "$work"
        cd "$work"
        tar -xf -
        tar -xzf "./$1"
        shift
        export VK_DRIVER_FILES=$(find /usr/share/vulkan/icd.d -name "lvp_icd*.json" -print -quit)
        test -n "$VK_DRIVER_FILES"
        bash ./run-https-acceptance-isolated.sh ./foafnaut-native-linux-x86_64 "$@"
      ' replay "$archive" "$@"
}

if [[ ${1:-} == --vk-present-comparison ]]; then
  image=$(docker image inspect --format '{{.Id}}' "$image")
  unset FOAFNAUT_NATIVE_BOOTSTRAP_URL FOAFNAUT_EXPECT_ENGINE_SHA
  failed=0
  for present_mode in fifo immediate; do
    printf 'Vulkan WSI diagnostic arm: %s, image %s\n' "$present_mode" "$image"
    if replay "$present_mode" "$@"; then
      printf 'Vulkan WSI diagnostic %s: passed\n' "$present_mode"
    else
      printf 'Vulkan WSI diagnostic %s: failed\n' "$present_mode" >&2
      failed=1
    fi
  done
  exit "$failed"
fi

replay immediate "$@"

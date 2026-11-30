#!/usr/bin/env bash
# Exercise the existing Linux x86-64 package in a sealed Docker container.
set -euo pipefail

if [[ $# != 1 && ( $# != 2 || ($2 != --browser && $2 != --address) ) &&
      ( $# != 3 || ($2 != --controls && $2 != --tabs && $2 != --long-links) || ! $3 =~ ^[0-9a-f]{40}$ ) ]]; then
  echo "Usage: $0 LINUX_X86_64_ARCHIVE [--browser | --address | {--controls|--tabs|--long-links} SOURCE_SHA]" >&2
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
tar --format=ustar -cf - \
  -C "$directory" "$archive" \
  -C "$desktop" run-https-acceptance-isolated.sh smoke-linux-https-acceptance.py smoke-linux-controls.py https_acceptance.py \
  serve-https-acceptance.py fixtures/https-acceptance |
  docker run --rm -i --platform linux/amd64 --network none --cap-add NET_ADMIN \
    -e FOAFNAUT_NATIVE_GPU_TRACE=1 -e MESA_VK_WSI_PRESENT_MODE=immediate \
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

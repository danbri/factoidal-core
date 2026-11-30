#!/usr/bin/env bash
# Exercise the existing Linux x86-64 package in a sealed Docker container.
set -euo pipefail

if [[ $# != 1 && ( $# != 2 || $2 != --browser ) ]]; then
  echo "Usage: $0 LINUX_X86_64_ARCHIVE [--browser]" >&2
  exit 2
fi

archive=$(basename -- "$1")
directory=$(cd -- "$(dirname -- "$1")" && pwd -P)
desktop=$(cd -- "$(dirname -- "$0")" && pwd -P)
shift
test -f "$directory/$archive"

image=foafnaut-https-acceptance:ubuntu24
# Use the same immediate Mesa presentation mode as the native Xvfb window check.
fixture="$desktop/fixtures/https-acceptance"
docker build --platform linux/amd64 -f "$fixture/Containerfile" -t "$image" "$fixture"
tar --format=ustar -cf - \
  -C "$directory" "$archive" \
  -C "$desktop" run-https-acceptance-isolated.sh smoke-linux-https-acceptance.py https_acceptance.py \
  serve-https-acceptance.py fixtures/https-acceptance |
  docker run --rm -i --platform linux/amd64 --network none --cap-add NET_ADMIN \
    -e FOAFNAUT_NATIVE_GPU_TRACE=1 -e MESA_VK_WSI_PRESENT_MODE=immediate "$image" bash -ec '
      work=$(mktemp -d)
      # Python needs to read the directory as the fixture guest.
      chmod o+rx "$work"
      cd "$work"
      tar -xf -
      tar -xzf "./$1"
      shift
      export VK_DRIVER_FILES=$(find /usr/share/vulkan/icd.d -name "lvp_icd*.json" -print -quit)
      test -n "$VK_DRIVER_FILES"
      bash ./run-https-acceptance-isolated.sh ./foafnaut-native-linux-x86_64 "$@"
    ' replay "$archive" "$@"

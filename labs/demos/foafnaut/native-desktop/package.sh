#!/usr/bin/env bash
# Assemble the optional Deno-free fixture from a verified native engine.
set -euo pipefail

if [[ $# != 2 ]]; then
  echo "Usage: $0 LIBWEB_RENDER NEW_PACKAGE_DIRECTORY" >&2
  exit 2
fi

source_dir=$(cd -- "$(dirname -- "$0")" && pwd -P)
lab=$(dirname -- "$source_dir")
engine=$1
output=$2
[[ -f $engine ]] || { echo "Engine library does not exist: $engine" >&2; exit 1; }
[[ ! -e $output && ! -L $output ]] || {
  echo "Package path already exists: $output" >&2
  exit 1
}

case $(uname -s) in
  Darwin) extension=dylib ;;
  Linux) extension=so ;;
  *) echo 'This package supports macOS and Linux' >&2; exit 2 ;;
esac

output_name=$(basename -- "$output")
mkdir -p -- "$(dirname -- "$output")"
output_parent=$(cd -- "$(dirname -- "$output")" && pwd -P)
stage=$(mktemp -d "$output_parent/.foafnaut-native-package.XXXXXXXX")
trap 'rm -rf -- "$stage"' EXIT

case $extension in
  dylib)
    xcrun clang -dynamiclib -fobjc-arc -O2 -Wall -Wextra -Werror \
      -framework Cocoa -framework QuartzCore \
      -Wl,-install_name,@rpath/libnative-window.dylib "$lab/native_window.m" \
      -o "$stage/libnative-window.dylib"
    ;;
  so)
    pkg-config --atleast-version=2.0.18 sdl2 || {
      echo 'SDL2 development headers 2.0.18 or newer are required' >&2
      exit 1
    }
    read -ra sdl_cflags <<<"$(pkg-config --cflags sdl2)"
    read -ra sdl_libs <<<"$(pkg-config --libs sdl2)"
    "${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Werror -fPIC -shared -Wl,-z,defs \
      "${sdl_cflags[@]}" "$lab/native_window_linux.c" "${sdl_libs[@]}" -lm \
      -o "$stage/libnative-window.so"
    ;;
esac

cargo build --locked --release --manifest-path "$source_dir/Cargo.toml" \
  --target-dir "$source_dir/target"
install -m 755 "$source_dir/target/release/foafnaut-native-desktop" "$stage/"
cp -- "$engine" "$stage/libweb-render.$extension"
cp -- "$lab/../../../LICENSE" "$lab/../../../third_party/notices/GMP-NOTICE.txt" "$stage/"

"$stage/foafnaut-native-desktop" "$stage/libweb-render.$extension" --check-render-plan

cat > "$stage/foafnaut" <<LAUNCHER
#!/bin/sh
set -eu
bundle=\$(CDPATH= cd -- "\$(dirname -- "\$0")" && pwd -P)
exec "\$bundle/foafnaut-native-desktop" "\$bundle/libweb-render.$extension" --window "\$bundle/libnative-window.$extension" "\$@"
LAUNCHER
chmod 755 "$stage/foafnaut"
(
  cd -- "$stage"
  shasum -a 256 LICENSE GMP-NOTICE.txt foafnaut foafnaut-native-desktop \
    "libweb-render.$extension" "libnative-window.$extension" > SHA256SUMS
)
# Use mkdir as the claim so another packager cannot take the output path.
output="$output_parent/$output_name"
mkdir -- "$output"
if ! perl -e 'rename $ARGV[0], $ARGV[1] or die "Cannot publish package: $!\n"' "$stage" "$output"; then
  rmdir -- "$output"
  exit 1
fi
printf 'Packaged at %s\n' "$output"

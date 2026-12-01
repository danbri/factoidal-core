#!/usr/bin/env bash
# Assemble the Deno-free browser from a verified native engine.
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

host_commit=$(git -C "$lab" rev-parse --verify HEAD 2>/dev/null || true)
host_version=$(sed -n 's/^  "version": "\([^"]*\)".*/\1/p' "$lab/../../../npm/factoidal/package.json" | head -1)
FOAFNAUT_HOST_COMMIT="$host_commit" FOAFNAUT_HOST_VERSION="$host_version" \
  cargo build --locked --release --manifest-path "$source_dir/Cargo.toml" \
  --target-dir "$source_dir/target"
install -m 755 "$source_dir/target/release/foafnaut-native-desktop" "$stage/"
cp -- "$engine" "$stage/libweb-render.$extension"
cp -- "$lab/../../../LICENSE" "$lab/../../../third_party/notices/GMP-NOTICE.txt" "$stage/"
font_source="$lab/../../../third_party/fonts"
while IFS= read -r file; do
  mkdir -p "$stage/fonts/$(dirname -- "$file")"
  cp -- "$font_source/$file" "$stage/fonts/$file"
done < "$lab/bundled-font-files.txt"

cat > "$stage/foafnaut" <<LAUNCHER
#!/bin/sh
set -eu
bundle=\$(CDPATH= cd -- "\$(dirname -- "\$0")" && pwd -P)
if [ "\$#" -eq 0 ]; then set -- --browser; fi
if [ "\$#" -eq 1 ] && [ "\$1" = --version ]; then
  exec "\$bundle/foafnaut-native-desktop" "\$bundle/libweb-render.$extension" --version
fi
if [ "\$#" -eq 2 ] && [ "\$1" = --import-legacy-pod ]; then
  exec "\$bundle/foafnaut-native-desktop" "\$bundle/libweb-render.$extension" "\$@"
fi
exec "\$bundle/foafnaut-native-desktop" "\$bundle/libweb-render.$extension" --window "\$bundle/libnative-window.$extension" "\$@"
LAUNCHER
chmod 755 "$stage/foafnaut"

if [[ $extension == dylib ]]; then
  # Deno's standalone Mach-O app stores its embedded program in this section.
  load_commands=$(xcrun otool -l "$stage/foafnaut-native-desktop" \
    "$stage/libweb-render.dylib" "$stage/libnative-window.dylib")
  if awk '$1 == "sectname" && $2 == "d3n0l4nd" { found = 1 } END { exit !found }' <<<"$load_commands"; then
    echo 'A Deno standalone binary cannot be packaged as native Foafnaut' >&2
    exit 1
  fi
  app='Foafnaut Native.app'
  contents="$stage/$app/Contents"
  mkdir -p "$contents/MacOS" "$contents/Frameworks" "$contents/Resources"
  mv "$stage/foafnaut-native-desktop" "$contents/MacOS/"
  ln -s "$app/Contents/MacOS/foafnaut-native-desktop" "$stage/foafnaut-native-desktop"
  for library in libweb-render.dylib libnative-window.dylib; do
    mv "$stage/$library" "$contents/Frameworks/"
    ln -s "$app/Contents/Frameworks/$library" "$stage/$library"
  done
  cp "$stage/LICENSE" "$stage/GMP-NOTICE.txt" "$contents/Resources/"
  mv "$stage/fonts" "$contents/Resources/"
  cat > "$contents/Info.plist" <<'PLIST'
<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">
<plist version="1.0">
<dict>
    <key>CFBundleExecutable</key>
    <string>launch-foafnaut</string>
    <key>CFBundleIdentifier</key>
    <string>org.factoidal.foafnaut.native-desktop</string>
    <key>CFBundleName</key>
    <string>Foafnaut Native</string>
    <key>CFBundlePackageType</key>
    <string>APPL</string>
    <key>CFBundleVersion</key>
    <string>1</string>
</dict>
</plist>
PLIST
  cat > "$contents/MacOS/launch-foafnaut" <<'APP_LAUNCHER'
#!/bin/sh
set -eu
macos=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
frameworks="$(dirname -- "$macos")/Frameworks"
if [ "$#" -eq 0 ]; then set -- --browser; fi
if [ "$#" -eq 1 ] && [ "$1" = --version ]; then
  exec "$macos/foafnaut-native-desktop" "$frameworks/libweb-render.dylib" --version
fi
if [ "$#" -eq 2 ] && [ "$1" = --import-legacy-pod ]; then
  exec "$macos/foafnaut-native-desktop" "$frameworks/libweb-render.dylib" "$@"
fi
exec "$macos/foafnaut-native-desktop" "$frameworks/libweb-render.dylib" \
  --window "$frameworks/libnative-window.dylib" "$@"
APP_LAUNCHER
  chmod 755 "$contents/MacOS/launch-foafnaut"
  codesign --sign - "$stage/$app"
  codesign --verify --strict "$stage/$app"
fi

"$stage/foafnaut-native-desktop" "$stage/libweb-render.$extension" --check-render-plan
version_answer=$("$stage/foafnaut" --version)
[[ $version_answer == foafnaut\ * ]] || { echo 'Missing native engine version' >&2; exit 1; }
if [[ $extension == dylib ]]; then
  app_version=$("$contents/MacOS/launch-foafnaut" --version)
  [[ $app_version == "$version_answer" ]] || { echo 'macOS launcher version differs' >&2; exit 1; }
fi

# Exercise file URL escaping and engine decoding with the packaged engine.
python3 - "$stage" "$extension" <<'PYTHON'
import json
from pathlib import Path
import subprocess
import sys

stage = Path(sys.argv[1])
fixture = stage / "local #.html"
host = stage / "foafnaut-native-desktop"
library = stage / f"libweb-render.{sys.argv[2]}"
for source, script_runs, logs in (
    (b'<!doctype html><meta charset=windows-1252><script>console.log("caf\xe9")</script>',
     True, ["café"]),
    (b"<!doctype html><meta charset=utf-8><p>Local</p>", False, None),
):
    fixture.write_bytes(source)
    answer = json.loads(subprocess.check_output([host, library, "--check-file", fixture]))
    if (not answer["url"].endswith("/local%20%23.html")
            or answer["scriptRan"] != script_runs
            or answer["logs"] != logs
            or answer["sceneFloats"] <= 0):
        raise SystemExit(f"Native local file check failed: {answer}")
fixture.unlink()
PYTHON

(
  cd -- "$stage"
  shasum -a 256 LICENSE GMP-NOTICE.txt foafnaut foafnaut-native-desktop \
    "libweb-render.$extension" "libnative-window.$extension" > SHA256SUMS
  if [[ $extension == dylib ]]; then
    find "$app" -type f -exec shasum -a 256 {} + | LC_ALL=C sort >> SHA256SUMS
  else
    find fonts -type f -exec shasum -a 256 {} + | LC_ALL=C sort >> SHA256SUMS
  fi
)
# Use mkdir as the claim so another packager cannot take the output path.
output="$output_parent/$output_name"
mkdir -- "$output"
if ! perl -e 'rename $ARGV[0], $ARGV[1] or die "Cannot publish package: $!\n"' "$stage" "$output"; then
  rmdir -- "$output"
  exit 1
fi
printf 'Packaged at %s\n' "$output"

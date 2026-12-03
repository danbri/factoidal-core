#!/usr/bin/env bash
set -euo pipefail

out=${1:-/private/tmp/bubblepopview-signing}
source_dir=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
mkdir -p "$out"
# The first page: BUBBLEPOP_FIRST_PAGE, else the page in the repository (build-device.sh --page
# sets the variable). Its SHA-256 is printed; the app prints the same in its bubblepopPage line.
page=${BUBBLEPOP_FIRST_PAGE:-$source_dir/pages/foafnaut-ident-sound-noconv.html}
cp -- "$page" "$out/FirstPage.html"
echo "first page: $page sha256 $(shasum -a 256 "$out/FirstPage.html" | cut -d' ' -f1)"
cp -c -- "${BUBBLEPOP_RENDERER:?}" "$out/libweb_render.a"
cp -c -- "${BUBBLEPOP_STD_TIME:?}" "$out/liblean_time.a"
cp -c -- "${BUBBLEPOP_LEAN_CORE:?}" "$out/liblean_core.a"
cp -c -- "${BUBBLEPOP_LEAN_RT:?}" "$out/libleanrt.a"
cp -c -- "${BUBBLEPOP_LIBUV:?}" "$out/libuv.a"
cargo build --release --manifest-path "$source_dir/view-host/Cargo.toml" \
  --target "${BUBBLEPOP_RUST_TARGET:-aarch64-apple-ios}" --target-dir "$out/cargo-target"
cp -- "$out/cargo-target/${BUBBLEPOP_RUST_TARGET:-aarch64-apple-ios}/release/libbubblepop_ios_view_host.a" \
  "$out/libview_host.a"

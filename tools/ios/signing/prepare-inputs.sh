#!/usr/bin/env bash
set -euo pipefail

out=${1:-/private/tmp/bubblepopview-signing}
source_dir=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
mkdir -p "$out"
cp -- "${BUBBLEPOP_FIRST_PAGE:?}" "$out/FirstPage.html"
cp -c -- "${BUBBLEPOP_RENDERER:?}" "$out/libweb_render.a"
cp -c -- "${BUBBLEPOP_STD_TIME:?}" "$out/liblean_time.a"
cp -c -- "${BUBBLEPOP_LEAN_CORE:?}" "$out/liblean_core.a"
cp -c -- "${BUBBLEPOP_LEAN_RT:?}" "$out/libleanrt.a"
cp -c -- "${BUBBLEPOP_LIBUV:?}" "$out/libuv.a"
cargo build --release --manifest-path "$source_dir/view-host/Cargo.toml" \
  --target "${BUBBLEPOP_RUST_TARGET:-aarch64-apple-ios}" --target-dir "$out/cargo-target"
cp -- "$out/cargo-target/${BUBBLEPOP_RUST_TARGET:-aarch64-apple-ios}/release/libbubblepop_ios_view_host.a" \
  "$out/libview_host.a"

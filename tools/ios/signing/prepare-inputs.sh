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
rustc --edition 2024 --crate-type staticlib --target aarch64-apple-ios -O \
  "$source_dir/view_host.rs" -o "$out/libview_host.a"

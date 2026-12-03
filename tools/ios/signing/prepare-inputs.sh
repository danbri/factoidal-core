#!/usr/bin/env bash
set -euo pipefail

out=${1:-/private/tmp/bubblepopview-signing}
source_dir=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
# BUBBLEPOP_VIEW_HOST_MANIFEST: the view host crate to build (default: the one of this checkout;
# tools/ios/phone.sh gives the crate of one commit). CARGO_TARGET_DIR: the cargo target directory
# (default: cargo-target in the inputs directory).
manifest=${BUBBLEPOP_VIEW_HOST_MANIFEST:-$source_dir/view-host/Cargo.toml}
target_dir=${CARGO_TARGET_DIR:-$out/cargo-target}
rust_target=${BUBBLEPOP_RUST_TARGET:-aarch64-apple-ios}
mkdir -p "$out"
cp -- "${BUBBLEPOP_FIRST_PAGE:?}" "$out/FirstPage.html"
cp -c -- "${BUBBLEPOP_RENDERER:?}" "$out/libweb_render.a"
cp -c -- "${BUBBLEPOP_STD_TIME:?}" "$out/liblean_time.a"
cp -c -- "${BUBBLEPOP_LEAN_CORE:?}" "$out/liblean_core.a"
cp -c -- "${BUBBLEPOP_LEAN_RT:?}" "$out/libleanrt.a"
cp -c -- "${BUBBLEPOP_LIBUV:?}" "$out/libuv.a"
cargo build --release --locked --manifest-path "$manifest" \
  --target "$rust_target" --target-dir "$target_dir"
cp -- "$target_dir/$rust_target/release/libbubblepop_ios_view_host.a" "$out/libview_host.a"

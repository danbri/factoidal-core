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
# The first page: BUBBLEPOP_FIRST_PAGE, else the page in the repository (build-device.sh --page
# sets the variable). Its SHA-256 is printed; the app prints the same in its bubblepopPage line.
page=${BUBBLEPOP_FIRST_PAGE:-$source_dir/pages/foafnaut-ident-sound-noconv.html}
cp -- "$page" "$out/FirstPage.html"
echo "first page: $page sha256 $(shasum -a 256 "$out/FirstPage.html" | cut -d' ' -f1)"
# The bundled fonts: the whole pinned OFL set with its licences and README (issue 1473). The app
# copies this folder into its bundle as `fonts`; BubblePopView gives it to the view host, and the
# engine chooses the files (bundledFonts) whose SHA-256 the host checks.
rm -rf -- "$out/fonts"
cp -R -- "$source_dir/../../third_party/fonts" "$out/fonts"
echo "fonts: $(find "$out/fonts" -type f | wc -l | tr -d ' ') files"
cp -c -- "${BUBBLEPOP_RENDERER:?}" "$out/libweb_render.a"
cp -c -- "${BUBBLEPOP_STD_TIME:?}" "$out/liblean_time.a"
cp -c -- "${BUBBLEPOP_LEAN_CORE:?}" "$out/liblean_core.a"
cp -c -- "${BUBBLEPOP_LEAN_RT:?}" "$out/libleanrt.a"
cp -c -- "${BUBBLEPOP_LIBUV:?}" "$out/libuv.a"
cargo build --release --locked --manifest-path "$manifest" \
  --target "$rust_target" --target-dir "$target_dir"
cp -- "$target_dir/$rust_target/release/libbubblepop_ios_view_host.a" "$out/libview_host.a"

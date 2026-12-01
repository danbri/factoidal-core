#!/usr/bin/env bash
set -euo pipefail

: "${FOAFNAUT_GUEST_LEAN_BUILD:?point to the retained formal/lean4/.lake/build}"
: "${CARGO_TARGET_DIR:?point to an existing native desktop Cargo target directory}"
: "${FOAFNAUT_LEAN_LOCK:?point to the shared leanlock.sh}"
test -d "$CARGO_TARGET_DIR"

fixture=$(cd "$(dirname "$0")" && pwd)
native=$(cd "$fixture/../.." && pwd)
formal=$(cd "$native/../../../../formal/lean4" && pwd)
lean_exe=$(command -v lean)
lean_prefix=$(cd "$formal" && "$lean_exe" --print-prefix)
scratch=$(mktemp -d "${TMPDIR:-/tmp}/foafnaut-guest-native-fixture.XXXXXX")
printf 'Guest fixture scratch %s\n' "$scratch"
profile=$(mktemp -d "$scratch/profile.XXXXXX")
printf '%s\n' 'synthetic legacy snapshot' > "$scratch/snapshot"
cp "$scratch/snapshot" "$profile/state.json"
cache=$(cd "$FOAFNAUT_GUEST_LEAN_BUILD" && pwd)

# Reuse the pinned package's Rust dependency outputs and the retained Lean
# closure. Replace the four Guest-specific Lean outputs with exact sources.
cargo build --offline --locked --manifest-path "$native/Cargo.toml" --lib \
    --message-format=json > "$scratch/cargo.jsonl"
python3 - "$cache" "$scratch" <<'PY'
import json
import sys
from pathlib import Path

cache, scratch = map(Path, sys.argv[1:])
lean = cache / "lib/lean"
replaced = {
    "L4Factoidal/LWS/Client/PrivateLoopback.olean",
    "Wasm/Ops/Lws.olean",
    "Wasm/Ops/NativeGuestPod.olean",
    "Wasm/Ops/NativeGuestClient.olean",
}
for item in lean.rglob("*.olean"):
    rel = item.relative_to(lean)
    if rel.as_posix() not in replaced:
        out = scratch / "olean" / rel
        out.parent.mkdir(parents=True, exist_ok=True)
        out.symlink_to(item)
rust = scratch / "rust"
rust.mkdir()
for line in (scratch / "cargo.jsonl").read_text().splitlines():
    for name in json.loads(line).get("filenames", []):
        item = Path(name)
        out = rust / item.name
        if item.suffix in {".rlib", ".rmeta", ".dylib"} and not out.exists():
            out.symlink_to(item)
PY

export LEAN_PATH="$scratch/olean"
export GUEST_FIXTURE_LEAN="$lean_exe" GUEST_FIXTURE_SCRATCH="$scratch"
"$FOAFNAUT_LEAN_LOCK" "$formal" bash -euc '
    for module in L4Factoidal/LWS/Client/PrivateLoopback Wasm/Ops/Lws \
        Wasm/Ops/NativeGuestPod Wasm/Ops/NativeGuestClient; do
        output="$LEAN_PATH/$module.olean"
        mkdir -p "$(dirname "$output")"
        "$GUEST_FIXTURE_LEAN" -o "$output" "$module.lean"
    done
    "$GUEST_FIXTURE_LEAN" -c "$GUEST_FIXTURE_SCRATCH/fixture.c" Wasm/Ops/NativeGuestNativeFixture.lean
'

rustc --edition=2024 --crate-type staticlib -Dwarnings \
    -L "dependency=$scratch/rust" \
    --extern "foafnaut_native_desktop=$scratch/rust/libfoafnaut_native_desktop.rlib" \
    "$fixture/lease.rs" -o "$scratch/libguest_lease.a"
for entry in openGuest closeGuest guestSeeds guestRead guestApply guestEntropy; do
    printf '_l___private_Wasm_Ops_NativeGuestNativeFixture_0__NativeGuestFixture_%s___boxed\n' "$entry"
done > "$scratch/exports"
clang -O0 -isystem "$lean_prefix/include" -c "$scratch/fixture.c" -o "$scratch/fixture.o"
clang -std=c11 -Wall -Wextra -Werror -isystem "$lean_prefix/include" -I "$native" \
    -dynamiclib -Wl,-undefined,dynamic_lookup -Wl,-dead_strip -Wl,-exported_symbols_list,"$scratch/exports" \
    "$fixture/bridge.c" "$scratch/fixture.o" "$scratch/libguest_lease.a" -o "$scratch/libguest-fixture.dylib"
clang -O0 -isystem "$lean_prefix/include" -dynamiclib -Wl,-undefined,dynamic_lookup \
    -Wl,-force_load,"$cache/lib/libl4hacl.a" \
    "$cache/ir/L4Factoidal/Crypto/Ed25519.c" "$cache/ir/L4Factoidal/Crypto/ChaChaPoly.c" \
    -o "$scratch/libguest-crypto.dylib"

"$FOAFNAUT_LEAN_LOCK" "$formal" /usr/bin/sandbox-exec -p '(version 1)(allow default)(deny network*)' \
    "$lean_exe" --load-dynlib="$scratch/libguest-crypto.dylib" --load-dynlib="$scratch/libguest-fixture.dylib" \
    --run Wasm/Ops/NativeGuestNativeFixture.lean "$profile"
cmp "$scratch/snapshot" "$profile/state.json"
test -s "$profile/guest-pod/lws-files.json"

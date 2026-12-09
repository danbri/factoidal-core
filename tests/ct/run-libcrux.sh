#!/usr/bin/env bash
# Build and run tests/ct/ct_libcrux_mlkem.c over the vendored libcrux ML-KEM C.
#   tests/ct/run-libcrux.sh            correctness only (no Valgrind)
#   tests/ct/run-libcrux.sh valgrind   memcheck check of secret-dependent jumps and addresses
# Same flags as the engine's HACL* units (-O2). The libcrux units take several minutes to compile.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
L="$ROOT/third_party/libcrux/ml-kem"
OUT="$(mktemp -d)"
trap 'rm -rf "$OUT"' EXIT
FLAGS=(-O2 -g -std=gnu11 -I "$L" -I "$L/internal" -I "$L/karamel/include" -I "$L/karamel/krmllib/dist/minimal")
MODE="${1:-plain}"
if [ "$MODE" = valgrind ]; then FLAGS+=(-DHAVE_VALGRIND); fi
files=()
for s in libcrux_core libcrux_ct_ops libcrux_mlkem768_portable libcrux_mlkem1024_portable libcrux_mlkem_portable libcrux_sha3_portable; do
  files+=("$L/$s.c")
done
"${CC:-cc}" "${FLAGS[@]}" "$ROOT/tests/ct/ct_libcrux_mlkem.c" "${files[@]}" -o "$OUT/ct_libcrux_mlkem"
if [ "$MODE" = valgrind ]; then
  RC=0
  valgrind --tool=memcheck --error-exitcode=0 --track-origins=yes --num-callers=30 "$OUT/ct_libcrux_mlkem" || RC=$?
  exit "$RC"
else
  "$OUT/ct_libcrux_mlkem"
fi

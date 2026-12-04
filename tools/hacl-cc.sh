#!/usr/bin/env bash
# Print the C compiler for HACL* units and their shims.
# Order: $L4_HACL_CC if set; else `gcc` when `gcc --version` does not say clang
# (on macOS `gcc` is Apple clang); else ${CC:-cc}.
# Reason: clang -O2 for x86-64 puts a branch on secret data into HACL*'s
# bignum Montgomery reduction; gcc does not.  Owner, 2026-12-04: "Option 1: gcc,
# refuse".  https://github.com/danbri/factoidal-core/issues/1200
# The same rule is in formal/lean4/lakefile.lean (haclCompiler).
set -euo pipefail
if [ -n "${L4_HACL_CC:-}" ]; then printf '%s\n' "$L4_HACL_CC"; exit 0; fi
if v="$(gcc --version 2>/dev/null)" && ! printf '%s' "$v" | grep -qi clang; then
  printf 'gcc\n'; exit 0
fi
printf '%s\n' "${CC:-cc}"

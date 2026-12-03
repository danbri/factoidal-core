// Fast path for lean_cstr_to_nat in the Lean runtime that build-leanrt-no-gmp.sh builds.
//
// Lean 4.33.1 core: Float.ofScientific (Init/Data/OfScientific.lean) tests `m < 2 ^ 53`, and
// the compiled code makes 2^53 with lean_cstr_to_nat("9007199254740992") in every call;
// Float.ofNat, Nat.toFloat and Float.ofInt go through it. With the big numbers of this
// runtime (no GMP) one such call costs about 4,900 instructions (docs/designissues/
// 2026-12-03-bubblepopview-frame-path.md, finding 4.2).
//
// build-leanrt-no-gmp.sh compiles runtime/object.cpp with -Dlean_cstr_to_nat=lean_cstr_to_nat_big,
// so the original function is defined under that name, and this file defines lean_cstr_to_nat.
// A text of 1 to 18 decimal digits and nothing else is read with 64-bit arithmetic (at most
// 10^18 - 1, below 2^63). Any other text goes to the original function, unchanged.
#include <stdint.h>
#include <lean/lean.h>

extern "C" lean_object * lean_cstr_to_nat_big(char const * n);

extern "C" LEAN_EXPORT lean_object * lean_cstr_to_nat(char const * n) {
    uint64_t v = 0;
    unsigned i = 0;
    while (i < 19 && n[i] >= '0' && n[i] <= '9') { v = v * 10 + (uint64_t)(n[i] - '0'); i++; }
    if (i >= 1 && i <= 18 && n[i] == '\0') return lean_uint64_to_nat(v);
    return lean_cstr_to_nat_big(n);
}

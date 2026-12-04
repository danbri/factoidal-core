/* l4_hacl_ct_policy.h — which HACL* secret-key operations this build refuses,
 * decided from the compiler and the target of THIS translation unit.
 *
 * Issue 1200 (https://github.com/danbri/factoidal-core/issues/1200): clang -O2
 * for x86-64 compiles the mask select at the end of
 * Hacl_Bignum_AlmostMontgomery_bn_almost_mont_reduction_u64 (Hacl_Bignum.c)
 * into a jump on the reduction carry.  Every HACL* modular exponentiation with
 * a secret exponent goes through that function: Hacl_Bignum64_mod_exp_consttime
 * and Hacl_RSAPSS_rsapss_sign.  gcc -O2 on x86-64 and Apple clang on arm64
 * compile it with no branch (tests/ct/ct_valgrind.c, CI workflow
 * check-k256-ct.yml).
 *
 * Owner, 2026-12-04, verbatim: "Option 1: gcc, refuse" (compile HACL* with gcc
 * where it exists, and refuse RSA private-key operations in clang x86-64
 * builds).  So:
 *   - lakefile.lean and labs/demos/foafnaut/build-web-render.sh compile the
 *     HACL* units and their shims with gcc when a real gcc exists
 *     (tools/hacl-cc.sh; override L4_HACL_CC);
 *   - a shim compiled by clang for x86-64 refuses each RSA private-key
 *     operation (the empty result, as every other refusal) and writes one line
 *     to standard error that names the issue.
 * The test assumes that a shim and the HACL* units it calls come from the same
 * compiler; both build scripts compile them in one list.
 *
 * There is no switch that turns the refusal off.  The next step is a check of
 * the compiled object, not a flag: see the issue.
 */
#ifndef L4_HACL_CT_POLICY_H
#define L4_HACL_CT_POLICY_H

#include <stdio.h>

#if defined(__clang__) && defined(__x86_64__)
#define L4_HACL_BIGNUM_SECRET_REFUSED 1
#else
#define L4_HACL_BIGNUM_SECRET_REFUSED 0
#endif

/* One line on standard error, once per process, when an operation is refused. */
static inline void l4_hacl_bignum_refusal_note(const char *what) {
  static int said = 0;
  if (said) return;
  said = 1;
  fprintf(stderr,
          "factoidal: %s refused: this build compiled HACL* bignum code with clang for x86-64, "
          "which adds a branch on secret data; build with gcc (L4_HACL_CC). "
          "https://github.com/danbri/factoidal-core/issues/1200\n",
          what);
}

#endif

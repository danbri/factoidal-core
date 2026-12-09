/* ct_libcrux_mlkem.c — Valgrind memcheck test that libcrux ML-KEM encapsulation and
 * decapsulation, as compiled for the engine, have no branch and no memory address that
 * depends on secret bytes. Method and limits: tests/ct/ct_valgrind.c (secret bytes are
 * marked UNDEFINED; memcheck reports each jump and address computed from them).
 *
 * What is secret in each case (FIPS 203):
 *   encapsulation: the 32-byte message m. The encapsulation key is public.
 *   decapsulation: dk_PKE (the first 384k bytes of dk) and the implicit-rejection value z
 *     (the last 32 bytes). ek and H(ek) inside dk are public: the matrix A is sampled
 *     from rho in ek by rejection, which branches on rho by design.
 *   Each output (ciphertext, shared secret) is declassified after the call, because the
 *   test then compares it.
 * Key generation is not checked here: rho comes from the secret seed d through G, so a
 * secret seed makes the rejection sampling of A (public by the protocol) report jumps.
 * A check of key generation needs a declassification point inside libcrux after G.
 *
 * One control MUST leak (a textbook square-and-multiply); if it reports no error the
 * check cannot see a leak and the run fails. Issue
 * https://github.com/danbri/factoidal-core/issues/1551. Run: tests/ct/run-libcrux.sh valgrind
 */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#ifdef HAVE_VALGRIND
#include <valgrind/memcheck.h>
#define DECLASSIFY(p, n) VALGRIND_MAKE_MEM_DEFINED((p), (n))
#define SECRET(p, n) VALGRIND_MAKE_MEM_UNDEFINED((p), (n))
#define ERRORS() ((long)VALGRIND_COUNT_ERRORS)
#else
#define DECLASSIFY(p, n) ((void)(p), (void)(n))
#define SECRET(p, n) ((void)(p), (void)(n))
#define ERRORS() 0L
#endif

#define L4PQ_NO_LEAN
#include "../../formal/lean4/ffi/libcrux_pqc.c"

static int failures = 0;

static void expect_errors(const char *label, long before, int must_leak) {
  long n = ERRORS() - before;
#ifdef HAVE_VALGRIND
  int ok = must_leak ? (n > 0) : (n == 0);
  printf("%s %s: %ld memcheck errors (%s)\n", ok ? "PASS" : "FAIL", label, n,
         must_leak ? "control, must be more than 0" : "must be 0");
  if (!ok) failures++;
#else
  (void)n; (void)must_leak;
  printf("SKIP %s (no Valgrind)\n", label);
#endif
}

static uint64_t naive_powmod(uint64_t b, uint64_t e, uint64_t m) {
  unsigned __int128 r = 1, x = b % m;
  while (e) { if (e & 1) r = (r * x) % m; x = (x * x) % m; e >>= 1; }
  return (uint64_t)r;
}

static uint8_t ek[1568], dk[3168], ct[1568], ss[32], ss2[32];

static void one(uint8_t ps, const char *name) {
  size_t el = l4pq_mlkem_ek_len(ps), dl = l4pq_mlkem_dk_len(ps), cl = l4pq_mlkem_ct_len(ps);
  size_t k = ps == 2 ? 3 : 4;
  uint8_t seed[64], m[32];
  for (int i = 0; i < 64; i++) seed[i] = (uint8_t)(i * 7 + ps);
  for (int i = 0; i < 32; i++) m[i] = (uint8_t)(i * 13 + 1);
  if (!l4pq_mlkem_keygen(ps, seed, ek, dk)) { printf("FAIL %s keygen\n", name); failures++; return; }
  char label[96];

  SECRET(m, sizeof m);
  long before = ERRORS();
  l4pq_mlkem_encaps(ps, ek, m, ct, ss);
  snprintf(label, sizeof label, "%s encapsulate (m secret)", name);
  expect_errors(label, before, 0);
  DECLASSIFY(ct, cl); DECLASSIFY(ss, 32); DECLASSIFY(m, sizeof m);

  SECRET(dk, 384 * k);
  SECRET(dk + dl - 32, 32);
  before = ERRORS();
  l4pq_mlkem_decaps(ps, dk, ct, ss2);
  snprintf(label, sizeof label, "%s decapsulate (dk_PKE and z secret)", name);
  expect_errors(label, before, 0);
  DECLASSIFY(ss2, 32);
  int agree = memcmp(ss, ss2, 32) == 0;
  printf("%s %s shared secrets agree\n", agree ? "PASS" : "FAIL", name);
  if (!agree) failures++;

  ct[5] ^= 1; /* implicit rejection path */
  before = ERRORS();
  l4pq_mlkem_decaps(ps, dk, ct, ss2);
  snprintf(label, sizeof label, "%s decapsulate a changed ciphertext (implicit rejection)", name);
  expect_errors(label, before, 0);
  DECLASSIFY(ss2, 32);
  DECLASSIFY(dk, dl);
  (void)el;
}

int main(void) {
  one(2, "ML-KEM-768");
  one(3, "ML-KEM-1024");
  uint64_t se = 0xdeadbeefcafef00dULL;
  SECRET(&se, sizeof se);
  long before = ERRORS();
  volatile uint64_t sink = naive_powmod(3, se, 0xffffffffffffffc5ULL);
  (void)sink;
  expect_errors("control: textbook square-and-multiply (exponent secret)", before, 1);
  printf("%s ct_libcrux_mlkem: %d failures\n", failures ? "FAIL" : "PASS", failures);
  return failures ? 1 : 0;
}

/* libcrux_pqc.c — the web engine's boundary to Cryspen libcrux for ML-KEM (FIPS 203).
 *
 * Owner, 2026-12-09, verbatim: "libcrux approved" (CLAUDE.md). Issue:
 * https://github.com/danbri/factoidal-core/issues/1551 (WebCryptoAPI plan).
 * Source: third_party/libcrux/ (cryspen/libcrux tag libcrux-ml-kem-v0.0.12, commit
 * 24330863b3d1d4179e4bcea8cef6bf6fa313057e, Apache-2.0; third_party/libcrux/PROVENANCE.md).
 *
 * This file holds NO cryptographic logic. It has the shape of ffi/hacl_webcrypto.c:
 *   1. length checks on every argument before any libcrux call;
 *   2. a FRESH output of exactly the size libcrux writes;
 *   3. one libcrux call;
 *   4. secret temporaries are zeroed with a volatile-pointer loop before return.
 * Parameter sets of the plain C functions: 2 = ML-KEM-768, 3 = ML-KEM-1024 (the Lean externs
 * receive the `MlKemSet` index 0 or 1 and map it with l4pq_set). The C extraction at the pin has no
 * ML-KEM-512, so code 1 is refused (an empty answer), as is every other code.
 *
 * -DL4PQ_REFUSE (the Wasm engine build): no libcrux unit is linked and every entry point
 * refuses (an empty answer, or 0), so page WebCrypto answers NotSupportedError or
 * OperationError for ML-KEM there. The libcrux C has not been built for wasm32 yet.
 *
 * The plain C functions `l4pq_*` take and give byte buffers and do not need Lean; the
 * known-answer test tests/crypto/libcrux_mlkem_kat.py builds them with -DL4PQ_NO_LEAN.
 * The `l4_web_pq_*` functions below them are the Lean externs (Crypto/PqNative.lean).
 */
#include <stdint.h>
#include <string.h>

#ifndef L4PQ_REFUSE
#include "libcrux_mlkem768_portable.h"
#include "libcrux_mlkem1024_portable.h"
#endif

#ifdef L4PQ_REFUSE
size_t l4pq_mlkem_ek_len(uint8_t ps) { (void)ps; return 0; }
size_t l4pq_mlkem_dk_len(uint8_t ps) { (void)ps; return 0; }
size_t l4pq_mlkem_ct_len(uint8_t ps) { (void)ps; return 0; }
int l4pq_mlkem_keygen(uint8_t ps, const uint8_t seed[64], uint8_t *ek, uint8_t *dk) { (void)ps; (void)seed; (void)ek; (void)dk; return 0; }
int l4pq_mlkem_ek_valid(uint8_t ps, const uint8_t *ek) { (void)ps; (void)ek; return 0; }
int l4pq_mlkem_encaps(uint8_t ps, const uint8_t *ek, const uint8_t rand[32], uint8_t *ct, uint8_t ss[32]) { (void)ps; (void)ek; (void)rand; (void)ct; (void)ss; return 0; }
int l4pq_mlkem_decaps(uint8_t ps, const uint8_t *dk, const uint8_t *ct, uint8_t ss[32]) { (void)ps; (void)dk; (void)ct; (void)ss; return 0; }
#else
/* Sizes (FIPS 203, Table 3): encapsulation key, decapsulation key, ciphertext. */
size_t l4pq_mlkem_ek_len(uint8_t ps) { return ps == 2 ? 1184 : ps == 3 ? 1568 : 0; }
size_t l4pq_mlkem_dk_len(uint8_t ps) { return ps == 2 ? 2400 : ps == 3 ? 3168 : 0; }
size_t l4pq_mlkem_ct_len(uint8_t ps) { return ps == 2 ? 1088 : ps == 3 ? 1568 : 0; }

static void l4pq_wipe(void *p, size_t n) {
  volatile uint8_t *q = (volatile uint8_t *)p;
  while (n--) *q++ = 0;
}

/* ML-KEM.KeyGen_internal(d, z) with seed = d || z (64 bytes, FIPS 203 §6.1).
 * Writes ek (ek_len) and dk (dk_len). Returns 1, or 0 on a refused parameter set. */
int l4pq_mlkem_keygen(uint8_t ps, const uint8_t seed[64], uint8_t *ek, uint8_t *dk) {
  Eurydice_arr_c7 r;
  memcpy(r.data, seed, 64);
  if (ps == 2) {
    libcrux_ml_kem_mlkem768_MlKem768KeyPair kp = libcrux_ml_kem_mlkem768_portable_generate_key_pair(r);
    memcpy(ek, kp.pk.data, 1184);
    memcpy(dk, kp.sk.data, 2400);
    l4pq_wipe(&kp, sizeof kp);
  } else if (ps == 3) {
    libcrux_ml_kem_mlkem1024_MlKem1024KeyPair kp = libcrux_ml_kem_mlkem1024_portable_generate_key_pair(r);
    memcpy(ek, kp.pk.data, 1568);
    memcpy(dk, kp.sk.data, 3168);
    l4pq_wipe(&kp, sizeof kp);
  } else {
    l4pq_wipe(&r, sizeof r);
    return 0;
  }
  l4pq_wipe(&r, sizeof r);
  return 1;
}

/* FIPS 203 §7.2 input check: ek decodes and re-encodes to itself. 1 when valid. */
int l4pq_mlkem_ek_valid(uint8_t ps, const uint8_t *ek) {
  if (ps == 2) {
    Eurydice_arr_5f k; memcpy(k.data, ek, 1184);
    return libcrux_ml_kem_mlkem768_portable_validate_public_key(&k) ? 1 : 0;
  }
  if (ps == 3) {
    Eurydice_arr_d1 k; memcpy(k.data, ek, 1568);
    return libcrux_ml_kem_mlkem1024_portable_validate_public_key(&k) ? 1 : 0;
  }
  return 0;
}

/* ML-KEM.Encaps_internal(ek, m) with m = rand (32 bytes). Writes ct (ct_len) and the
 * shared secret ss (32). The caller checks ek with l4pq_mlkem_ek_valid first. */
int l4pq_mlkem_encaps(uint8_t ps, const uint8_t *ek, const uint8_t rand[32], uint8_t *ct, uint8_t ss[32]) {
  Eurydice_arr_ec m;
  memcpy(m.data, rand, 32);
  if (ps == 2) {
    Eurydice_arr_5f k; memcpy(k.data, ek, 1184);
    tuple_f4 r = libcrux_ml_kem_mlkem768_portable_encapsulate(&k, m);
    memcpy(ct, r.fst.data, 1088);
    memcpy(ss, r.snd.data, 32);
    l4pq_wipe(&r, sizeof r);
  } else if (ps == 3) {
    Eurydice_arr_d1 k; memcpy(k.data, ek, 1568);
    tuple_25 r = libcrux_ml_kem_mlkem1024_portable_encapsulate(&k, m);
    memcpy(ct, r.fst.data, 1568);
    memcpy(ss, r.snd.data, 32);
    l4pq_wipe(&r, sizeof r);
  } else {
    l4pq_wipe(&m, sizeof m);
    return 0;
  }
  l4pq_wipe(&m, sizeof m);
  return 1;
}

/* ML-KEM.Decaps(dk, c). Writes ss (32). Implicit rejection is libcrux's (FIPS 203 §6.3). */
int l4pq_mlkem_decaps(uint8_t ps, const uint8_t *dk, const uint8_t *ct, uint8_t ss[32]) {
  if (ps == 2) {
    Eurydice_arr_7d k; Eurydice_arr_2b c;
    memcpy(k.data, dk, 2400); memcpy(c.data, ct, 1088);
    Eurydice_arr_ec r = libcrux_ml_kem_mlkem768_portable_decapsulate(&k, &c);
    memcpy(ss, r.data, 32);
    l4pq_wipe(&k, sizeof k); l4pq_wipe(&r, sizeof r);
    return 1;
  }
  if (ps == 3) {
    Eurydice_arr_a8 k; Eurydice_arr_d1 c;
    memcpy(k.data, dk, 3168); memcpy(c.data, ct, 1568);
    Eurydice_arr_ec r = libcrux_ml_kem_mlkem1024_portable_decapsulate(&k, &c);
    memcpy(ss, r.data, 32);
    l4pq_wipe(&k, sizeof k); l4pq_wipe(&r, sizeof r);
    return 1;
  }
  return 0;
}
#endif /* L4PQ_REFUSE */

#ifndef L4PQ_NO_LEAN
#include <lean/lean.h>

static lean_obj_res l4pq_empty(void) { return lean_alloc_sarray(1, 0, 0); }
static lean_obj_res l4pq_fresh(size_t n) { return lean_alloc_sarray(1, n, n); }
#define L4PQ_SIZE(x) lean_sarray_size(x)
#define L4PQ_PTR(x) lean_sarray_cptr(x)
/* The Lean `MlKemSet` arrives as its constructor index (0 = ML-KEM-768, 1 = ML-KEM-1024). */
static uint8_t l4pq_set(uint8_t idx) { return idx == 0 ? 2 : idx == 1 ? 3 : 0; }

/* seed (64) -> ek || dk, or empty on a refused parameter set or a wrong seed length. */
LEAN_EXPORT lean_obj_res l4_web_pq_mlkem_keygen(uint8_t set, b_lean_obj_arg seed) {
  uint8_t ps = l4pq_set(set);
  size_t el = l4pq_mlkem_ek_len(ps), dl = l4pq_mlkem_dk_len(ps);
  if (el == 0 || L4PQ_SIZE(seed) != 64) return l4pq_empty();
  lean_obj_res out = l4pq_fresh(el + dl);
  uint8_t *o = L4PQ_PTR(out);
  l4pq_mlkem_keygen(ps, L4PQ_PTR(seed), o, o + el);
  return out;
}

/* ek -> 1 when it passes the FIPS 203 §7.2 encapsulation key check, else 0. */
LEAN_EXPORT uint8_t l4_web_pq_mlkem_ek_valid(uint8_t set, b_lean_obj_arg ek) {
  uint8_t ps = l4pq_set(set);
  size_t el = l4pq_mlkem_ek_len(ps);
  if (el == 0 || L4PQ_SIZE(ek) != el) return 0;
  return (uint8_t)l4pq_mlkem_ek_valid(ps, L4PQ_PTR(ek));
}

/* ek, rand (32) -> ct || ss, or empty on a wrong length or an ek that fails the check. */
LEAN_EXPORT lean_obj_res l4_web_pq_mlkem_encaps(uint8_t set, b_lean_obj_arg ek, b_lean_obj_arg rand) {
  uint8_t ps = l4pq_set(set);
  size_t el = l4pq_mlkem_ek_len(ps), cl = l4pq_mlkem_ct_len(ps);
  if (el == 0 || L4PQ_SIZE(ek) != el || L4PQ_SIZE(rand) != 32) return l4pq_empty();
  if (!l4pq_mlkem_ek_valid(ps, L4PQ_PTR(ek))) return l4pq_empty();
  lean_obj_res out = l4pq_fresh(cl + 32);
  uint8_t *o = L4PQ_PTR(out);
  l4pq_mlkem_encaps(ps, L4PQ_PTR(ek), L4PQ_PTR(rand), o, o + cl);
  return out;
}

/* dk, ct -> ss (32), or empty on a wrong length. */
LEAN_EXPORT lean_obj_res l4_web_pq_mlkem_decaps(uint8_t set, b_lean_obj_arg dk, b_lean_obj_arg ct) {
  uint8_t ps = l4pq_set(set);
  size_t dl = l4pq_mlkem_dk_len(ps), cl = l4pq_mlkem_ct_len(ps);
  if (dl == 0 || L4PQ_SIZE(dk) != dl || L4PQ_SIZE(ct) != cl) return l4pq_empty();
  lean_obj_res out = l4pq_fresh(32);
  l4pq_mlkem_decaps(ps, L4PQ_PTR(dk), L4PQ_PTR(ct), L4PQ_PTR(out));
  return out;
}
#endif

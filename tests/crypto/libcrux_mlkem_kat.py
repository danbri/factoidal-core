#!/usr/bin/env python3
"""Known-answer test of the libcrux ML-KEM C boundary (formal/lean4/ffi/libcrux_pqc.c).

Builds the plain C functions `l4pq_*` (-DL4PQ_NO_LEAN) with the vendored libcrux units
(third_party/libcrux/ml-kem) into a temporary shared library, and checks them against
the 100 NIST known-answer cases that libcrux ships for each parameter set
(third_party/libcrux/ml-kem/tests/mlkem{768,1024}_nistkats.json): SHA3-256 of the
encapsulation key, of the decapsulation key and of the ciphertext, and the shared secret
of encapsulation and of decapsulation. It also checks that ML-KEM-512 (code 1) and an
unknown code are refused, and that a ciphertext with one changed byte gives a different
shared secret (implicit rejection, FIPS 203 section 6.3).

Issue https://github.com/danbri/factoidal-core/issues/1551. Exit 0 when every case agrees.
Usage: python3 tests/crypto/libcrux_mlkem_kat.py [--cc gcc]
"""
import argparse, ctypes, hashlib, json, os, subprocess, sys, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
LC = os.path.join(ROOT, "third_party", "libcrux", "ml-kem")
UNITS = ["libcrux_core", "libcrux_ct_ops", "libcrux_mlkem768_portable", "libcrux_mlkem1024_portable",
         "libcrux_mlkem_portable", "libcrux_sha3_portable"]
SIZES = {2: (1184, 2400, 1088), 3: (1568, 3168, 1568)}
FILES = {2: "mlkem768_nistkats.json", 3: "mlkem1024_nistkats.json"}


def build(cc, out):
    inc = ["-I", LC, "-I", os.path.join(LC, "internal"), "-I", os.path.join(LC, "karamel", "include"),
           "-I", os.path.join(LC, "karamel", "krmllib", "dist", "minimal")]
    src = [os.path.join(LC, u + ".c") for u in UNITS] + [os.path.join(ROOT, "formal", "lean4", "ffi", "libcrux_pqc.c")]
    subprocess.run([cc, "-std=gnu11", "-O1", "-fPIC", "-shared", "-DL4PQ_NO_LEAN", *inc, *src, "-o", out], check=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cc", default=os.environ.get("CC", "gcc"))
    a = ap.parse_args()
    fails = 0
    with tempfile.TemporaryDirectory() as tmp:
        so = os.path.join(tmp, "libl4pq.so")
        build(a.cc, so)
        lib = ctypes.CDLL(so)
        for name in ("l4pq_mlkem_keygen", "l4pq_mlkem_encaps", "l4pq_mlkem_decaps", "l4pq_mlkem_ek_valid"):
            getattr(lib, name).restype = ctypes.c_int
        cases = 0
        for ps, (el, dl, cl) in SIZES.items():
            for i, k in enumerate(json.load(open(os.path.join(LC, "tests", FILES[ps])))):
                ek, dk = ctypes.create_string_buffer(el), ctypes.create_string_buffer(dl)
                ct, ss, ss2 = ctypes.create_string_buffer(cl), ctypes.create_string_buffer(32), ctypes.create_string_buffer(32)
                seed = bytes.fromhex(k["key_generation_seed"])
                ok = lib.l4pq_mlkem_keygen(ctypes.c_uint8(ps), seed, ek, dk) == 1
                ok &= lib.l4pq_mlkem_ek_valid(ctypes.c_uint8(ps), ek) == 1
                ok &= lib.l4pq_mlkem_encaps(ctypes.c_uint8(ps), ek, bytes.fromhex(k["encapsulation_seed"]), ct, ss) == 1
                ok &= lib.l4pq_mlkem_decaps(ctypes.c_uint8(ps), dk, ct, ss2) == 1
                ok &= hashlib.sha3_256(ek.raw).hexdigest() == k["sha3_256_hash_of_public_key"]
                ok &= hashlib.sha3_256(dk.raw).hexdigest() == k["sha3_256_hash_of_secret_key"]
                ok &= hashlib.sha3_256(ct.raw).hexdigest() == k["sha3_256_hash_of_ciphertext"]
                ok &= ss.raw.hex() == k["shared_secret"] and ss2.raw.hex() == k["shared_secret"]
                bad = bytearray(ct.raw); bad[0] ^= 1
                lib.l4pq_mlkem_decaps(ctypes.c_uint8(ps), dk, bytes(bad), ss2)
                ok &= ss2.raw != ss.raw
                cases += 1
                if not ok:
                    fails += 1
                    print(f"FAIL parameter set {ps} case {i}")
        buf = ctypes.create_string_buffer(4000)
        for code in (0, 1, 4):
            if lib.l4pq_mlkem_keygen(ctypes.c_uint8(code), bytes(64), buf, buf) != 0:
                fails += 1
                print(f"FAIL parameter set code {code} not refused")
    print(f"libcrux ML-KEM KAT: {cases - fails} pass, {fails} fail (out of {cases} cases, ML-KEM-768 and ML-KEM-1024)")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())

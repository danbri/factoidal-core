/-
L4Factoidal.Crypto.PqNative — the web engine's boundary to Cryspen libcrux for ML-KEM
(FIPS 203): the externs that `crypto.subtle` of page scripts calls for ML-KEM-768 and
ML-KEM-1024, each guarded by its length precondition.

Owner, 2026-12-09, verbatim: "libcrux approved" (CLAUDE.md). Issue:
https://github.com/danbri/factoidal-core/issues/1551. C side: `ffi/libcrux_pqc.c`, over the
vendored libcrux C of `third_party/libcrux/` (tag libcrux-ml-kem-v0.0.12, commit
24330863b3d1d4179e4bcea8cef6bf6fa313057e; `third_party/libcrux/PROVENANCE.md`).

The boundary has the form of `Crypto.WebHacl`: each extern takes a proof of its length
precondition, the wrapper decides the precondition, calls, and checks the size of the
answer (`*_size` theorems). The externs are `opaque`: no theorem here depends on what libcrux
computes. What libcrux states it proves is partial (PROVENANCE.md); the C is checked by the
NIST known-answer files (`tests/crypto/libcrux_mlkem_kat.py`) and Valgrind
(`tests/ct/run-libcrux.sh valgrind`).

ML-KEM-512 has no C at the pin: `MlKemSet` has no constructor for it, so no call for it can
be written.

No `sorry`, no `axiom`, no `partial`.
-/
namespace L4Factoidal.Crypto.PqNative

/-- The ML-KEM parameter sets that the vendored C has (FIPS 203 Table 2). -/
inductive MlKemSet where
  | k768 | k1024
  deriving DecidableEq, Repr, Inhabited

/-! An `MlKemSet` crosses the C boundary as its constructor index (Lean passes an enumeration
as `uint8_t`): 0 = ML-KEM-768, 1 = ML-KEM-1024; `ffi/libcrux_pqc.c` maps it to its own codes 2
and 3. Every extern takes the set as its first, explicit argument. Cost of the first version
(2026-12-09): three externs took the set as an implicit argument of their precondition and a
`code : UInt8` beside it; Lean passed both, so the C read the set's index as the code and every
later argument one place off; the plain C known-answer test could not see it. -/

/-- FIPS 203 Table 3: encapsulation key, decapsulation key and ciphertext sizes in bytes. -/
def MlKemSet.ekLen : MlKemSet → Nat | .k768 => 1184 | .k1024 => 1568
def MlKemSet.dkLen : MlKemSet → Nat | .k768 => 2400 | .k1024 => 3168
def MlKemSet.ctLen : MlKemSet → Nat | .k768 => 1088 | .k1024 => 1568

/-- The size of the seed `d ‖ z` (FIPS 203 §6.1) and of a shared secret. -/
def seedLen : Nat := 64
def ssLen : Nat := 32

/-- The algorithm names of the Web Cryptography modern algorithms draft. -/
def MlKemSet.name : MlKemSet → String | .k768 => "ML-KEM-768" | .k1024 => "ML-KEM-1024"

def MlKemSet.ofName? : String → Option MlKemSet
  | "ML-KEM-768" => some .k768 | "ML-KEM-1024" => some .k1024 | _ => none

theorem MlKemSet.ofName_name (s : MlKemSet) : MlKemSet.ofName? s.name = some s := by cases s <;> rfl

/-- The OID of id-alg-ml-kem-768 and id-alg-ml-kem-1024 (2.16.840.1.101.3.4.4.2 and .3), contents only. -/
def MlKemSet.oid : MlKemSet → List UInt8
  | .k768 => [0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x04, 0x02]
  | .k1024 => [0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x04, 0x03]

abbrev KeygenPre (seed : ByteArray) : Prop := seed.size = seedLen
abbrev EkPre (s : MlKemSet) (ek : ByteArray) : Prop := ek.size = s.ekLen
abbrev EncapsPre (s : MlKemSet) (ek rand : ByteArray) : Prop := ek.size = s.ekLen ∧ rand.size = ssLen
abbrev DecapsPre (s : MlKemSet) (dk ct : ByteArray) : Prop := dk.size = s.dkLen ∧ ct.size = s.ctLen

@[extern "l4_web_pq_mlkem_keygen"]
opaque keygenRaw (s : MlKemSet) (seed : @& ByteArray) (h : KeygenPre seed) : ByteArray
@[extern "l4_web_pq_mlkem_ek_valid"]
opaque ekValidRaw (s : MlKemSet) (ek : @& ByteArray) (h : EkPre s ek) : UInt8
@[extern "l4_web_pq_mlkem_encaps"]
opaque encapsRaw (s : MlKemSet) (ek rand : @& ByteArray) (h : EncapsPre s ek rand) : ByteArray
@[extern "l4_web_pq_mlkem_decaps"]
opaque decapsRaw (s : MlKemSet) (dk ct : @& ByteArray) (h : DecapsPre s dk ct) : ByteArray

/-- ML-KEM.KeyGen_internal(d, z) from the 64-byte seed: `(ek, dk)`, or `none` on a wrong
seed length or an answer of the wrong size (the C answers empty when it refuses). -/
def keygen? (s : MlKemSet) (seed : ByteArray) : Option (ByteArray × ByteArray) :=
  if h : KeygenPre seed then
    let out := keygenRaw s seed h
    if out.size = s.ekLen + s.dkLen then some (out.extract 0 s.ekLen, out.extract s.ekLen out.size) else none
  else none

/-- The encapsulation key check of FIPS 203 §7.2 (decode then re-encode is the identity). -/
def ekValid (s : MlKemSet) (ek : ByteArray) : Bool :=
  if h : EkPre s ek then ekValidRaw s ek h == 1 else false

/-- ML-KEM.Encaps_internal(ek, m): `(ciphertext, shared secret)`, or `none` on a wrong length
or an encapsulation key that fails the check. -/
def encaps? (s : MlKemSet) (ek rand : ByteArray) : Option (ByteArray × ByteArray) :=
  if h : EncapsPre s ek rand then
    let out := encapsRaw s ek rand h
    if out.size = s.ctLen + ssLen then some (out.extract 0 s.ctLen, out.extract s.ctLen out.size) else none
  else none

/-- ML-KEM.Decaps(dk, c): the 32-byte shared secret (implicit rejection is libcrux's), or
`none` on a wrong length. -/
def decaps? (s : MlKemSet) (dk ct : ByteArray) : Option ByteArray :=
  if h : DecapsPre s dk ct then
    let out := decapsRaw s dk ct h
    if out.size = ssLen then some out else none
  else none

/-- Kind: API contract (sizes). Says: every key pair `keygen?` answers has the sizes of
FIPS 203 Table 3. Does not say: that the bytes are ML-KEM's (that is libcrux's part). -/
theorem keygen?_size {s : MlKemSet} {seed ek dk : ByteArray} (h : keygen? s seed = some (ek, dk)) :
    ek.size = s.ekLen ∧ dk.size = s.dkLen := by
  unfold keygen? at h
  split at h
  · dsimp only at h
    split at h
    · rename_i hs
      cases h
      simp only [ByteArray.size_extract]
      omega
    · cases h
  · cases h

/-- Kind: API contract. Says: `keygen?` refuses, with no call, a seed of the wrong size. -/
theorem keygen?_none_of_not {s : MlKemSet} {seed : ByteArray} (h : seed.size ≠ seedLen) :
    keygen? s seed = none := by
  unfold keygen?
  simp [KeygenPre, h]

/-- Kind: API contract (sizes). Says: a shared secret from `decaps?` has 32 bytes. -/
theorem decaps?_size {s : MlKemSet} {dk ct ss : ByteArray} (h : decaps? s dk ct = some ss) :
    ss.size = ssLen := by
  unfold decaps? at h
  split at h
  · dsimp only at h
    split at h
    · cases h; assumption
    · cases h
  · cases h

/-- Kind: API contract (sizes). Says: `encaps?` answers a ciphertext of the parameter set's
size and a 32-byte shared secret. -/
theorem encaps?_size {s : MlKemSet} {ek rand ct ss : ByteArray} (h : encaps? s ek rand = some (ct, ss)) :
    ct.size = s.ctLen ∧ ss.size = ssLen := by
  unfold encaps? at h
  split at h
  · dsimp only at h
    split at h
    · rename_i hs
      cases h
      simp only [ByteArray.size_extract]
      omega
    · cases h
  · cases h

end L4Factoidal.Crypto.PqNative

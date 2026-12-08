/-
L4Factoidal.Authz.Keys — the vendored HACL\* code as an `Authz.Crypto`
(https://github.com/danbri/factoidal/issues/916). The keys, the key store
and the JWK Set are in `Authz/KeysCore.lean`, which links no HACL\* unit.
-/
import L4Factoidal.Authz.KeysCore
import L4Factoidal.Crypto.P256Native
import L4Factoidal.Crypto.Ed25519
import L4Factoidal.Crypto.RsaNative

namespace L4Factoidal.Authz

/-- The vendored HACL\* code. -/
def hacl : Crypto :=
  { verifiers :=
      { es256 := fun pubXY msg sig => L4Factoidal.Crypto.P256.p256VerifySha256 pubXY msg sig
        rs256 := fun n e sig msg =>
          L4Factoidal.JOSE.Pkcs1.rs256Verify L4Factoidal.Crypto.Rsa.rsaPublicOp n e sig msg
        eddsa := fun pk msg sig => L4Factoidal.Crypto.Ed25519.verify pk msg sig }
    es256Sign := fun sk msg nonce => L4Factoidal.Crypto.P256.p256SignSha256 sk msg nonce
    es256Public := fun sk => L4Factoidal.Crypto.P256.p256SecretToPublic sk
    eddsaSign := fun sk msg => L4Factoidal.Crypto.Ed25519.sign sk msg
    eddsaPublic := fun sk =>
      if sk.size == 32 then
        let p := L4Factoidal.Crypto.Ed25519.secretToPublic sk
        if p.size == 32 then some p else none
      else none
    p256Decompress := fun pk => L4Factoidal.Crypto.P256.p256CompressedToRaw pk }

end L4Factoidal.Authz

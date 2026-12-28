import EthereumWallet.Sepolia
import EthereumWallet.TxSign
import L4Factoidal.Crypto.K256Native

/-! #1722. Keep the key behind the existing K256 interface. Lean owns the
approval check, signing payload, address, envelope and readback. The HACL*
binding is trusted for key operations and low-S verification. No key store,
entropy source or broadcast. In particular the binding does not guarantee
erasure of key bytes. -/
namespace EthereumWallet.Sepolia.Native
open L4Factoidal.Crypto EVMCleanroom

/-- Public x || y, without a prefix. Refuse a failed conversion. -/
def addressOf (key : K256.SecretKey) : Option Nat := do
  let pub := key.publicKey
  guard (pub.size == 64)
  return Secp.bytesToNat (Secp.keccak256 pub) % 2^160

/-- Only reached through signApproved. Independently verify the signature
and recover the requested sender from the assembled raw bytes. -/
private def signChecked (k : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (key : K256.SecretKey) (r : Request) (tx : Tx.Unsigned) : Option TxSign.Signed := do
  guard (addressOf key == some r.sender)
  let digest := Tx.signingHash tx
  let result ← K256.signHash key digest
  guard (result.recid ≤ 1 && K256.verifyLowS (K256.reduceHash digest) key.publicKey result.compact)
  let sig : Sign.Signature :=
    ⟨K256.beToNat result.r, K256.beToNat result.s, result.recid.toNat⟩
  let raw ← (TxSign.checkedRaw tx sig).toOption
  let hash ← checkRaw k c r raw
  return ⟨raw, sig, digest, hash⟩

def signApproved (k : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (key : K256.SecretKey) (a : Account) (r : Request) (consent : Option Request) :
    Option TxSign.Signed :=
  match approve a r consent with
  | none => none
  | some tx => signChecked k c key r tx

/-- A successful result demands a matching approval even if every foreign
operation is treated as opaque. The theorem does not assert ECDSA correctness. -/
theorem signApproved_requires_approval {k c key a r consent signed}
    (h : signApproved k c key a r consent = some signed) :
    approve a r consent = some r.transaction ∧ consent = some r ∧
    a.network = chainId ∧ a.address = r.sender ∧ a.nonce = r.nonce ∧
    r.maxDebit ≤ a.balance := by
  unfold signApproved at h
  cases ha : approve a r consent with
  | none => simp [ha] at h
  | some tx =>
    obtain ⟨hc, hn, _, address, nonce, funds, rfl⟩ := approve_sound ha
    exact ⟨rfl, hc, hn, address, nonce, funds⟩

#print axioms signApproved_requires_approval
end EthereumWallet.Sepolia.Native

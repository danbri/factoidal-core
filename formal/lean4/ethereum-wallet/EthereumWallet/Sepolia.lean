import EthereumWallet.TxDecode

/-! #1722. Ordinary native transfers only. No secret, network or UI access.
A caller must supply fresh observations and obtain consent in trusted chrome. -/
namespace EthereumWallet.Sepolia

open EVMCleanroom

def chainId : Nat := 11155111

structure Request where
  network : Nat
  sender : Nat
  recipient : Nat
  nonce : Nat
  amount : Nat
  tip : Nat
  cap : Nat
  deriving DecidableEq

structure Account where
  network : Nat
  address : Nat
  nonce : Nat
  balance : Nat
  baseFee : Nat

def Request.transaction (r : Request) : Tx.Unsigned :=
  { kind := 2, chainId := some chainId, nonce := r.nonce, maxPriorityFeePerGas := r.tip,
    maxFeePerGas := r.cap, gasLimit := 21000, to := some r.recipient, value := r.amount,
    data := #[], accessList := [], maxFeePerBlobGas := 0, blobVersionedHashes := [],
    authorizationList := [] }

def Request.maxDebit (r : Request) : Nat := r.amount + 21000 * r.cap

def valid (r : Request) : Bool :=
  r.network == chainId && r.sender > 0 && r.sender < 2^160 &&
  r.recipient > 0 && r.recipient != r.sender && r.amount > 0 &&
  r.cap > 0 && (Tx.validate r.transaction).isNone

/-- Recheck the actual input to the signer against the whole approved request.
A missing approval (including cancellation) fails closed. -/
def approve (a : Account) (r : Request) (consent : Option Request) : Option Tx.Unsigned :=
  if consent = some r ∧ a.network = chainId ∧ r.network = chainId ∧
      a.address = r.sender ∧ a.nonce = r.nonce ∧ r.maxDebit ≤ a.balance ∧
      a.balance < 2^256 ∧ a.baseFee ≤ r.cap ∧ valid r = true then
    some r.transaction
  else none

theorem approve_sound {a : Account} {r : Request} {consent : Option Request} {tx : Tx.Unsigned}
    (h : approve a r consent = some tx) :
    consent = some r ∧ a.network = chainId ∧ r.network = chainId ∧
    a.address = r.sender ∧ a.nonce = r.nonce ∧ r.maxDebit ≤ a.balance ∧ tx = r.transaction := by
  unfold approve at h
  split at h
  · rename_i ok
    exact ⟨ok.1, ok.2.1, ok.2.2.1, ok.2.2.2.1, ok.2.2.2.2.1,
      ok.2.2.2.2.2.1, (Option.some.inj h).symm⟩
  · contradiction

theorem cancelled (a : Account) (r : Request) : approve a r none = none := by
  simp [approve]

/-- Verify the exact transfer and return the locally computed hash. No receipt,
inclusion, account state or finality claim. Bound before decoding (even with
all fields at maximum width a plain type-2 transfer fits in 256 bytes). -/
def checkRaw (k : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (r : Request) (raw : ByteArray) : Option ByteArray := do
  guard (raw.size ≤ 256 && raw.data[0]? == some 2 && valid r)
  let d ← (SignedTransaction.decode raw.data).toOption
  let (tx, sig, payload) := TxDecode.ofDecoded d
  guard (tx == r.transaction && payload == (Tx.signingPayload tx).data &&
    raw.data == (Tx.signedRaw tx sig).data)
  let sender ← (SignedTransaction.recover k c d).toOption
  guard (sender == r.sender)
  return Secp.keccak256 raw

#print axioms approve_sound
#print axioms cancelled
end EthereumWallet.Sepolia

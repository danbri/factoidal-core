import EthereumWallet.SepoliaRpc

/-! #1722. Check a receipt against a signed transfer and pinned RPC observations.
No root, chain selection or finality is inferred from these observations. -/
namespace EthereumWallet.Sepolia
open EVMCleanroom

/-- Two account observations at one block hash. The transport must obtain both
at this hash, never at a moving tag such as latest. -/
structure Snapshot where
  network : Nat
  number : Nat
  hash : ByteArray
  sender : Nat
  recipient : Nat
  senderNonce : Nat
  senderBalance : Nat
  recipientBalance : Nat

structure Pinned where
  parent : Snapshot
  block : Snapshot
  parentHash : ByteArray
  baseFee : Nat

def Snapshot.matches (s : Snapshot) (r : Request) : Bool :=
  s.network == chainId && s.hash.size == 32 && s.number < 2^64 &&
  s.sender == r.sender && s.recipient == r.recipient &&
  s.senderBalance < 2^256 && s.recipientBalance < 2^256 && s.senderNonce < 2^64

def Pinned.matches (p : Pinned) (r : Request) : Bool :=
  p.parent.matches r && p.block.matches r && p.parentHash.data == p.parent.hash.data &&
  p.block.hash.data != p.parent.hash.data && p.block.number == p.parent.number + 1 &&
  p.baseFee ≤ r.cap

/-- Only attribute the entire delta when both balances and the sender nonce
match an isolated transfer. An unrelated credit can make this inconclusive. -/
def isolated (p : Pinned) (r : Request) (fee : Nat) (success : Bool) : Bool :=
  let sent := if success then r.amount else 0
  decide (p.parent.senderNonce = r.nonce ∧ p.block.senderNonce = r.nonce + 1 ∧
    r.maxDebit ≤ p.parent.senderBalance ∧
    p.parent.senderBalance = p.block.senderBalance + sent + fee ∧
    p.block.recipientBalance = p.parent.recipientBalance + sent)

/-- Observed change minus the expected transfer effect, in signed wei.
A failed transfer still costs the fee. Offsetting activity can net to zero. -/
def residuals (p : Pinned) (r : Request) (fee : Nat) (success : Bool) : Int × Int :=
  let sent : Nat := if success then r.amount else 0
  ((p.block.senderBalance : Int) - p.parent.senderBalance + sent + fee,
   (p.block.recipientBalance : Int) - p.parent.recipientBalance - sent)

theorem isolated_iff (p : Pinned) (r : Request) (fee : Nat) (success : Bool) :
    isolated p r fee success = true ↔
      p.parent.senderNonce = r.nonce ∧ p.block.senderNonce = r.nonce + 1 ∧
      r.maxDebit ≤ p.parent.senderBalance ∧ residuals p r fee success = (0, 0) := by
  simp only [isolated, decide_eq_true_eq, residuals, Prod.mk.injEq]
  omega

theorem isolated_conserves (p : Pinned) (r : Request) (fee : Nat) (success : Bool)
    (h : isolated p r fee success = true) :
    p.parent.senderBalance + p.parent.recipientBalance =
      p.block.senderBalance + p.block.recipientBalance + fee := by
  unfold isolated at h
  dsimp only at h
  have eqs := of_decide_eq_true h
  obtain ⟨_, _, _, debit, credit⟩ := eqs
  rw [debit, credit]
  ac_rfl

/-- Canonical RPC quantities, bounded to 256 bits. DATA uses fixed widths instead. -/
def quantity (j : Eip712.Json) (key : String) : Option Nat := do
  let some (.str s) := j.get? key | none
  guard (s.utf8ByteSize ≤ 66 && s.startsWith "0x" && s.utf8ByteSize > 2)
  let digits := (s.drop 2).toString
  guard (digits == "0" || !digits.startsWith "0")
  let even := if digits.length % 2 == 1 then "0" ++ digits else digits
  return Secp.bytesToNat (← Precompiles.ofHex? even)

def fixedData (j : Eip712.Json) (key : String) (width : Nat) : Option ByteArray := do
  let some (.str s) := j.get? key | none
  guard (s.startsWith "0x" && s.utf8ByteSize == 2 + 2 * width)
  Precompiles.ofHex? (s.drop 2).toString

inductive Observation where
  /-- A null receipt alone cannot distinguish pending, replaced and unknown. -/
  | noReceipt
  | included (success : Bool) (fee : Nat) (balancesAgree : Bool)
  deriving DecidableEq, Repr

def price (p : Pinned) (r : Request) : Nat :=
  TxAccounting.effectivePrice {
    zeros := 0, nonzeros := 0, accessAddresses := 0, accessKeys := 0,
    gasLimit := r.transaction.gasLimit, gasPriceCap := r.cap, priorityCap := r.tip,
    baseFee := p.baseFee, senderBalance := p.parent.senderBalance,
    senderNonce := r.nonce, executionUsed := 0, feeMarket := true }

/-- Check a narrow projection of an ordinary type-2 receipt. Other receipt
fields (including logs) and the block data are not authenticated here. -/
def checkReceipt (r : Request) (hash : ByteArray) (p : Pinned)
    (id : UInt64) (body : String) : Option Observation := do
  guard (hash.size == 32 && valid r)
  let j ← rpcResult 8192 id body
  if let .null := j then return .noReceipt
  guard (p.matches r)
  guard ((← fixedData j "transactionHash" 32).data == hash.data)
  guard ((← fixedData j "blockHash" 32).data == p.block.hash.data)
  guard ((← quantity j "blockNumber") == p.block.number)
  guard (Secp.bytesToNat (← fixedData j "from" 20) == r.sender)
  guard (Secp.bytesToNat (← fixedData j "to" 20) == r.recipient)
  guard ((← quantity j "type") == 2)
  let status ← quantity j "status"
  guard (status ≤ 1)
  let gas ← quantity j "gasUsed"
  let paid ← quantity j "effectiveGasPrice"
  guard (gas == r.transaction.gasLimit && paid == price p r)
  let fee := gas * paid
  return .included (status == 1) fee (isolated p r fee (status == 1))

structure Reply where
  id : UInt64
  body : String

/-- Correlate both replies with the same locally hashed signed envelope. -/
def observe (k : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (r : Request) (hash : ByteArray) (p : Pinned) (raw receipt : Reply) :
    Option Observation := do
  guard (raw.id != receipt.id)
  let _ ← readTransfer k c r raw.id hash raw.body
  checkReceipt r hash p receipt.id receipt.body

#print axioms isolated_conserves
#print axioms isolated_iff
end EthereumWallet.Sepolia

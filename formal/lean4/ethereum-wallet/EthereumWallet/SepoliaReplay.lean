import EthereumWallet.SepoliaReceipt

/-! #1722. Read-only transaction evidence. The host sees JSON-RPC requests
and returns response bytes. No endpoint, key access or submission here.
All observations are conditional on the provider's answers. -/
namespace EthereumWallet.Sepolia.Replay
open EVMCleanroom EVMCleanroom.Precompiles

def dataHex (b : ByteArray) : String := "0x" ++ toHex b
def addressHex (a : Nat) : String := dataHex (natToBE 20 a)

inductive Field where
  | balance | nonce | code
  deriving DecidableEq

def Field.method : Field → String
  | .balance => "eth_getBalance"
  | .nonce => "eth_getTransactionCount"
  | .code => "eth_getCode"

inductive Query where
  | chain
  | latest
  | pendingNonce (address : Nat)
  | raw (hash : ByteArray)
  | transaction (hash : ByteArray)
  | numbered (height : Option Nat)
  | receipt (hash : ByteArray)
  | block (hash : ByteArray)
  | proof (address : Nat) (hash : ByteArray)
  | account (field : Field) (address : Nat) (hash : ByteArray)

def Query.method : Query → String
  | .chain => "eth_chainId"
  | .raw _ => "eth_getRawTransactionByHash"
  | .transaction _ => "eth_getTransactionByHash"
  | .latest | .numbered _ => "eth_getBlockByNumber"
  | .pendingNonce _ => "eth_getTransactionCount"
  | .receipt _ => "eth_getTransactionReceipt"
  | .block _ => "eth_getBlockByHash"
  | .proof _ _ => "eth_getProof"
  | .account f _ _ => f.method

def Query.limit : Query → Nat
  | .proof _ _ => 131072
  | .block _ | .latest | .numbered _ => 262144
  | .receipt _ | .transaction _ => 8192
  | .raw _ => 2048
  | _ => 512

def Query.params : Query → String
  | .chain => "[]"
  | .latest => "[\"latest\",false]"
  | .pendingNonce a => "[\"" ++ addressHex a ++ "\",\"pending\"]"
  | .numbered none => "[\"finalized\",false]"
  | .numbered (some n) =>
    let digits := (toHex (Tx.minimalBE n)).dropWhile (· == '0')
    "[\"0x" ++ (if digits.isEmpty then "0" else digits.toString) ++ "\",false]"
  | .raw h | .transaction h | .receipt h => "[\"" ++ dataHex h ++ "\"]"
  | .block h => "[\"" ++ dataHex h ++ "\",false]"
  | .proof a h =>
    "[\"" ++ addressHex a ++ "\",[],{\"blockHash\":\"" ++ dataHex h ++ "\",\"requireCanonical\":true}]"
  | .account _ a h =>
    "[\"" ++ addressHex a ++ "\",{\"blockHash\":\"" ++ dataHex h ++ "\",\"requireCanonical\":true}]"

def Query.encode (q : Query) (id : UInt64) : String :=
  "{\"jsonrpc\":\"2.0\",\"id\":" ++ toString id ++ ",\"method\":\"" ++ q.method ++
    "\",\"params\":" ++ q.params ++ "}"

/-- Every account request names its precise block and asks the RPC provider
to reject noncanonical blocks. This does not prove the provider complies. -/
theorem account_params (f : Field) (a : Nat) (h : ByteArray) :
    (Query.account f a h).params =
    "[\"" ++ addressHex a ++ "\",{\"blockHash\":\"" ++ dataHex h ++ "\",\"requireCanonical\":true}]" := by
  rfl

structure Expected where
  hash : ByteArray
  sender : Nat
  recipient : Nat
  amount : Nat

def parseExpected (hash sender recipient amount : String) : Option Expected := do
  guard (amount.utf8ByteSize ≤ 78 && amount.all Char.isDigit)
  let value ← amount.toNat?
  guard (value > 0 && value < 2^256)
  let field (s : String) (width : Nat) := fixedData (.obj [("x", .str s)]) "x" width
  let h ← field hash 32
  let a := Secp.bytesToNat (← field sender 20)
  let b := Secp.bytesToNat (← field recipient 20)
  guard (a > 0 && b > 0 && a != b)
  return ⟨h, a, b, value⟩

/-- Take nonce and fee caps from the signed bytes. The expected participants,
amount and hash come from the caller independently of the provider. -/
def transferBytes (k : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (e : Expected) (bytes : ByteArray) : Option Request := do
  let d ← (SignedTransaction.decode bytes.data).toOption
  let r : Request := ⟨chainId, e.sender, e.recipient, d.nonce, e.amount, d.priorityFeeCap, d.gasPriceCap, d.gasLimit⟩
  let actual ← checkRaw k c r bytes
  guard (actual.data == e.hash.data)
  return r

def transfer (k : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (e : Expected) (reply : Reply) : Option Request := do
  transferBytes k c e (← rawResult reply.id reply.body)

structure Block where
  hash : ByteArray
  parent : ByteArray
  height : Nat
  baseFee : Nat

def readBlock (expected : ByteArray) (j : Eip712.Json) : Option Block := do
  let hash ← fixedData j "hash" 32
  guard (hash.data == expected.data)
  let parent ← fixedData j "parentHash" 32
  let height ← quantity j "number"
  let base ← quantity j "baseFeePerGas"
  guard (height < 2^64)
  return ⟨hash, parent, height, base⟩

def transactionHash (item : Eip712.Json) : Option ByteArray :=
  fixedData (.obj [("hash", item)]) "hash" 32

/-- Validate the complete hash list, including unrelated entries. Repeated
occurrences of the expected hash are inconsistent with a single inclusion. -/
def uniqueIndex (hashes : List Eip712.Json) (index : Nat) (hash : ByteArray) : Bool :=
  let isTarget := fun item => (transactionHash item).map ByteArray.data == some hash.data
  decide ((hashes[index]?.bind transactionHash).map ByteArray.data = some hash.data ∧
    hashes.countP isTarget = 1 ∧ hashes.all (fun item => (transactionHash item).isSome) = true)

def atIndex (block : Eip712.Json) (index : Nat) (hash : ByteArray) : Bool :=
  match block.get? "transactions" with
  | some (.arr hashes) => uniqueIndex hashes index hash
  | _ => false

theorem uniqueIndex_member {hashes index hash} (h : uniqueIndex hashes index hash = true) :
    ∃ item, hashes[index]? = some item ∧ (transactionHash item).map ByteArray.data = some hash.data := by
  unfold uniqueIndex at h
  have atSlot := (of_decide_eq_true h).1
  cases hi : hashes[index]? with
  | none => simp [hi] at atSlot
  | some item => exact ⟨item, rfl, by simpa [hi] using atSlot⟩

/-- Only accept the exact parent of the receipt block at the preceding
height. The hash is an RPC observation, not a reconstructed header hash. -/
def adjacent (parent child : Block) : Bool :=
  decide (parent.hash.data = child.parent.data ∧ parent.height + 1 = child.height ∧
    parent.hash.data ≠ child.hash.data)

theorem adjacent_pins {parent child : Block} (h : adjacent parent child = true) :
    parent.hash.data = child.parent.data ∧ parent.height + 1 = child.height ∧
    parent.hash.data ≠ child.hash.data := of_decide_eq_true h

def scalar (j : Eip712.Json) : Option Nat := quantity (.obj [("v", j)]) "v"

#print axioms uniqueIndex_member
#print axioms account_params
#print axioms adjacent_pins
end EthereumWallet.Sepolia.Replay

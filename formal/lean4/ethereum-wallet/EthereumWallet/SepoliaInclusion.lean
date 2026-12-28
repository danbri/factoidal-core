import EthereumWallet.SepoliaProof

/-! Offline inclusion checks for #1722. Ordered trie keys are the RLP
encoding of the index, without secure-trie hashing. Only accept inclusion.
The supplied roots themselves still need independent authentication. -/
namespace EthereumWallet.Sepolia.Replay
open EVMCleanroom

abbrev Nodes := Array (Array UInt8)

def orderedKey (index : Nat) : Array Nat := MPT.nibbles (Tx.rlpNat index).data

def orderedLookup (k : Keccak.Acceptance) (root : ByteArray) (index : Nat) (nodes : Nodes) :
    Option (Array UInt8) :=
  if root.size != 32 || index ≥ 2^64 || nodes.size > MPT.maxProofNodes ||
      nodes.any (fun n => n.size > MPT.maxNodeBytes) then none
  else
    match MPT.walk k (MPT.indexProof k nodes) MPT.maxSteps (.hash root.data true) (orderedKey index) with
    | .error _ => none
    | .ok out => out.val

theorem orderedLookup_path {k root index nodes value}
    (h : orderedLookup k root index nodes = some value) :
    MPT.Path k (.hash root.data true) (orderedKey index) (some value) := by
  unfold orderedLookup at h
  split at h
  · contradiction
  split at h
  · contradiction
  · rename_i out _
    rw [← h]
    exact out.property

def includedPair (k : Keccak.Acceptance) (txRoot receiptRoot : ByteArray) (index : Nat)
    (txNodes receiptNodes : Nodes) (raw encoded : ByteArray) : Bool :=
  decide (orderedLookup k txRoot index txNodes = some raw.data ∧
          orderedLookup k receiptRoot index receiptNodes = some encoded.data)

theorem includedPair_paths {k txRoot receiptRoot index txNodes receiptNodes raw encoded}
    (h : includedPair k txRoot receiptRoot index txNodes receiptNodes raw encoded = true) :
    MPT.Path k (.hash txRoot.data true) (orderedKey index) (some raw.data) ∧
    MPT.Path k (.hash receiptRoot.data true) (orderedKey index) (some encoded.data) := by
  unfold includedPair at h
  obtain ⟨tx, receipt⟩ := of_decide_eq_true h
  exact ⟨orderedLookup_path tx, orderedLookup_path receipt⟩

/-- For a preceding receipt we need only its cumulative gas counter. Accept
legacy or types 1–4. Payloads need canonical RLP and a post-Byzantium
receipt shape. Log contents and the bloom relation are outside this check. -/
def priorGas (raw : Array UInt8) : Option Nat := do
  let tag ← raw[0]?
  guard (tag ≥ 192 || (tag ≥ 1 && tag ≤ 4))
  let payload := if tag ≥ 192 then raw else raw.extract 1 raw.size
  let item ← (CanonicalRLP.decode payload).toOption
  let fields ← (CanonicalRLP.children item).toOption
  let [status, gas, bloom, logs] := fields.toList | none
  guard ((← (CanonicalRLP.scalar status 1).toOption) ≤ 1)
  guard (!bloom.isList && bloom.payload.size == 256 && logs.isList)
  let n ← (CanonicalRLP.scalar gas 8).toOption
  guard (n > 0)
  return n

/-- Plain type-2 transfers with no logs. Gas used is derived by differencing
two committed cumulative gas counters, with zero before index zero. -/
def simpleReceipt (success : Bool) (cumulative : Nat) : ByteArray :=
  ByteArray.mk #[2] ++ Tx.rlpList (Tx.rlpNat (if success then 1 else 0) ++
    Tx.rlpNat cumulative ++ Tx.rlpFixed 256 0 ++ Tx.rlpList .empty)

/-- The emitter and three topics each contribute three bits. The
low-order bit of the integer is the low bit of the final wire byte. -/
private def bloomBits (k : Keccak.Acceptance) (field : ByteArray) : Nat := Id.run do
  let bytes := MPT.hashBytes k field.data
  let mut bits := 0
  for i in [0, 2, 4] do
    let word := (bytes[i]?.getD 0).toNat * 256 + (bytes[i+1]?.getD 0).toNat
    bits := bits ||| (1 <<< (word % 2048))
  return bits

def logMatches (k : Keccak.Acceptance) (r : Request)
    (emitter event sender recipient amount : ByteArray) : Bool :=
  decide (Secp.bytesToNat emitter = 0xfffffffffffffffffffffffffffffffffffffffe ∧
    event.data = MPT.hashBytes k "Transfer(address,address,uint256)".toUTF8.data ∧
    Secp.bytesToNat sender = r.sender ∧ Secp.bytesToNat recipient = r.recipient ∧
    Secp.bytesToNat amount = r.amount)

theorem logMatches_transfer {k r emitter event sender recipient amount}
    (h : logMatches k r emitter event sender recipient amount = true) :
    Secp.bytesToNat sender = r.sender ∧ Secp.bytesToNat recipient = r.recipient ∧
    Secp.bytesToNat amount = r.amount := by
  unfold logMatches at h
  exact (of_decide_eq_true h).2.2

#print axioms logMatches_transfer

/-- EIP-7708. This profile has two distinct EOAs, no code and one
positive transfer. Bind the log fields to the checked signed request. -/
def transferLog (k : Keccak.Acceptance) (block receipt : Eip712.Json) (r : Request) :
    Option (ByteArray × ByteArray) := do
  guard (r.amount > 0 && r.sender != r.recipient)
  let some (.arr [entry]) := receipt.get? "logs" | none
  if let some flag := entry.get? "removed" then
    let .bool false := flag | none
  let emitter ← fixedData entry "address" 20
  let some (.arr [a, b, c]) := entry.get? "topics" | none
  let topic := fun j => fixedData (.obj [("topic", j)]) "topic" 32
  let event ← topic a
  let sender ← topic b
  let recipient ← topic c
  let amount ← fixedData entry "data" 32
  guard (logMatches k r emitter event sender recipient amount)
  let bits := bloomBits k emitter ||| bloomBits k event ||| bloomBits k sender ||| bloomBits k recipient
  let bloom ← fixedData receipt "logsBloom" 256
  guard (Secp.bytesToNat bloom == bits &&
    (Secp.bytesToNat (← fixedData block "logsBloom" 256) &&& bits) == bits)
  let topics := Tx.rlpList (Tx.rlpBytes event ++ Tx.rlpBytes sender ++ Tx.rlpBytes recipient)
  let entryRlp := Tx.rlpList (Tx.rlpBytes emitter ++ topics ++ Tx.rlpBytes amount)
  return (bloom, Tx.rlpList entryRlp)

def receiptBytes (k : Keccak.Acceptance) (block receipt : Eip712.Json) (r : Request)
    (success : Bool) (cumulative : Nat) : Option ByteArray := do
  if success && (block.get? "blockAccessListHash").isSome then
    let (bloom, logs) ← transferLog k block receipt r
    return ByteArray.mk #[2] ++ Tx.rlpList (Tx.rlpNat 1 ++ Tx.rlpNat cumulative ++
      Tx.rlpBytes bloom ++ logs)
  let some (.arr []) := receipt.get? "logs" | none
  guard ((← fixedData receipt "logsBloom" 256).data == Array.replicate 256 0)
  return simpleReceipt success cumulative


structure Inclusion where
  txRoot : ByteArray
  receiptRoot : ByteArray
  previous : Nat
  cumulative : Nat

def checkInclusion (k : Keccak.Acceptance) (block receipt packet : Eip712.Json)
    (r : Request) (raw : ByteArray) (index : Nat) (success : Bool) : Option Inclusion := do
  let txRoot ← fixedData block "transactionsRoot" 32
  let receiptRoot ← fixedData block "receiptsRoot" 32
  let cumulative ← quantity receipt "cumulativeGasUsed"
  guard (cumulative < 2^64)
  let txNodes ← proofNodes packet "transactionProof"
  let receiptNodes ← proofNodes packet "receiptProof"
  guard (includedPair k txRoot receiptRoot index txNodes receiptNodes raw
    (← receiptBytes k block receipt r success cumulative))
  let prevNodes ← proofNodes packet "previousProof"
  let previous ← if index == 0 then do
      guard prevNodes.isEmpty
      pure 0
    else do
      priorGas (← orderedLookup k receiptRoot (index-1) prevNodes)
  guard (previous + (← quantity receipt "gasUsed") == cumulative)
  return ⟨txRoot, receiptRoot, previous, cumulative⟩

#print axioms orderedLookup_path
#print axioms includedPair_paths
end EthereumWallet.Sepolia.Replay

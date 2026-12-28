import EthereumWallet.SepoliaInclusion

/-! Offline raw execution block transport for #1722. Raw block extraction and
paired header reconstruction. No consensus or fork validation. -/
namespace EthereumWallet.Sepolia.Replay.RawBlock
open EVMCleanroom

/-- Read a bounded list of direct children without recursively allocating
the block. CanonicalRLP.readHeader enforces item boundaries. -/
private def members (raw : Array UInt8) (list : CanonicalRLP.Header)
    (limit : Nat) : Option (Array (Nat × CanonicalRLP.Header)) := do
  guard list.isList
  let mut pos := list.payloadStart
  let mut out := #[]
  for _ in [0:limit] do
    if pos == list.stop then break
    let item ← (CanonicalRLP.readHeader raw pos list.stop).toOption
    out := out.push (pos, item)
    pos := item.stop
  guard (pos == list.stop)
  return out

/-- A legacy transaction retains its list prefix. A typed envelope loses
only the outer RLP string wrapper. The trie reader checks the target. -/
def extract (raw : ByteArray) (count : Nat) : Option (ByteArray × Array ByteArray) := do
  guard (raw.size ≤ 4194304 && count > 0 && count ≤ 4096)
  let block ← (CanonicalRLP.readHeader raw.data 0 raw.size).toOption
  guard (block.stop == raw.size)
  let [⟨start, header⟩, (_, txs), (_, uncles), (_, withdrawals)] :=
    (← members raw.data block 4).toList | none
  guard (header.isList && header.stop - start ≤ 4096 && uncles.isList &&
    uncles.payloadStart == uncles.stop && withdrawals.isList)
  let items ← members raw.data txs count
  guard (items.size == count)
  let mut values := #[]
  for (pos, item) in items do
    let beginAt := if item.isList then pos else item.payloadStart
    guard (item.stop - beginAt ≤ 262144)
    if !item.isList then
      let tag ← raw.data[beginAt]?
      guard (beginAt + 1 < item.stop && tag > 0 && tag < 128)
    values := values.push (raw.extract beginAt item.stop)
  return (raw.extract start header.stop, values)

def bound (k : Keccak.Acceptance) (raw : ByteArray) (block : Eip712.Json)
    (inc : Inclusion) (fields : Array CanonicalRLP.Item) : Bool :=
  decide (fixedData block "hash" 32 = some ⟨MPT.hashBytes k raw.data⟩ ∧
    (fields[4]?.map (·.payload)) = some inc.txRoot.data ∧
    (fields[5]?.map (·.payload)) = some inc.receiptRoot.data ∧
    (fields[3]?.map (·.payload)) = (fixedData block "stateRoot" 32).map ByteArray.data)

def decodeFields (raw : ByteArray) : Option (Array CanonicalRLP.Item) := do
  (CanonicalRLP.children (← (CanonicalRLP.decode raw.data).toOption)).toOption

def admit (k : Keccak.Acceptance) (raw : ByteArray) (block : Eip712.Json)
    (inc : Inclusion) : Option (Array CanonicalRLP.Item) :=
  match decodeFields raw with
  | none => none
  | some fields => if bound k raw block inc fields then some fields else none

theorem bound_commitments {k raw block inc fields}
    (h : admit k raw block inc = some fields) :
    decodeFields raw = some fields ∧
    fixedData block "hash" 32 = some ⟨MPT.hashBytes k raw.data⟩ ∧
    (fields[4]?.map (·.payload)) = some inc.txRoot.data ∧
    (fields[5]?.map (·.payload)) = some inc.receiptRoot.data ∧
    (fields[3]?.map (·.payload)) = (fixedData block "stateRoot" 32).map ByteArray.data := by
  unfold admit at h
  split at h
  · contradiction
  · rename_i decoded hdecoded
    split at h
    · rename_i hb
      cases Option.some.inj h
      exact ⟨hdecoded, of_decide_eq_true hb⟩
    · contradiction

private def bytesField (j : Eip712.Json) (key : String) (width : Nat) : Option ByteArray :=
  Tx.rlpBytes <$> fixedData j key width

private def scalarField (j : Eip712.Json) (key : String) (width := 8) : Option ByteArray := do
  let n ← quantity j key
  guard (n < 2^(8*width))
  return Tx.rlpNat n

/-- Execution header field order for Cancun, Prague and Amsterdam. Preserve fixed
width DATA, including leading zeroes. Quantities use minimal RLP. A
different layout must match the supplied hash or fail closed. -/
def reconstruct (j : Eip712.Json) : Option ByteArray := do
  let some (.str extra) := j.get? "extraData" | none
  guard (extra.utf8ByteSize ≥ 2 && extra.utf8ByteSize ≤ 66 && extra.utf8ByteSize % 2 == 0)
  let tail ← match j.get? "requestsHash", j.get? "blockAccessListHash", j.get? "slotNumber" with
    | none, none, none => pure ByteArray.empty
    | some _, none, none => bytesField j "requestsHash" 32
    | some _, some _, some _ => do
      pure (Tx.concat [← bytesField j "requestsHash" 32,
        ← bytesField j "blockAccessListHash" 32, ← scalarField j "slotNumber" 8])
    | _, _, _ => none
  return Tx.rlpList (Tx.concat [
    ← bytesField j "parentHash" 32, ← bytesField j "sha3Uncles" 32,
    ← bytesField j "miner" 20, ← bytesField j "stateRoot" 32,
    ← bytesField j "transactionsRoot" 32, ← bytesField j "receiptsRoot" 32,
    ← bytesField j "logsBloom" 256, ← scalarField j "difficulty" 32,
    ← scalarField j "number", ← scalarField j "gasLimit", ← scalarField j "gasUsed",
    ← scalarField j "timestamp", ← bytesField j "extraData" ((extra.utf8ByteSize-2)/2),
    ← bytesField j "mixHash" 32, ← bytesField j "nonce" 8,
    ← scalarField j "baseFeePerGas" 32, ← bytesField j "withdrawalsRoot" 32,
    ← scalarField j "blobGasUsed", ← scalarField j "excessBlobGas",
    ← bytesField j "parentBeaconBlockRoot" 32, tail])

/-- Older raw captures omit some RPC fields. For a 23-field header,
require an exact match with the entire reconstructed header. -/
def layoutMatches (count : Nat) (block : Eip712.Json) (raw : ByteArray) : Bool :=
  if count == 23 then
    decide (reconstruct block = some raw ∧ (block.get? "blockAccessListHash").isSome = true ∧
      (block.get? "slotNumber").isSome = true)
  else
    (count == 20 || count == 21) && (block.get? "blockAccessListHash").isNone &&
      (block.get? "slotNumber").isNone

theorem extended_layout {block raw} (h : layoutMatches 23 block raw = true) :
    reconstruct block = some raw ∧ (block.get? "blockAccessListHash").isSome = true ∧
      (block.get? "slotNumber").isSome = true := by
  unfold layoutMatches at h
  simp only [beq_self_eq_true, if_true] at h
  exact of_decide_eq_true h

#print axioms extended_layout

/-- Bind the child commitments and the RPC fields used by the transfer
to the same supplied hash. The hash itself remains an RPC observation. -/
def check (k : Keccak.Acceptance) (block : Eip712.Json) (inc : Inclusion)
    (hex : String) : Option Unit := do
  guard (hex.startsWith "0x" && hex.utf8ByteSize ≤ 8194 && hex.utf8ByteSize % 2 == 0)
  let raw ← Precompiles.ofHex? (hex.drop 2).toString
  let fields ← admit k raw block inc
  guard (fields.all (!·.isList))
  guard (layoutMatches fields.size block raw)
  for (i, key, width) in [(0, "parentHash", 32), (2, "miner", 20), (3, "stateRoot", 32),
      (6, "logsBloom", 256), (13, "mixHash", 32)] do
    guard ((← fields[i]?).payload == (← fixedData block key width).data)
  for (i, key, width) in [(8, "number", 8), (9, "gasLimit", 8), (10, "gasUsed", 8),
      (11, "timestamp", 8), (15, "baseFeePerGas", 32)] do
    guard ((← (CanonicalRLP.scalar (← fields[i]?) width).toOption) == (← quantity block key))
  guard (inc.cumulative ≤ (← quantity block "gasUsed"))

def digest (k : Keccak.Acceptance) (raw : ByteArray) : ByteArray :=
  ⟨MPT.hashBytes k raw.data⟩

def matchesHash (k : Keccak.Acceptance) (j : Eip712.Json) : Bool :=
  match reconstruct j with
  | some raw => decide (fixedData j "hash" 32 = some (digest k raw))
  | none => false

def linkedHeaders (k : Keccak.Acceptance) (p c : Eip712.Json) : Bool :=
  match reconstruct p, reconstruct c with
  | some a, some b =>
    let parent := digest k a
    decide (fixedData p "hash" 32 = some parent ∧
      fixedData c "parentHash" 32 = some parent ∧
      fixedData c "hash" 32 = some (digest k b))
  | _, _ => false

theorem linked_headers {k p c} (h : linkedHeaders k p c = true) :
    ∃ a b, reconstruct p = some a ∧ reconstruct c = some b ∧
      fixedData p "hash" 32 = some (digest k a) ∧
      fixedData c "parentHash" 32 = some (digest k a) ∧
      fixedData c "hash" 32 = some (digest k b) := by
  unfold linkedHeaders at h
  split at h
  · rename_i a b ha hb
    exact ⟨a, b, ha, hb, of_decide_eq_true h⟩
  · contradiction

#print axioms linked_headers
#print axioms bound_commitments
end EthereumWallet.Sepolia.Replay.RawBlock

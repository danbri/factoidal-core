import EthereumWallet.SepoliaInclusion

/-! Offline raw execution block transport for #1722. Only the inclusion
header and transaction list are used. No consensus or fork validation. -/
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

/-- Bind the child commitments and the RPC fields used by the transfer
to the same supplied hash. The hash itself remains an RPC observation. -/
def check (k : Keccak.Acceptance) (block : Eip712.Json) (inc : Inclusion)
    (hex : String) : Option Unit := do
  guard (hex.startsWith "0x" && hex.utf8ByteSize ≤ 8194 && hex.utf8ByteSize % 2 == 0)
  let raw ← Precompiles.ofHex? (hex.drop 2).toString
  let fields ← admit k raw block inc
  guard ((fields.size == 20 || fields.size == 21) && fields.all (!·.isList))
  for (i, key, width) in [(0, "parentHash", 32), (2, "miner", 20), (3, "stateRoot", 32),
      (6, "logsBloom", 256), (13, "mixHash", 32)] do
    guard ((← fields[i]?).payload == (← fixedData block key width).data)
  for (i, key, width) in [(8, "number", 8), (9, "gasLimit", 8), (10, "gasUsed", 8),
      (11, "timestamp", 8), (15, "baseFeePerGas", 32)] do
    guard ((← (CanonicalRLP.scalar (← fields[i]?) width).toOption) == (← quantity block key))
  guard (inc.cumulative ≤ (← quantity block "gasUsed"))

#print axioms bound_commitments
end EthereumWallet.Sepolia.Replay.RawBlock

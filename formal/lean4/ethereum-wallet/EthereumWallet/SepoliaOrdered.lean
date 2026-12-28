import EthereumWallet.SepoliaInclusion

/-! Construct ordered trie paths from complete public block exports.
The existing proof reader independently checks the result against both
supplied roots. No network, signing, or external trie library. -/
namespace EthereumWallet.Sepolia.Replay.Ordered
open EVMCleanroom

private def compact (leaf : Bool) (digits : Array Nat) : ByteArray := Id.run do
  let flag := if leaf then 32 else 0
  let odd := digits.size % 2
  let first := if odd == 1 then 16 + digits[0]?.getD 0 else 0
  let mut buf := ByteArray.empty.push (flag + first).toUInt8
  for i in [0:digits.size / 2] do
    let j := odd + i * 2
    buf := buf.push (16 * digits[j]?.getD 0 + digits[j+1]?.getD 0).toUInt8
  return Tx.rlpBytes buf

private def refBytes (k : Keccak.Acceptance) (node : ByteArray) : ByteArray :=
  if node.size < 32 then node else Tx.rlpBytes ⟨MPT.hashBytes k node.data⟩

/-- Defer encoding a unary path until its parent branch is known. A leaf
stores a raw value. A fork stores the complete encoded branch. -/
private structure Tree where
  key : Array Nat
  leaf : Bool
  bytes : ByteArray
  target : Option (List ByteArray)
  previous : Option (List ByteArray)

private def wrap (t : Tree) (node : ByteArray) : Tree :=
  { t with bytes := node, target := t.target.map (node :: ·), previous := t.previous.map (node :: ·) }

private def finish (k : Keccak.Acceptance) (start : Nat) (t : Tree) : Tree :=
  let path := t.key.extract start t.key.size
  if t.leaf then wrap t (Tx.rlpList (compact true path ++ Tx.rlpBytes t.bytes))
  else if path.isEmpty then t
  else wrap t (Tx.rlpList (compact false path ++ refBytes k t.bytes))

private def fork (k : Keccak.Acceptance) (depth : Nat) (group : Array Tree) : Option Tree := do
  let first ← group[0]?
  if group.size == 1 then return first
  let mut slots := Array.replicate 17 (Tx.rlpBytes .empty)
  let mut target := none
  let mut previous := none
  for t in group do
    let digit ← t.key[depth]?
    guard (digit < 16 && slots[digit]? == some (Tx.rlpBytes .empty))
    let child := finish k (depth+1) t
    slots := slots.set! digit (refBytes k child.bytes)
    target := target <|> child.target
    previous := previous <|> child.previous
  let node := Tx.rlpList (Tx.concat slots.toList)
  return wrap ⟨first.key.extract 0 depth, false, node, target, previous⟩ node

/-- RLP indices below 4096 occupy at most six nibbles, in lexicographic
order 1..127, 0, 128..4095. They are prefix-free. Collapse adjacent
siblings bottom up, keeping only the two requested paths. -/
private def build (k : Keccak.Acceptance) (values : Array ByteArray) (index : Nat)
    (prior : Bool) : Option Tree := do
  guard (index < values.size && values.size ≤ 4096)
  let zeroSlot := min 127 (values.size-1)
  let mut level := #[]
  for j in [0:values.size] do
    let i := if j < zeroSlot then j+1 else if j == zeroSlot then 0 else j
    let value ← values[i]?
    guard (!value.isEmpty)
    let t : Tree := ⟨orderedKey i, true, value,
      if i == index then some [] else none,
      if prior && i+1 == index then some [] else none⟩
    level := level.push t
  for step in [0:6] do
    let depth := 5-step
    let mut next := #[]
    let mut group := #[]
    let mut key := #[]
    for t in level do
      let head := t.key.extract 0 depth
      if !group.isEmpty && key != head then
        next := next.push (← fork k depth group)
        group := #[]
      group := group.push t
      key := head
    level := next.push (← fork k depth group)
  guard (level.size == 1)
  return finish k 0 (← level[0]?)

private def render (path : List ByteArray) : Option String := do
  guard (path.length ≤ MPT.maxProofNodes && path.all (·.size ≤ MPT.maxNodeBytes))
  return "[" ++ String.intercalate "," (path.map fun n => "\"" ++ dataHex n ++ "\"") ++ "]"

def packet (k : Keccak.Acceptance) (txs receipts : Array ByteArray) (index : Nat) :
    Option String := do
  guard (txs.size == receipts.size)
  let tx ← build k txs index false
  let rc ← build k receipts index true
  let a ← render (← tx.target)
  let b ← render (← rc.target)
  let c ← if index == 0 then pure "[]" else do render (← rc.previous)
  return "{\"transactionProof\":" ++ a ++ ",\"receiptProof\":" ++ b ++
    ",\"previousProof\":" ++ c ++ "}"

end EthereumWallet.Sepolia.Replay.Ordered

import EthereumWallet.SepoliaReader

/-! Supplemental status captures. A provider may omit raw bytes for a
dropped transaction, so check the locally retained public envelope first.
All block and pool observations remain RPC claims. -/
namespace EthereumWallet.Sepolia.Replay.Status
open EVMCleanroom Reader

private def need {α} (label : String) : Option α → IO α
  | some value => pure value
  | none => throw (IO.userError label)

private def envelope (j : Eip712.Json) : Option ByteArray := do
  let .str s := j | none
  guard (s.startsWith "0x" && s.utf8ByteSize ≤ 514 && s.utf8ByteSize > 2)
  Precompiles.ofHex? (s.drop 2).toString

structure Target where
  hash : ByteArray
  r : Request

def competing (original other : Target) : Bool :=
  decide (original.hash.data ≠ other.hash.data ∧ original.r.sender = other.r.sender ∧
    original.r.nonce = other.r.nonce ∧ original.r.network = other.r.network)

theorem competing_nonce {original other} (h : competing original other = true) :
    original.hash.data ≠ other.hash.data ∧ original.r.sender = other.r.sender ∧
    original.r.nonce = other.r.nonce := by
  unfold competing at h
  obtain ⟨different, sender, nonce, _⟩ := of_decide_eq_true h
  exact ⟨different, sender, nonce⟩

private def candidate (original : Target) (raw : ByteArray) : Option Target := do
  let d ← (SignedTransaction.decode raw.data).toOption
  let r : Request := ⟨chainId, original.r.sender, ← d.to, d.nonce, d.value,
    d.priorityFeeCap, d.gasPriceCap, d.gasLimit⟩
  let hash ← checkRaw Keccak.dangerouslyAcceptUnverified
    SecpRecovery.dangerouslyAcceptUnverified r raw
  let other := Target.mk hash r
  guard (competing original other)
  return other

private def readTargets (e : Expected) (packet : Eip712.Json) : Option (Target × Option Target) := do
  let raw ← envelope (← packet.get? "raw")
  let r ← transferBytes Keccak.dangerouslyAcceptUnverified
    SecpRecovery.dangerouslyAcceptUnverified e raw
  let original := Target.mk e.hash r
  let other ← packet.get? "candidateRaw"
  if let .null := other then return (original, none)
  return (original, some (← candidate original (← envelope other)))

private def parties (j : Eip712.Json) (r : Request) : Option Unit := do
  guard (Secp.bytesToNat (← fixedData j "from" 20) == r.sender)
  guard (Secp.bytesToNat (← fixedData j "to" 20) == r.recipient)
  guard ((← quantity j "type") == 2)

private def pending (t : Target) (j : Eip712.Json) : Option Bool := do
  if let .null := j then return false
  parties j t.r
  guard ((← fixedData j "hash" 32).data == t.hash.data)
  guard ((← quantity j "chainId") == chainId && (← quantity j "nonce") == t.r.nonce)
  guard ((← quantity j "value") == t.r.amount)
  guard ((← quantity j "gas") == t.r.gasLimit && (← quantity j "maxFeePerGas") == t.r.cap)
  guard ((← quantity j "maxPriorityFeePerGas") == t.r.tip)
  let some (.str "0x") := j.get? "input" | none
  let some (.arr []) := j.get? "accessList" | none
  for key in ["blockNumber", "blockHash", "transactionIndex"] do
    let some .null := j.get? key | none
  return true

structure Location where
  height : Nat
  hash : Array UInt8
  index : Nat
  success : Bool
  deriving DecidableEq

private def location (t : Target) (j : Eip712.Json) : Option Location := do
  parties j t.r
  guard ((← fixedData j "transactionHash" 32).data == t.hash.data)
  let height ← quantity j "blockNumber"
  let index ← quantity j "transactionIndex"
  let status ← quantity j "status"
  guard (height < 2^64 && index < 2^64 && status ≤ 1)
  return ⟨height, (← fixedData j "blockHash" 32).data, index, status == 1⟩

structure Head where
  height : Nat
  hash : Array UInt8

private def head (j : Eip712.Json) : Option Head := do
  let height ← quantity j "number"
  guard (height < 2^64)
  return ⟨height, (← fixedData j "hash" 32).data⟩

/-- Only an RPC observation. A greater height does not prove ancestry. -/
def covered (loc : Location) (final canonical : Head) : Bool :=
  decide (canonical.height = loc.height ∧ canonical.hash = loc.hash ∧
    (loc.height < final.height ∨ (loc.height = final.height ∧ loc.hash = final.hash)))

theorem covered_canonical {loc final canonical} (h : covered loc final canonical = true) :
    canonical.height = loc.height ∧ canonical.hash = loc.hash ∧ loc.height ≤ final.height := by
  unfold covered at h
  obtain ⟨height, hash, later | same⟩ := of_decide_eq_true h
  · exact ⟨height, hash, Nat.le_of_lt later⟩
  · exact ⟨height, hash, Nat.le_of_eq same.1⟩

private def render (t : Target) (status extra : String) : String :=
  "{\"trust\":\"rpc-only\",\"chainId\":11155111,\"hash\":\"" ++ dataHex t.hash ++
  "\",\"sender\":\"" ++ addressHex t.r.sender ++ "\",\"recipient\":\"" ++ addressHex t.r.recipient ++
  "\",\"amountWei\":\"" ++ toString t.r.amount ++ "\",\"nonce\":\"" ++ toString t.r.nonce ++
  "\",\"observation\":\"" ++ status ++ "\"" ++ extra ++ "}"

private def changed (t : Target) : String × Bool := (render t "unstable" "", false)

private def included (exchange : Exchange) (first : UInt64) (original t : Target)
    (receipt : Eip712.Json) : IO (String × Bool) := do
  let loc ← need "receipt fields" (location t receipt)
  let final ← need "finalized tag" (head (← fetch exchange first (.numbered none)))
  let block ← fetch exchange (first+1) (.numbered (some loc.height))
  let canonical ← need "canonical block" (head block)
  if canonical.height != loc.height then throw (IO.userError "incorrect block height")
  if canonical.hash != loc.hash || ((final.height == loc.height) != (final.hash == loc.hash)) then
    return changed original
  unless atIndex block loc.index t.hash do throw (IO.userError "wrong transaction slot")
  let again ← fetch exchange (first+2) (.receipt t.hash)
  if let .null := again then return changed original
  let now ← need "receipt recheck" (location t again)
  if now ≠ loc then return changed original
  let replaced := competing original t
  if replaced then
    let .null ← fetch exchange (first+3) (.receipt original.hash) | return changed original
  let finalized := covered loc final canonical
  let status := if replaced then "replaced" else if finalized then "rpc-finalized" else "included"
  let extra := ",\"observedHash\":\"" ++ dataHex t.hash ++ "\",\"blockHash\":\"" ++
    dataHex ⟨loc.hash⟩ ++ "\",\"height\":" ++ toString loc.height ++ ",\"index\":" ++
    toString loc.index ++ ",\"observedSuccess\":" ++ toString loc.success ++
    ",\"finalizedTagHeight\":" ++ toString final.height ++ ",\"finalizedTagHash\":\"" ++
    dataHex ⟨final.hash⟩ ++ "\",\"rpcFinalized\":" ++ toString finalized
  let replacement := if replaced then
    ",\"replacementRecipient\":\"" ++ addressHex t.r.recipient ++
    "\",\"replacementAmountWei\":\"" ++ toString t.r.amount ++ "\""
    else ""
  return (render original status (extra ++ replacement), !replaced && loc.success && finalized)

def inspect (exchange : Exchange) (e : Expected) (offset : UInt64) : IO (String × Bool) := do
  let network ← need "chain" (scalar (← fetch exchange (offset+1) .chain))
  unless network == chainId do throw (IO.userError "wrong network")
  let request := "{\"local\":\"status-envelopes\",\"hash\":\"" ++ dataHex e.hash ++ "\"}"
  let packet ← need "status packet" (Eip712.parseJson (← exchange request 2048)).toOption
  let (original, other) ← need "signed envelopes" (readTargets e packet)
  let receipt ← fetch exchange (offset+2) (.receipt e.hash)
  if let .null := receipt then
    let seen ← need "pending transaction" (pending original
      (← fetch exchange (offset+3) (.transaction e.hash)))
    if let some t := other then
      let replacement ← fetch exchange (offset+4) (.receipt t.hash)
      if let .null := replacement then return (render original (if seen then "pending" else "unknown") "", false)
      if seen then return changed original
      return ← included exchange (offset+5) original t replacement
    return (render original (if seen then "pending" else "unknown") "", false)
  included exchange (offset+5) original original receipt

/-- Read-only follow-up from a transaction hash. No signed bytes supplied
by the operator. An empty lookup can never authorize another transfer. -/
def track (exchange : Exchange) (e : Expected) (offset : UInt64) : IO (String × Bool) := do
  let network ← need "chain" (scalar (← fetch exchange (offset+1) .chain))
  unless network == chainId do throw (IO.userError "wrong network")
  let response ← fetch exchange (offset+2) (.raw e.hash)
  if let .null := response then
    -- Do not assert a sender or a nonce without the original envelope.
    let .null ← fetch exchange (offset+3) (.receipt e.hash)
      | throw (IO.userError "receipt without signed bytes")
    let .null ← fetch exchange (offset+4) (.transaction e.hash)
      | throw (IO.userError "transaction without signed bytes")
    return ("{\"trust\":\"rpc-only\",\"chainId\":11155111,\"hash\":\"" ++ dataHex e.hash ++
      "\",\"observation\":\"unknown\",\"envelopeChecked\":false}", false)
  let raw ← need "malformed signed envelope" (envelope response)
  let r ← need "unexpected signed transfer" (transferBytes Keccak.dangerouslyAcceptUnverified
    SecpRecovery.dangerouslyAcceptUnverified e raw)
  let t := Target.mk e.hash r
  let receipt ← fetch exchange (offset+3) (.receipt e.hash)
  if let .null := receipt then
    let seen ← need "pending transaction" (pending t (← fetch exchange (offset+4) (.transaction e.hash)))
    return (render t (if seen then "pending" else "unknown") "", false)
  included exchange (offset+4) t t receipt

#print axioms competing_nonce
#print axioms covered_canonical
end EthereumWallet.Sepolia.Replay.Status

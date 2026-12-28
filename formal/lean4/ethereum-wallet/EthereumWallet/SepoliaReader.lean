import EthereumWallet.SepoliaBlock
import EthereumWallet.SepoliaExecution

/-! Shared bounded offline reader. The standalone binary exchanges frames
with its host. The Foafnaut demo can read only embedded recordings. -/
namespace EthereumWallet.Sepolia.Replay.Reader
open EVMCleanroom

abbrev Exchange := String → Nat → IO String

structure Evidence where
  request : Request
  envelope : ByteArray
  pins : Pinned
  index : Nat
  parent : Pair
  child : Pair
  preRoot : ByteArray
  inclusion : Inclusion
  tip : Nat
  burned : Nat

private def refused {α} (reason : String) : IO α := throw (IO.userError reason)

private def need {α} (label : String) : Option α → IO α
  | some value => pure value
  | none => refused label

private def ask (exchange : Exchange) (id : UInt64) (q : Query) : IO Reply := do
  return ⟨id, ← exchange (q.encode id) q.limit⟩

def fetch (exchange : Exchange) (id : UInt64) (q : Query) : IO Eip712.Json := do
  let reply ← ask exchange id q
  need ("invalid response to " ++ q.method) (rpcResult q.limit id reply.body)

private def snapshot (exchange : Exchange) (base : UInt64) (r : Request) (b : Block) : IO Snapshot := do
  let sender ← need "sender balance" (scalar (← fetch exchange base (.account .balance r.sender b.hash)))
  let recipient ← need "recipient balance" (scalar (← fetch exchange (base+1) (.account .balance r.recipient b.hash)))
  let nonce ← need "sender nonce" (scalar (← fetch exchange (base+2) (.account .nonce r.sender b.hash)))
  for (offset, address) in [(3, r.sender), (4, r.recipient)] do
    let .str "0x" ← fetch exchange (base+offset) (.account .code address b.hash)
      | refused "expected empty account code"
  return ⟨chainId, b.height, b.hash, r.sender, r.recipient, nonce, sender, recipient⟩

private def reportSnapshot (s : Snapshot) : String :=
  "{\"height\":" ++ toString s.number ++ ",\"hash\":\"" ++ dataHex s.hash ++
  "\",\"senderNonce\":\"" ++ toString s.senderNonce ++ "\",\"senderWei\":\"" ++
  toString s.senderBalance ++ "\",\"recipientWei\":\"" ++ toString s.recipientBalance ++ "\"}"

def proveSnapshot (exchange : Exchange) (base : UInt64) (s : Snapshot) (header : Eip712.Json) : IO Pair := do
  let root ← need "missing state root" (fixedData header "stateRoot" 32)
  let k := Keccak.dangerouslyAcceptUnverified
  let a ← need "sender account proof" (checkAccount k root s.sender s.senderBalance
    (some s.senderNonce) (← fetch exchange base (.proof s.sender s.hash)))
  let b ← need "recipient account proof" (checkAccount k root s.recipient s.recipientBalance
    none (← fetch exchange (base+1) (.proof s.recipient s.hash)))
  return ⟨root, a, b⟩

private def pairReport (pair : Pair) : String :=
  let ⟨root, a, b⟩ := pair
  "{\"stateRoot\":\"" ++ dataHex root ++ "\",\"senderPresent\":" ++ toString a.present ++
    ",\"recipientPresent\":" ++ toString b.present ++ ",\"recipientNonce\":\"" ++ toString b.nonce ++ "\"}"

inductive Mode where
  | rpc | accounts | proofs | headerProofs | execution
  deriving BEq

private def proveInclusion (exchange : Exchange) (block receipt : Eip712.Json) (hash : ByteArray)
    (r : Request) (raw : Reply) (index : Nat) (success requireHeader : Bool) : IO (Inclusion × ByteArray × Bool) := do
  let request := "{\"local\":\"ordered-proofs\",\"blockHash\":\"" ++ dataHex hash ++
    "\",\"index\":" ++ toString index ++ "}"
  let packet ← need "invalid local proof packet" (Eip712.parseJson (← exchange request 262144)).toOption
  let envelope ← need "raw envelope" (rawResult raw.id raw.body)
  let result ← need "transaction or receipt inclusion" (checkInclusion
    Keccak.dangerouslyAcceptUnverified block receipt packet r envelope index success)
  match packet.get? "headerRlp" with
  | some (.str hex) =>
    let _ ← need "inconsistent execution header" (RawBlock.check
      Keccak.dangerouslyAcceptUnverified block result hex)
    return (result, envelope, true)
  | none =>
    if requireHeader then refused "missing execution header"
    return (result, envelope, false)
  | _ => refused "invalid execution header"

private def inclusionReport (result : Inclusion) : String :=
  ",\"inclusionEvidence\":{\"trust\":\"supplied-trie-roots\",\"transactionsRoot\":\"" ++
    dataHex result.txRoot ++ "\",\"receiptsRoot\":\"" ++ dataHex result.receiptRoot ++
    "\",\"previousCumulativeGas\":\"" ++ toString result.previous ++
    "\",\"cumulativeGasUsed\":\"" ++ toString result.cumulative ++ "\"}"

private def runTransfer (exchange : Exchange) (record : Evidence → IO Unit) (offset : UInt64) (block : Eip712.Json) (index : Nat)
    (r : Request) (pins : Pinned) (prev curr : Pair) (included : Inclusion)
    (envelope : ByteArray) (fee : Nat) (success : Bool) : IO String := do
  let k := Keccak.dangerouslyAcceptUnverified
  let ctx ← need "execution context" (executionContext block included)
  let pre : Prestate ← if index == 0 then do
      let miner ← need "beneficiary proof" (provedAccount k prev.root ctx.coinbase
        (← fetch exchange (offset+20) (.proof ctx.coinbase pins.parent.hash)))
      pure ⟨prev, miner⟩
    else do
      let request := "{\"local\":\"execution-prestate\",\"blockHash\":\"" ++
        dataHex pins.block.hash ++ "\",\"index\":" ++ toString index ++ "}"
      let j ← need "prestate packet" (Eip712.parseJson (← exchange request 262144)).toOption
      need "prestate proofs" (intermediate k r ctx.coinbase j)
  let result ← need "execution or poststate mismatch" (execute k
    SecpRecovery.dangerouslyAcceptUnverified envelope ctx pre curr included.cumulative
    (price pins r) fee success)
  record ⟨r, envelope, pins, index, prev, curr, pre.root, included, result.charge.tip, result.charge.burned⟩
  let source := if index == 0 then "parent-projection" else "supplied-intermediate"
  return ",\"execution\":{\"profile\":\"cancun-simple-transfer\",\"prestate\":\"" ++ source ++
    "\",\"root\":\"" ++ dataHex pre.root ++ "\",\"beneficiary\":\"" ++ addressHex ctx.coinbase ++
    "\",\"tipWei\":\"" ++ toString result.charge.tip ++ "\",\"burnedWei\":\"" ++
    toString result.charge.burned ++ "\",\"matchesEndAccounts\":true}"

structure CreditEvidence where
  request : Request
  pins : Pinned
  before : Pair
  after : Pair
  index : Nat
  parent : Block
  parentJson : Eip712.Json

/-- Each capture uses a separate range of request ids. Only values decoded
and formatted here enter the comparison. Neither origin nor independence
of the two captures can be established by comparing their contents. -/
def replay (exchange : Exchange) (record : Evidence → IO Unit) (mode : Mode)
    (e : Expected) (offset : UInt64)
    (onCredit : CreditEvidence → IO Unit := fun _ => pure ()) (requireLink := false) : IO (String × Bool) := do
  let network ← need "chain ID" (scalar (← fetch exchange (offset+1) .chain))
  if network != chainId then refused "wrong network"
  let raw ← ask exchange (offset+2) (.raw e.hash)
  let r ← need "unexpected signed transfer" (transfer Keccak.dangerouslyAcceptUnverified
    SecpRecovery.dangerouslyAcceptUnverified e raw)
  let receipt ← ask exchange (offset+3) (.receipt e.hash)
  let j ← need "invalid receipt response" (rpcResult (Query.receipt e.hash).limit receipt.id receipt.body)
  let start := "{\"trust\":\"rpc-only\",\"chainId\":11155111,\"hash\":\"" ++ dataHex e.hash ++
    "\",\"signingHash\":\"" ++ dataHex (Tx.signingHash r.transaction) ++
    "\",\"sender\":\"" ++ addressHex r.sender ++ "\",\"recipient\":\"" ++ addressHex r.recipient ++
    "\",\"amountWei\":\"" ++ toString r.amount ++ "\",\"nonce\":\"" ++ toString r.nonce ++ "\""
  if let .null := j then
    if mode != .rpc then refused "no receipt for account proofs"
    return (start ++ ",\"observation\":\"no-receipt\"}", false)
  let blockHash ← need "receipt block" (fixedData j "blockHash" 32)
  let index ← need "transaction index" (quantity j "transactionIndex")
  let block ← fetch exchange (offset+4) (.block blockHash)
  let child ← need "inclusion header" (readBlock blockHash block)
  if r.gasLimit > transferGas then
    let limit ← need "block gas limit" (quantity block "gasLimit")
    unless r.gasLimit ≤ limit && limit < 2^64 do refused "transfer exceeds block gas limit"
  if !atIndex block index e.hash then refused "transaction index mismatch"
  let parentJson ← fetch exchange (offset+5) (.block child.parent)
  let parent ← need "parent header" (readBlock child.parent parentJson)
  if !adjacent parent child then refused "inconsistent headers"
  if requireLink && !RawBlock.linkedHeaders Keccak.dangerouslyAcceptUnverified parentJson block then
    refused "execution headers do not reconstruct or link"
  let before ← snapshot exchange (offset+6) r parent
  let after ← snapshot exchange (offset+11) r child
  let pins : Pinned := ⟨before, after, child.parent, child.baseFee⟩
  let some (.included ok fee agree) := checkReceipt r e.hash pins receipt.id receipt.body
    | refused "inconsistent receipt"
  let logged := ok && (block.get? "blockAccessListHash").isSome
  if logged then
    let _ ← need "invalid ETH transfer log" (transferLog Keccak.dangerouslyAcceptUnverified block j r)
  let logFlag := if logged then ",\"systemTransferLogChecked\":true" else ""
  let evidence ← if mode != .rpc then do
    let prev ← proveSnapshot exchange (offset+16) before parentJson
    let curr ← proveSnapshot exchange (offset+18) after block
    if ok && agree then onCredit ⟨r, pins, prev, curr, index, parent, parentJson⟩
    let accounts := ",\"accountEvidence\":{\"trust\":\"supplied-state-roots\",\"parent\":" ++
      pairReport prev ++ ",\"block\":" ++ pairReport curr ++ "}"
    if mode == .accounts then pure accounts else do
      let (included, envelope, checked) ← proveInclusion exchange block j blockHash r raw index ok
        (mode == .headerProofs)
      let header := if checked then ",\"childHeaderHashChecked\":true" else ""
      let extra ← if mode == .execution then
          runTransfer exchange record offset block index r pins prev curr included envelope fee ok
        else pure ""
      pure (accounts ++ inclusionReport included ++ header ++ extra)
    else pure ""
  let link := if requireLink then ",\"linkedHeaderHashesChecked\":true" else ""
  let (sender, recipient) := residuals pins r fee ok
  let report := start ++ link ++ logFlag ++ evidence ++ ",\"observation\":\"included\",\"success\":" ++ toString ok ++
    ",\"senderResidualWei\":\"" ++ toString sender ++ "\",\"recipientResidualWei\":\"" ++ toString recipient ++ "\"" ++
    ",\"nonceMatches\":" ++ toString (before.senderNonce == r.nonce && after.senderNonce == r.nonce + 1) ++
    ",\"parentCoversMaxDebit\":" ++ toString (decide (r.maxDebit ≤ before.senderBalance)) ++
    ",\"balancesAgree\":" ++ toString agree ++ ",\"index\":" ++ toString index ++
    ",\"gasLimit\":\"" ++ toString r.gasLimit ++ "\"" ++
    ",\"gasUsed\":" ++ toString transferGas ++ ",\"effectiveGasPriceWei\":\"" ++
    toString (price pins r) ++ "\",\"feeWei\":\"" ++ toString fee ++ "\",\"parent\":" ++
    reportSnapshot before ++ ",\"block\":" ++ reportSnapshot after ++
    ",\"baseFeeWei\":\"" ++ toString child.baseFee ++ "\",\"feeCapWei\":\"" ++ toString r.cap ++
    "\",\"tipCapWei\":\"" ++ toString r.tip ++ "\"}"
  return (report, ok && agree)

end EthereumWallet.Sepolia.Replay.Reader

import EthereumWallet.SepoliaExecution

/-! Offline transport boundary. One request per stdout line. Each stdin
reply is a four-byte big-endian length followed by UTF-8 JSON. The host
must enforce a timeout. The executable has no networking or signing API. -/
open EthereumWallet EthereumWallet.Sepolia EthereumWallet.Sepolia.Replay EVMCleanroom

private def refused {α} (reason : String) : IO α := throw (IO.userError reason)

private def need {α} (label : String) : Option α → IO α
  | some value => pure value
  | none => refused label

private def readExact (input : IO.FS.Stream) (size : Nat) : Nat → ByteArray → IO ByteArray
  | 0, _ => refused "short frame"
  | fuel+1, acc => do
    if acc.size == size then return acc
    let chunk ← input.read (size - acc.size).toUSize
    if chunk.isEmpty then refused "truncated frame"
    readExact input size fuel (acc ++ chunk)

private def exchange (request : String) (limit : Nat) : IO String := do
  let output ← IO.getStdout
  output.putStrLn request
  output.flush
  let input ← IO.getStdin
  let size := Secp.bytesToNat (← readExact input 4 5 .empty)
  if size == 0 || size > limit then refused "response outside size limit"
  let bytes ← readExact input size (size+1) .empty
  need "invalid UTF-8" (String.fromUTF8? bytes)

private def ask (id : UInt64) (q : Query) : IO Reply := do
  return ⟨id, ← exchange (q.encode id) q.limit⟩

private def fetch (id : UInt64) (q : Query) : IO Eip712.Json := do
  let reply ← ask id q
  need ("invalid response to " ++ q.method) (rpcResult q.limit id reply.body)

private def snapshot (base : UInt64) (r : Request) (b : Block) : IO Snapshot := do
  let sender ← need "sender balance" (scalar (← fetch base (.account .balance r.sender b.hash)))
  let recipient ← need "recipient balance" (scalar (← fetch (base+1) (.account .balance r.recipient b.hash)))
  let nonce ← need "sender nonce" (scalar (← fetch (base+2) (.account .nonce r.sender b.hash)))
  for (offset, address) in [(3, r.sender), (4, r.recipient)] do
    let .str "0x" ← fetch (base+offset) (.account .code address b.hash)
      | refused "expected empty account code"
  return ⟨chainId, b.height, b.hash, r.sender, r.recipient, nonce, sender, recipient⟩

private def reportSnapshot (s : Snapshot) : String :=
  "{\"height\":" ++ toString s.number ++ ",\"hash\":\"" ++ dataHex s.hash ++
  "\",\"senderNonce\":\"" ++ toString s.senderNonce ++ "\",\"senderWei\":\"" ++
  toString s.senderBalance ++ "\",\"recipientWei\":\"" ++ toString s.recipientBalance ++ "\"}"

private def proveSnapshot (base : UInt64) (s : Snapshot) (header : Eip712.Json) : IO Pair := do
  let root ← need "missing state root" (fixedData header "stateRoot" 32)
  let k := Keccak.dangerouslyAcceptUnverified
  let a ← need "sender account proof" (checkAccount k root s.sender s.senderBalance
    (some s.senderNonce) (← fetch base (.proof s.sender s.hash)))
  let b ← need "recipient account proof" (checkAccount k root s.recipient s.recipientBalance
    none (← fetch (base+1) (.proof s.recipient s.hash)))
  return ⟨root, a, b⟩

private def pairReport (pair : Pair) : String :=
  let ⟨root, a, b⟩ := pair
  "{\"stateRoot\":\"" ++ dataHex root ++ "\",\"senderPresent\":" ++ toString a.present ++
    ",\"recipientPresent\":" ++ toString b.present ++ ",\"recipientNonce\":\"" ++ toString b.nonce ++ "\"}"

private inductive Mode where
  | rpc | accounts | proofs | execution
  deriving BEq

private def proveInclusion (block receipt : Eip712.Json) (hash : ByteArray)
    (raw : Reply) (index : Nat) (success : Bool) : IO (Inclusion × ByteArray) := do
  let request := "{\"local\":\"ordered-proofs\",\"blockHash\":\"" ++ dataHex hash ++
    "\",\"index\":" ++ toString index ++ "}"
  let packet ← need "invalid local proof packet" (Eip712.parseJson (← exchange request 262144)).toOption
  let envelope ← need "raw envelope" (rawResult raw.id raw.body)
  let result ← need "transaction or receipt inclusion" (checkInclusion
    Keccak.dangerouslyAcceptUnverified block receipt packet envelope index success)
  return (result, envelope)

private def inclusionReport (result : Inclusion) : String :=
  ",\"inclusionEvidence\":{\"trust\":\"supplied-trie-roots\",\"transactionsRoot\":\"" ++
    dataHex result.txRoot ++ "\",\"receiptsRoot\":\"" ++ dataHex result.receiptRoot ++
    "\",\"previousCumulativeGas\":\"" ++ toString result.previous ++
    "\",\"cumulativeGasUsed\":\"" ++ toString result.cumulative ++ "\"}"

private def runTransfer (offset : UInt64) (block : Eip712.Json) (index : Nat)
    (r : Request) (pins : Pinned) (prev curr : Pair) (included : Inclusion)
    (envelope : ByteArray) (fee : Nat) (success : Bool) : IO String := do
  let k := Keccak.dangerouslyAcceptUnverified
  let ctx ← need "execution context" (executionContext block included)
  let pre : Prestate ← if index == 0 then do
      let miner ← need "beneficiary proof" (provedAccount k prev.root ctx.coinbase
        (← fetch (offset+20) (.proof ctx.coinbase pins.parent.hash)))
      pure ⟨prev, miner⟩
    else do
      let request := "{\"local\":\"execution-prestate\",\"blockHash\":\"" ++
        dataHex pins.block.hash ++ "\",\"index\":" ++ toString index ++ "}"
      let j ← need "prestate packet" (Eip712.parseJson (← exchange request 262144)).toOption
      need "prestate proofs" (intermediate k r ctx.coinbase j)
  let result ← need "execution or poststate mismatch" (execute k
    SecpRecovery.dangerouslyAcceptUnverified envelope ctx pre curr included.cumulative
    (price pins r) fee success)
  let source := if index == 0 then "parent-projection" else "supplied-intermediate"
  return ",\"execution\":{\"profile\":\"cancun-simple-transfer\",\"prestate\":\"" ++ source ++
    "\",\"root\":\"" ++ dataHex pre.root ++ "\",\"beneficiary\":\"" ++ addressHex ctx.coinbase ++
    "\",\"tipWei\":\"" ++ toString result.charge.tip ++ "\",\"burnedWei\":\"" ++
    toString result.charge.burned ++ "\",\"matchesEndAccounts\":true}"

/-- Each capture uses a separate range of request ids. Only values decoded
and formatted here enter the comparison. Neither origin nor independence
of the two captures can be established by comparing their contents. -/
private def replay (mode : Mode) (e : Expected) (offset : UInt64) : IO (String × Bool) := do
  let network ← need "chain ID" (scalar (← fetch (offset+1) .chain))
  if network != chainId then refused "wrong network"
  let raw ← ask (offset+2) (.raw e.hash)
  let r ← need "unexpected signed transfer" (transfer Keccak.dangerouslyAcceptUnverified
    SecpRecovery.dangerouslyAcceptUnverified e raw)
  let receipt ← ask (offset+3) (.receipt e.hash)
  let j ← need "invalid receipt response" (rpcResult (Query.receipt e.hash).limit receipt.id receipt.body)
  let start := "{\"trust\":\"rpc-only\",\"chainId\":11155111,\"hash\":\"" ++ dataHex e.hash ++
    "\",\"sender\":\"" ++ addressHex r.sender ++ "\",\"recipient\":\"" ++ addressHex r.recipient ++
    "\",\"amountWei\":\"" ++ toString r.amount ++ "\",\"nonce\":\"" ++ toString r.nonce ++ "\""
  if let .null := j then
    if mode != .rpc then refused "no receipt for account proofs"
    return (start ++ ",\"observation\":\"no-receipt\"}", false)
  let blockHash ← need "receipt block" (fixedData j "blockHash" 32)
  let index ← need "transaction index" (quantity j "transactionIndex")
  let block ← fetch (offset+4) (.block blockHash)
  let child ← need "inclusion header" (readBlock blockHash block)
  if !atIndex block index e.hash then refused "transaction index mismatch"
  let parentJson ← fetch (offset+5) (.block child.parent)
  let parent ← need "parent header" (readBlock child.parent parentJson)
  if !adjacent parent child then refused "inconsistent headers"
  let before ← snapshot (offset+6) r parent
  let after ← snapshot (offset+11) r child
  let pins : Pinned := ⟨before, after, child.parent, child.baseFee⟩
  let some (.included ok fee agree) := checkReceipt r e.hash pins receipt.id receipt.body
    | refused "inconsistent receipt"
  let evidence ← if mode != .rpc then do
    let prev ← proveSnapshot (offset+16) before parentJson
    let curr ← proveSnapshot (offset+18) after block
    let accounts := ",\"accountEvidence\":{\"trust\":\"supplied-state-roots\",\"parent\":" ++
      pairReport prev ++ ",\"block\":" ++ pairReport curr ++ "}"
    if mode == .accounts then pure accounts else do
      let (included, envelope) ← proveInclusion block j blockHash raw index ok
      let extra ← if mode == .execution then
          runTransfer offset block index r pins prev curr included envelope fee ok
        else pure ""
      pure (accounts ++ inclusionReport included ++ extra)
    else pure ""
  let report := start ++ evidence ++ ",\"observation\":\"included\",\"success\":" ++ toString ok ++
    ",\"balancesAgree\":" ++ toString agree ++ ",\"index\":" ++ toString index ++
    ",\"gasUsed\":" ++ toString r.transaction.gasLimit ++ ",\"effectiveGasPriceWei\":\"" ++
    toString (price pins r) ++ "\",\"feeWei\":\"" ++ toString fee ++ "\",\"parent\":" ++
    reportSnapshot before ++ ",\"block\":" ++ reportSnapshot after ++
    ",\"baseFeeWei\":\"" ++ toString child.baseFee ++ "\",\"feeCapWei\":\"" ++ toString r.cap ++
    "\",\"tipCapWei\":\"" ++ toString r.tip ++ "\"}"
  return (report, ok && agree)

def main (args : List String) : IO UInt32 := do
  try
    let (mode, options) := match args with
      | "--accounts" :: rest => (Mode.accounts, rest)
      | "--execute" :: rest => (Mode.execution, rest)
      | "--proofs" :: rest => (Mode.proofs, rest)
      | _ => (Mode.rpc, args)
    let (compare, fields) := match options with
      | "--compare" :: fields => (true, fields)
      | _ => (false, options)
    let [hash, sender, recipient, amount] := fields
      | refused "expected hash, sender, recipient and decimal wei"
    let e ← need "invalid expected transfer" (parseExpected hash sender recipient amount)
    let (first, passed) ← replay mode e 0
    if !compare then
      IO.println first
      return if passed then 0 else 2
    -- Keep the source boundary visible even when the first receipt is null.
    IO.println "{\"capture\":2}"
    let (second, otherPassed) ← replay mode e 100
    let agree := first == second
    IO.println ("{\"agree\":" ++ toString agree ++ ",\"first\":" ++ first ++
      ",\"second\":" ++ second ++ "}")
    return if agree && passed && otherPassed then 0 else 2
  catch err =>
    IO.eprintln ("Replay refused: " ++ err.toString)
    return 1

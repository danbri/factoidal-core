import EthereumWallet.SepoliaOrdered
import EthereumWallet.SepoliaReturn
import EthereumWallet.SepoliaJourney
import EthereumWallet.SepoliaStatus
open EthereumWallet.Sepolia.Replay.Reader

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

private def frame (limit : Nat) : IO String := do
  let input ← IO.getStdin
  let size := Secp.bytesToNat (← readExact input 4 5 .empty)
  if size == 0 || size > limit then refused "response outside size limit"
  let bytes ← readExact input size (size+1) .empty
  need "invalid UTF-8" (String.fromUTF8? bytes)

private def exchange (request : String) (limit : Nat) : IO String := do
  let output ← IO.getStdout
  output.putStrLn request
  output.flush
  frame limit

/-- Check two offline RPC block objects without attributing any transfer,
network, finality or transaction-list evidence to them. -/
private def headerPair : IO UInt32 := do
  let read := do
    let j ← need "header JSON" (Eip712.parseJson (← frame 262144)).toOption
    let hash ← need "header hash" (fixedData j "hash" 32)
    let b ← need "header fields" (readBlock hash j)
    pure (j, b)
  let (p, parent) ← read
  let (c, child) ← read
  unless (← (← IO.getStdin).read 1).isEmpty do refused "extra header data"
  unless adjacent parent child && RawBlock.linkedHeaders Keccak.dangerouslyAcceptUnverified p c do
    refused "headers do not reconstruct or link"
  IO.println ("{\"trust\":\"supplied-headers\",\"parentHash\":\"" ++ dataHex parent.hash ++
    "\",\"hash\":\"" ++ dataHex child.hash ++ "\",\"height\":" ++ toString child.height ++ "}")
  return 0

private def assemble (position count : String) (fromBlock := false) : IO UInt32 := do
  if position.length > 4 || count.length > 4 then refused "oversized index or count"
  let index ← need "index" position.toNat?
  let n ← need "count" count.toNat?
  unless index < n && n ≤ 4096 do refused "invalid ordered block size"
  let input ← IO.getStdin
  let mut total := 0
  let mut values := #[]
  let mut header := ""
  if fromBlock then
    let size := Secp.bytesToNat (← readExact input 4 5 .empty)
    if size == 0 || size > 4194304 then refused "raw block outside size limits"
    let (rlp, txs) ← need "invalid raw block" (RawBlock.extract
      (← readExact input size (size+1) .empty) n)
    values := txs
    total := size
    header := dataHex rlp
  let remaining := if fromBlock then n else 2*n
  for _ in [0:remaining] do
    let size := Secp.bytesToNat (← readExact input 4 5 .empty)
    total := total + size
    if size == 0 || size > 262144 || total > 4194304 then refused "block outside size limits"
    values := values.push (← readExact input size (size+1) .empty)
  unless (← input.read 1).isEmpty do refused "extra ordered block data"
  let packet ← need "ordered paths" (Ordered.packet Keccak.dangerouslyAcceptUnverified
    (values.extract 0 n) (values.extract n (2*n)) index)
  if fromBlock then
    IO.println ("{\"headerRlp\":\"" ++ header ++ "\"," ++ (packet.drop 1).toString)
  else IO.println packet
  return 0

def main (args : List String) : IO UInt32 := do
  IO.eprintln "EXPERIMENTAL UNDER-REVIEWED CODE - USE WITH CARE - DO NOT CREATE PUBLIC SERVICES USING THIS WITHOUT CAREFUL INDEPENDENT EXPERT REVIEW."
  try
    if args == ["--header-pair"] then return ← headerPair
    if let ["--raw-block", position, count] := args then return ← assemble position count true
    if let ["--ordered", position, count] := args then return ← assemble position count
    let (requireLink, args) := match args with
      | "--linked" :: rest => (true, rest)
      | _ => (false, args)
    let (reviewed, args) ← match args with
      | "--reviewed" :: digest :: "--journey" :: rest => do
        let hash ← need "invalid signing hash" (fixedData (.obj [("hash", .str digest)]) "hash" 32)
        pure (some hash, "--journey" :: rest)
      | "--reviewed" :: _ => refused "expected signing hash and --journey"
      | _ => pure (none, args)
    let (journey, args) := match args with
      | "--journey" :: rest => (true, rest)
      | _ => (false, args)
    let (status, track, plan, args) := match args with
      | "--status" :: rest => (true, false, false, rest)
      | "--track" :: rest => (false, true, false, rest)
      | "--return" :: rest => (false, false, true, rest)
      | _ => (false, false, false, args)
    let (mode, options) := match args with
      | "--accounts" :: rest => (Mode.accounts, rest)
      | "--execute" :: rest => (Mode.execution, rest)
      | "--header-proofs" :: rest => (Mode.headerProofs, rest)
      | "--proofs" :: rest => (Mode.proofs, rest)
      | _ => (Mode.rpc, args)
    let (compare, fields) := match options with
      | "--compare" :: fields => (true, fields)
      | _ => (false, options)
    let (terms, fields) ← if plan then do
        let value :: tip :: cap :: rest := fields | refused "expected return wei, tip and fee cap"
        let t ← need "invalid return terms" (ReturnPlan.terms value tip cap)
        pure (some t, rest)
      else pure (none, fields)
    let (outgoing, fields) ← if journey then do
        if status || track || plan then refused "separate journey mode required"
        let [h, a, b, v, back, value] := fields | refused "expected two transfers"
        let r ← need "invalid expected return" (parseExpected back b a value)
        pure (some r, [h, a, b, v])
      else pure (none, fields)
    let [hash, sender, recipient, amount] := fields
      | refused "expected hash, sender, recipient and decimal wei"
    let e ← need "invalid expected transfer" (parseExpected hash sender recipient amount)
    if (status || track || plan) && mode != .rpc then refused "use separate captures"
    if requireLink && !journey && !plan && mode == .rpc then refused "linked mode requires account evidence"
    let single := match terms with
      | some t => ReturnPlan.preview exchange e t requireLink
      | none => if status then Status.inspect exchange e else if track then Status.track exchange e else fun base =>
          replay exchange (fun _ => pure ()) mode e base (requireLink := requireLink)
    let run := match outgoing with
      | some back => Journey.inspect exchange (IO.println "{\"direction\":2}") e back
          (if mode == Mode.rpc then Mode.accounts else mode) requireLink reviewed
      | none => single
    let (first, passed) ← run 0
    if !compare then
      IO.println first
      return if passed then 0 else 2
    -- Keep the source boundary visible even when the first receipt is null.
    IO.println "{\"capture\":2}"
    let (second, otherPassed) ← run 100
    let agree := first == second
    IO.println ("{\"agree\":" ++ toString agree ++ ",\"first\":" ++ first ++
      ",\"second\":" ++ second ++ "}")
    return if agree && passed && otherPassed then 0 else 2
  catch err =>
    IO.eprintln ("Replay refused: " ++ err.toString)
    return 1

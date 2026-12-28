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

private def exchange (request : String) (limit : Nat) : IO String := do
  let output ← IO.getStdout
  output.putStrLn request
  output.flush
  let input ← IO.getStdin
  let size := Secp.bytesToNat (← readExact input 4 5 .empty)
  if size == 0 || size > limit then refused "response outside size limit"
  let bytes ← readExact input size (size+1) .empty
  need "invalid UTF-8" (String.fromUTF8? bytes)

def main (args : List String) : IO UInt32 := do
  try
    let (status, args) := match args with
      | "--status" :: rest => (true, rest)
      | _ => (false, args)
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
    if status && mode != .rpc then refused "status takes a separate capture"
    let run := if status then Status.inspect exchange e else replay exchange (fun _ => pure ()) mode e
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

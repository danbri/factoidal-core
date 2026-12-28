import EthereumWallet.SepoliaSession
import EthereumWallet.SepoliaScreen
open EthereumWallet.Sepolia.Screen EthereumWallet.Sepolia.Demo

/-- The loopback host sends one bounded ASCII line per request. Replies are
single-line Lean-authored HTML. End the demo after 1024 requests. -/
def serve (terminal : Bool) (demo : RoundTrip) (input output : IO.FS.Stream) (state : State) (pending : Option (IO Bool)) : Nat → IO Unit
  | 0 => pure ()
  | n+1 => do
    let line ← input.getLine
    if line.isEmpty then return
    let fresh := (line.take 32).toString
    let request := ((line.drop 33).dropEnd 1).toString
    let (next, action, page) ← step demo state pending (parse request) fresh terminal
    output.putStrLn page
    output.flush
    serve terminal demo input output next action n

def main (args : List String) : IO UInt32 := do
  IO.eprintln "EXPERIMENTAL UNDER-REVIEWED CODE - USE WITH CARE - DO NOT CREATE PUBLIC SERVICES USING THIS WITHOUT CAREFUL INDEPENDENT EXPERT REVIEW."
  match args with
  | [] =>
    serve false (← load) (← IO.getStdin) (← IO.getStdout) .idle none 1024
    return 0
  | ["--terminal-fixture"] =>
    -- The page stream stays on the original pipe. Operator decisions
    -- use only the controlling TTY and never pass through HTTP.
    let pipe ← IO.getStdin
    let output ← IO.getStdout
    unless System.Platform.target.contains "linux" && (← (← IO.getStderr).isTty) do return 2
    try
      IO.FS.withFile "/dev/tty" .read fun h => do
        unless ← h.isTty do return 2
        let demo ← load
        IO.withStdin (IO.FS.Stream.ofHandle h) (serve true demo pipe output .idle none 1024)
        return 0
    catch _ => return 2
  | ["--check-fixtures"] =>
    let demo ← load
    let r := demo.received.request
    let expected : EthereumWallet.Sepolia.Replay.Expected :=
      ⟨EthereumWallet.Secp.keccak256 demo.received.envelope, r.sender, r.recipient, r.amount⟩
    unless ← EthereumWallet.Sepolia.Session.checkFixtures demo.plan expected demo.returned.envelope do
      IO.eprintln "Session fixture failure"
      return 1
    if EthereumWallet.Sepolia.NativeFixture.checks then
      IO.println "HACL* Sepolia fixtures passed in both directions, including linked execution, session, renewed consent, simulated submission and refusal checks"
      return 0
    IO.eprintln "HACL* Sepolia fixture failure"
    return 1
  | _ => return 2

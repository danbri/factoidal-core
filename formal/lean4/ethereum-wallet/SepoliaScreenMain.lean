import EthereumWallet.SepoliaSession
import EthereumWallet.SepoliaScreen
open EthereumWallet.Sepolia.Screen EthereumWallet.Sepolia.Demo

/-- The loopback host sends one bounded ASCII line per request. Replies are
single-line Lean-authored HTML. End the demo after 1024 requests. -/
def serve (demo : RoundTrip) (input output : IO.FS.Stream) (state : State) : Nat → IO Unit
  | 0 => pure ()
  | n+1 => do
    let line ← input.getLine
    if line.isEmpty then return
    let fresh := (line.take 32).toString
    let request := ((line.drop 33).dropEnd 1).toString
    let (next, page) := step demo state (parse request) fresh
    output.putStrLn page
    output.flush
    serve demo input output next n

def main (args : List String) : IO UInt32 := do
  IO.eprintln "EXPERIMENTAL UNDER-REVIEWED CODE - USE WITH CARE - DO NOT CREATE PUBLIC SERVICES USING THIS WITHOUT CAREFUL INDEPENDENT EXPERT REVIEW."
  match args with
  | [] =>
    serve (← load) (← IO.getStdin) (← IO.getStdout) .idle 1024
    return 0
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

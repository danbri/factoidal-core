import EthereumWallet.SepoliaScreen
open EthereumWallet.Sepolia.Screen

/-- The loopback host sends one bounded ASCII line per request. Replies are
single-line Lean-authored HTML. End the demo after 1024 requests. -/
def serve (input output : IO.FS.Stream) (state : State) : Nat → IO Unit
  | 0 => pure ()
  | n+1 => do
    let line ← input.getLine
    if line.isEmpty then return
    let fresh := (line.take 32).toString
    let request := ((line.drop 33).dropEnd 1).toString
    let (next, page) := step state (parse request) fresh
    output.putStrLn page
    output.flush
    serve input output next n

def main (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    serve (← IO.getStdin) (← IO.getStdout) .idle 1024
    return 0
  | ["--check-fixtures"] =>
    if EthereumWallet.Sepolia.NativeFixture.checks then
      IO.println "HACL* Sepolia fixtures passed in both directions, including refusal checks"
      return 0
    IO.eprintln "HACL* Sepolia fixture failure"
    return 1
  | _ => return 2

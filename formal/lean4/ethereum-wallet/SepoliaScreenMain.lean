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

def main : IO Unit := do
  serve (← IO.getStdin) (← IO.getStdout) .idle 1024

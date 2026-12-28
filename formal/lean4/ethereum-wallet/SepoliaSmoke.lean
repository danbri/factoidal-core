import EthereumWallet.SepoliaTests

def main : IO UInt32 := do
  if EthereumWallet.Sepolia.Tests.smoke then
    IO.println "Sepolia offline fixture passed (approval, signing, RPC readback, recovery, hash, refusal)"
    return 0
  IO.eprintln "Sepolia offline fixture failed"
  return 1

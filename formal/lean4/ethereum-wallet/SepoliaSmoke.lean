import EthereumWallet.SepoliaTests
import EthereumWallet.RoundTripTests

def main : IO UInt32 := do
  if EthereumWallet.Sepolia.Tests.smoke && EthereumWallet.Sepolia.RoundTripTests.smoke then
    IO.println "Sepolia offline fixture passed (approval, signing, RPC readback, recovery, hash, refusal, round trip, fees and balances)"
    return 0
  IO.eprintln "Sepolia offline fixture failed"
  return 1

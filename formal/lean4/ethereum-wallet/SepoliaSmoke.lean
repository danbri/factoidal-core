import EthereumWallet.SepoliaTests
import EthereumWallet.BraveTests
import EthereumWallet.RoundTripTests

def main : IO UInt32 := do
  if EthereumWallet.Sepolia.Tests.smoke && EthereumWallet.Sepolia.RoundTripTests.smoke &&
      EthereumWallet.BraveTests.smoke then
    IO.println "Sepolia offline fixture passed (approval, signing, RPC readback, recovery, hash, refusal, round trip, fees and balances)"
    IO.println "Brave Wallet 10/10 historical type-2 vectors passed (bytes, hash, sender, Sepolia refusal)"
    return 0
  IO.eprintln "Sepolia offline fixture failed"
  return 1

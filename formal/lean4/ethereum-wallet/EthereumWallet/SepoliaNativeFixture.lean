import EthereumWallet.SepoliaNative
import EthereumWallet.RoundTripTests

/-! Public known answers for the native test executable only. This module
never accepts key bytes from a caller, the host, a file or the network. -/
namespace EthereumWallet.Sepolia.NativeFixture
open EVMCleanroom L4Factoidal.Crypto RoundTripTests

private def sign := Native.signApproved Keccak.dangerouslyAcceptUnverified
  SecpRecovery.dangerouslyAcceptUnverified

/-- The scalar 1 is the published generator example. Do not fund it. -/
private def bobKey := K256.SecretKey.ofBytes? (K256.natTo32 1)

/-- The screen always uses the HACL* route. There is no pure signer fallback. -/
def confirmedReturn (r : Request) : Option Observation := do
  guard (incoming == some (.included true 52500000000000 true))
  let key ← bobKey
  let signed ← sign key account outbound (some r)
  checkReturn signed

/-- Verify both directions against the EthereumJS known answers and check
refusals at the entry used by the screen. No raw data is printed. -/
def checks : Bool := Id.run do
  let some key := bobKey | return false
  let some aliceKey := K256.SecretKey.ofBytes? ⟨Array.replicate 32 0x46⟩ | return false
  let before : Account := ⟨chainId, inbound.sender, first.parent.senderNonce,
    first.parent.senderBalance, first.baseFee⟩
  let some received := sign aliceKey before inbound (some inbound) | return false
  unless checkIncoming received do return false
  unless confirmedReturn outbound == some (.included true 52500000000000 true) do return false
  let changed := { outbound with amount := outbound.amount - 1 }
  return (sign key account outbound none).isNone &&
    (sign key account outbound (some changed)).isNone &&
    (sign key account changed (some outbound)).isNone &&
    (sign aliceKey account outbound (some outbound)).isNone &&
    (sign key { account with network := 1 } outbound (some outbound)).isNone &&
    (sign key { account with nonce := 1 } outbound (some outbound)).isNone &&
    (sign key { account with balance := outbound.maxDebit - 1 } outbound (some outbound)).isNone &&
    (confirmedReturn changed).isNone
end EthereumWallet.Sepolia.NativeFixture

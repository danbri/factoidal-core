import EthereumWallet.SepoliaReceipt
import EthereumWallet.TxSign

/-! Public fixture keys only. EthereumJS signed bytes and synthetic RPC
observations. No chain, funding, real wallet or transport is involved. -/
namespace EthereumWallet.Sepolia.RoundTripTests
open EVMCleanroom EVMCleanroom.Precompiles

private def alice := 0x9d8a62f656a8d1615c1294fd71e9cfb3e4855a4f
private def bob := 0x7e5f4552091a69125d5dfcb7b8c2659029395bdf
def inbound : Request :=
  ⟨11155111, alice, bob, 7, 10000000000000000, 1000000000, 3000000000⟩
def outbound : Request :=
  ⟨11155111, bob, alice, 0, 9000000000000000, 1000000000, 3000000000⟩
private def rawIn := "02f87483aa36a707843b9aca0084b2d05e00825208947e5f4552091a69125d5dfcb7b8c2659029395bdf872386f26fc1000080c001a0b373b0161f416b40490d7268cf98b966aef0ab02c377d74750c31d239c594c25a03222b009f1a6ca7730b9e405afc7896552b880fbf49020e6b5bd2ece6ade837e"
def hashIn := "0cc7ff5716e3af61a50b83250287265ef9bb6a42c439590ad7bce8e2aab0f2b7"
private def rawOut := "02f87483aa36a780843b9aca0084b2d05e00825208949d8a62f656a8d1615c1294fd71e9cfb3e4855a4f871ff973cafa800080c080a02a6e0606056e3e820748487f51518c964bf357d62db93925330862ba5de5c113a044a3780e254f91638e3c32b02ea0d2df3adf77ca50492fe5159b4081fb3e08fc"
def hashOut := "32464e15162a329c94a245177576d6157448caf01adc4e682e2eb05bb08e44c8"

private def pin (i : UInt8) : ByteArray := ⟨Array.replicate 32 i⟩
def first : Pinned :=
  ⟨⟨chainId, 15, pin 15, alice, bob, 7, 20000000000000000, 0⟩,
   ⟨chainId, 16, pin 16, alice, bob, 8, 9947500000000000, 10000000000000000⟩,
   pin 15, 1500000000⟩
def second : Pinned :=
  ⟨⟨chainId, 16, first.block.hash, bob, alice, 0,
     first.block.recipientBalance, first.block.senderBalance⟩,
   ⟨chainId, 17, pin 17, bob, alice, 1, 947500000000000, 18947500000000000⟩,
   pin 16, 1500000000⟩

private def receipt (r : Request) (hash height : String) (block : ByteArray) : String :=
  "{\"jsonrpc\":\"2.0\",\"id\":18,\"result\":{\"type\":\"0x2\",\"status\":\"0x1\"," ++
  "\"transactionHash\":\"0x" ++ hash ++ "\",\"blockNumber\":\"0x" ++ height ++
  "\",\"blockHash\":\"0x" ++ toHex block ++ "\",\"from\":\"0x" ++ toHex (natToBE 20 r.sender) ++
  "\",\"to\":\"0x" ++ toHex (natToBE 20 r.recipient) ++
  "\",\"gasUsed\":\"0x5208\",\"effectiveGasPrice\":\"0x9502f900\"}}"

private def replyIn := receipt inbound hashIn "10" (pin 16)
private def replyOut := receipt outbound hashOut "11" (pin 17)
private def check := checkReceipt inbound (hex hashIn) first 18
private def good := some (Observation.included true 52500000000000 true)
private def mismatch := some (Observation.included true 52500000000000 false)

#guard check replyIn == good
#guard check "{\"jsonrpc\":\"2.0\",\"id\":18,\"result\":null}" == some .noReceipt
#guard check (replyIn.replace "0x5208" "0x05208") == none
#guard check (replyIn.replace "0x5208" "0x5209") == none
#guard check (replyIn.replace "0x9502f900" "0x9502f901") == none
#guard check (replyIn.replace "0x1\"" "0x2\"") == none
#guard check (replyIn.replace hashIn hashOut) == none
#guard check (receipt outbound hashIn "10" (pin 16)) == none
#guard check (receipt inbound hashIn "11" (pin 16)) == none
#guard check (receipt inbound hashIn "10" (pin 17)) == none
#guard checkReceipt inbound (hex hashIn) { first with parentHash := pin 12 } 18 replyIn == none
#guard checkReceipt inbound (hex hashIn)
  { first with block := { first.block with network := 1 } } 18 replyIn == none
#guard checkReceipt inbound (hex hashIn)
  { first with block := { first.block with senderNonce := 9 } } 18 replyIn == mismatch
#guard checkReceipt inbound (hex hashIn)
  { first with block := { first.block with recipientBalance := 1 } } 18 replyIn == mismatch
#guard checkReceipt inbound (hex hashIn)
  { first with block := { first.block with senderBalance := 0 } } 18 replyIn == mismatch
#guard checkReceipt inbound (hex hashIn)
  { first with block := { first.block with senderBalance := 19947500000000000, recipientBalance := 0 } }
  18 (replyIn.replace "0x1\"" "0x0\"") == some (.included false 52500000000000 true)
#guard price { first with baseFee := 2500000000 } inbound == 3000000000

private def wire (raw : String) : Reply :=
  ⟨17, "{\"jsonrpc\":\"2.0\",\"id\":17,\"result\":\"0x" ++ raw ++ "\"}"⟩
private def read := observe Keccak.dangerouslyAcceptUnverified SecpRecovery.dangerouslyAcceptUnverified

def incoming : Option Observation :=
  read inbound (hex hashIn) first (wire rawIn) ⟨18, replyIn⟩

def account : Account := ⟨chainId, bob, second.parent.senderNonce,
  first.block.recipientBalance, second.baseFee⟩

def checkIncoming (signed : TxSign.Signed) : Bool :=
  toHex signed.raw == rawIn && toHex signed.hash == hashIn &&
    read inbound signed.hash first (wire (toHex signed.raw)) ⟨18, replyIn⟩ == good

def checkReturn (signed : TxSign.Signed) : Option Observation := do
  guard (toHex signed.raw == rawOut && toHex signed.hash == hashOut)
  read outbound signed.hash second (wire (toHex signed.raw)) ⟨18, replyOut⟩

/-- Only the published fixture may be signed. Pass the reviewed request
through the real approval check before the test signer is reached. -/
def returnFixture (consent : Option Request) : Option Observation := do
  guard (incoming == good)
  let tx ← approve account outbound consent
  let t := Secp.BaseTable.build ()
  let kp ← Sign.KeyPair.ofSecret t 1
  let signed ← (TxSign.signTransaction (Risk.dangerouslyAccept .variableTimeSigning) t kp tx).toOption
  checkReturn signed

def smoke : Bool := returnFixture (some outbound) == good

#guard (returnFixture none).isNone
#guard (returnFixture (some { outbound with amount := 1 })).isNone
#guard smoke
#guard read inbound (hex hashIn) first (wire rawOut) ⟨18, replyIn⟩ == none
#guard read inbound (hex hashIn) first (wire rawIn) ⟨18, replyOut⟩ == none
end EthereumWallet.Sepolia.RoundTripTests

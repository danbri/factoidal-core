import EthereumWallet.SepoliaRpc
import EthereumWallet.TxSign

/-! Offline only. Public EIP-155 example key, EthereumJS 10.1.3 oracle.
Never fund this account or submit these bytes. -/
namespace EthereumWallet.Sepolia.Tests
open EVMCleanroom EVMCleanroom.Precompiles

private def request : Request :=
  ⟨11155111, 0x9d8a62f656a8d1615c1294fd71e9cfb3e4855a4f,
   0x3535353535353535353535353535353535353535, 7, 10000000000000000, 1000000000, 3000000000, 21000⟩
private def account : Account :=
  ⟨11155111, request.sender, 7, 10063000000000000, 2000000000⟩

#guard approve account request (some request) == some request.transaction
#guard approve account request none == none
private def padded := {request with gasLimit := 30000}
#guard validObserved padded && !valid padded
#guard approve {account with balance := padded.maxDebit} padded (some padded) == none
#guard !validObserved {request with gasLimit := 20999}
#guard !validObserved {request with gasLimit := 2^64}
#guard approve { account with network := 1 } request (some request) == none
#guard approve { account with nonce := 8 } request (some request) == none
#guard approve { account with address := 1 } request (some request) == none
#guard approve { account with balance := account.balance - 1 } request (some request) == none
#guard approve { account with baseFee := request.cap + 1 } request (some request) == none
#guard approve account { request with amount := 1 } (some request) == none
#guard approve account { request with cap := 2000000000 } (some request) == none
#guard approve account { request with recipient := 1 } (some request) == none
#guard !valid { request with tip := request.cap + 1 }
#guard !valid { request with nonce := 2^64 - 1 }
#guard !valid { request with recipient := 2^160 }

private def raw : ByteArray := hex
  "02f87483aa36a707843b9aca0084b2d05e00825208943535353535353535353535353535353535353535872386f26fc1000080c001a082cbe27369d72c7fb8cd8a5a47fb06ebd49b7a330b1fde3c62c9e3cee02122c2a0282acc8575762d197fcae76e5a6e2e5e4868fe8e47afa45202444198a804d35f"
private def expected := "5c5e7bb4c0751a5e889f35a6600c6e619ca93e2ab4a523a988a43426c24c1bba"

private def signFixture : Option TxSign.Signed := do
  let t := Secp.BaseTable.build ()
  let kp ← Sign.KeyPair.ofSecret t
    0x4646464646464646464646464646464646464646464646464646464646464646
  let tx ← approve account request (some request)
  (TxSign.signTransaction (Risk.dangerouslyAccept .variableTimeSigning) t kp tx).toOption

#guard signFixture.map (fun out => (out.raw.data, toHex out.hash)) == some (raw.data, expected)
#guard toHex (Tx.signingHash request.transaction) ==
  "aaebd691f49532e09743cd7516ecad0c11e800c15053c4f6cf49926e4e12798d"

private def inspect := checkRaw Keccak.dangerouslyAcceptUnverified
  SecpRecovery.dangerouslyAcceptUnverified

#guard (inspect request raw).map toHex == some expected
#guard (inspect { request with sender := 1 } raw).isNone
#guard (inspect { request with amount := 1 } raw).isNone
#guard (inspect { request with network := 1 } raw).isNone
#guard (inspect { request with tip := 0 } raw).isNone
#guard (inspect request (raw.push 0)).isNone
#guard (inspect request (raw.set! 6 1)).isNone
#guard (inspect request (Tx.signedRaw request.transaction ⟨0, 1, 0⟩)).isNone
#guard (inspect request (Tx.signedRaw request.transaction ⟨1, Secp256k1.n - 1, 0⟩)).isNone
#guard (inspect request ⟨Array.replicate 257 0⟩).isNone

private def response (result : String) : String :=
  "{\"jsonrpc\":\"2.0\",\"id\":17,\"result\":\"" ++ result ++ "\"}"
private def readFixture := readTransfer Keccak.dangerouslyAcceptUnverified
  SecpRecovery.dangerouslyAcceptUnverified request 17
private def body := response ("0x" ++ toHex raw)

#guard (readFixture (hex expected) body).map ByteArray.data == some raw.data
#guard (readFixture (hex expected |>.set! 0 0) body).isNone
#guard (rawResult 18 body).isNone
#guard (rawResult 17 (response "0x2")).isNone
#guard (rawResult 17 (response "0xzz")).isNone
#guard (rawResult 17 (response "02")).isNone
#guard (rawResult 17 "{\"jsonrpc\":\"2.0\",\"id\":17,\"id\":17,\"result\":\"0x02\"}").isNone
#guard (rawResult 17 "{\"jsonrpc\":\"2.0\",\"id\":17,\"error\":null,\"result\":\"0x02\"}").isNone
#guard (rawResult 17 "{\"jsonrpc\":\"2.0\",\"id\":17,\"result\":null}").isNone

/-- Exercise the same path after native compilation, with no external input. -/
def smoke : Bool :=
  match signFixture with
  | none => false
  | some signed =>
    let wire := response ("0x" ++ toHex signed.raw)
    signed.raw.data == raw.data && toHex signed.hash == expected &&
      (readFixture (hex expected) wire).map ByteArray.data == some raw.data &&
      (readFixture (hex expected |>.set! 0 0) wire).isNone &&
      (approve account request none).isNone
end EthereumWallet.Sepolia.Tests

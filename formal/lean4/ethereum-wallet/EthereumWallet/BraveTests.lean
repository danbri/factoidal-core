import EthereumWallet.SepoliaReplay

/-! #1722. Public output data from Brave's GetSignedTransactionAndHash
at brave/brave-core a173236a60802651b331c15223f02393f77618e2.
The rows give nonce, value, gas limit, tip, cap, signed envelope and hash.
No key, RPC or transaction generation. These historical chain-4 vectors
must pass generic decoding but must never pass Sepolia admission. -/
namespace EthereumWallet.BraveTests
open EVMCleanroom EVMCleanroom.Precompiles Sepolia

private def rows := (include_str "../vectors/brave-type2.txt").trimAscii.toString.splitOn "\n"

-- Independently checked by scripts/differential/brave-type2.mjs.
private def sender : Nat := 0xfe3b557e8fb62b89f4916b721be55ceb828dbd73

private def check (recover : Bool) (line : String) : Option Unit := do
  let [nonce, amount, gas, tip, cap, raw, digest] := line.splitOn " " | none
  let r : Request := ⟨chainId, sender, 0xaaaa, ← nonce.toNat?, ← amount.toNat?,
    ← tip.toNat?, ← cap.toNat?⟩
  let expected := {r.transaction with chainId := some 4, gasLimit := ← gas.toNat?}
  let bytes ← ofHex? raw
  let d ← (SignedTransaction.decode bytes.data).toOption
  let (tx, sig, payload) := TxDecode.ofDecoded d
  guard (tx == expected && payload == (Tx.signingPayload expected).data)
  guard ((Tx.signedRaw expected sig).data == bytes.data)
  guard (toHex (Secp.keccak256 bytes) == digest)
  let k := Keccak.dangerouslyAcceptUnverified
  let c := SecpRecovery.dangerouslyAcceptUnverified
  let target : Replay.Expected := ⟨← ofHex? digest, sender, r.recipient, r.amount⟩
  guard (Replay.transferBytes k c target bytes).isNone
  if recover then
    let address ← (SignedTransaction.recover k c d).toOption
    guard (address == sender)

#guard rows.length == 10 && rows.all (fun line => (check false line).isSome)

def smoke : Bool :=
  rows.length == 10 && rows.all (fun line => (check true line).isSome)

end EthereumWallet.BraveTests

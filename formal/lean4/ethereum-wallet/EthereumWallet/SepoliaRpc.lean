import EthereumWallet.Sepolia
import EthereumWallet.Eip712.Json

/-! Read-only JSON-RPC response checks for #1722. No transport. -/
namespace EthereumWallet.Sepolia
open EVMCleanroom

/-- Only accept a success for this numeric request id. The parser refuses
duplicate keys. Limit a plain transfer response before parsing JSON. -/
def rpcResult (limit : Nat) (id : UInt64) (body : String) : Option Eip712.Json := do
  guard (body.utf8ByteSize ≤ limit)
  let j ← (Eip712.parseJson body).toOption
  let some (.str "2.0") := j.get? "jsonrpc" | none
  let some (.num digits) := j.get? "id" | none
  guard (digits == (toString id).toList && (j.get? "error").isNone)
  j.get? "result"

def rawResult (id : UInt64) (body : String) : Option ByteArray := do
  let .str s ← rpcResult 2048 id body | none
  guard (s.startsWith "0x" && s.utf8ByteSize ≤ 514 && s.utf8ByteSize > 2)
  Precompiles.ofHex? (s.drop 2).toString

/-- A provider may return another valid transaction. Check the requested
hash as well as the request id, fields and signer before returning bytes. -/
def readTransfer (k : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (r : Request) (id : UInt64) (expectedHash : ByteArray) (body : String) : Option ByteArray := do
  guard (expectedHash.size == 32)
  let raw ← rawResult id body
  let actual ← checkRaw k c r raw
  guard (actual.data == expectedHash.data)
  return raw

theorem rawResult_bound (id : UInt64) (body : String) (h : 2048 < body.utf8ByteSize) :
    rawResult id body = none := by
  have halt : rpcResult 2048 id body = none := by
    simp [rpcResult, show ¬ body.utf8ByteSize ≤ 2048 from Nat.not_le.mpr h, guard]
  simp [rawResult, halt]

#print axioms rawResult_bound
end EthereumWallet.Sepolia

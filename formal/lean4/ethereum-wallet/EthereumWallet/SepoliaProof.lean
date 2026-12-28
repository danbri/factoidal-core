import EthereumWallet.SepoliaReplay
import EVMCleanroom.WitnessAdmission

/-! Optional account evidence for #1722. The state roots are supplied by the
captured headers. No consensus, header authentication or storage reads. -/
namespace EthereumWallet.Sepolia.Replay
open EVMCleanroom

def proofNodes (j : Eip712.Json) (key : String) : Option (Array (Array UInt8)) := do
  let some (.arr nodes) := j.get? key | none
  guard (nodes.length ≤ MPT.maxProofNodes)
  let mut proof := #[]
  for item in nodes do
    let .str s := item | none
    guard (s.startsWith "0x" && s.utf8ByteSize > 2 && s.utf8ByteSize % 2 == 0 &&
      s.utf8ByteSize ≤ 2 + 2*MPT.maxNodeBytes)
    proof := proof.push (← Precompiles.ofHex? (s.drop 2).toString).data
  return proof

abbrev Account := CallTransaction.WitnessAccount

def checkedPath (k : Keccak.Acceptance) (root : Array UInt8)
    (input : WitnessAdmission.AccountInput) (validate : Option (Array UInt8) → Option Account) :
    Option Account :=
  match MPT.lookup k root (WitnessAdmission.accountKey k input.address) input.accountProof with
  | .error _ => none
  | .ok value => validate value

theorem checkedPath_success {k root input validate account}
    (h : checkedPath k root input validate = some account) :
    ∃ value, validate value = some account ∧
      ((root = MPT.emptyRoot k ∧ value = none) ∨ MPT.Path k (.hash root true)
        (MPT.nibbles (WitnessAdmission.accountKey k input.address)) value) := by
  unfold checkedPath at h
  split at h
  · contradiction
  · rename_i value found
    exact ⟨value, h, (MPT.lookup_success _ _ _ _ _ found).2⟩

/-- Present leaves bind both commitments. For a missing account, clients
can report either zero or the empty commitments. Neither represents a leaf. -/
def checkAccount (k : Keccak.Acceptance) (root : ByteArray) (address balance : Nat)
    (nonce : Option Nat) (j : Eip712.Json) : Option Account := do
  guard (Secp.bytesToNat (← fixedData j "address" 20) == address)
  let some (.arr []) := j.get? "storageProof" | none
  let codeHash := (← fixedData j "codeHash" 32).data
  let storageHash := (← fixedData j "storageHash" 32).data
  let claimedNonce ← quantity j "nonce"
  guard ((← quantity j "balance") == balance && nonce.all (· == claimedNonce))
  let input : WitnessAdmission.AccountInput := ⟨address, #[], ← proofNodes j "accountProof", []⟩
  let _ ← (WitnessAdmission.preflight root.data [input]).toOption
  checkedPath k root.data input fun value => do
    let account ← (WitnessAdmission.accountFromProof k input value).toOption
    guard (account.balance == balance && account.nonce == claimedNonce)
    match value with
    | some raw =>
      let leaf ← (WitnessAdmission.readAccount raw).toOption
      guard (codeHash == leaf.codeHash && storageHash == leaf.storageRoot)
    | none =>
      let zero := Array.replicate 32 (0 : UInt8)
      guard ((codeHash == zero || codeHash == MPT.hashBytes k #[]) &&
        (storageHash == zero || storageHash == MPT.emptyRoot k))
    return account

#print axioms checkedPath_success
end EthereumWallet.Sepolia.Replay

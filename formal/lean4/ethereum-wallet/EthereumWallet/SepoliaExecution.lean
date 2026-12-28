import EthereumWallet.SepoliaInclusion

/-! Conditional execution for #1722. This narrow profile runs an empty-data
type-2 transfer with no executable code. No block or fork validation. -/
namespace EthereumWallet.Sepolia.Replay
open EVMCleanroom

structure Pair where
  root : ByteArray
  sender : Account
  recipient : Account

structure Prestate extends Pair where
  beneficiary : Account

def provedAccount (k : Keccak.Acceptance) (root : ByteArray) (address : Nat)
    (j : Eip712.Json) : Option Account := do
  checkAccount k root address (← quantity j "balance") none j

/-- For later slots the intermediate root must be supplied separately.
Its relationship to the preceding transactions is a host assumption. -/
def intermediate (k : Keccak.Acceptance) (r : Request) (miner : Nat)
    (j : Eip712.Json) : Option Prestate := do
  let root ← fixedData j "stateRoot" 32
  let sender ← provedAccount k root r.sender (← j.get? "sender")
  let recipient ← provedAccount k root r.recipient (← j.get? "recipient")
  let beneficiary ← provedAccount k root miner (← j.get? "beneficiary")
  return {root, sender, recipient, beneficiary}

/-- The empty-code transfer cannot read BLOBBASEFEE. One is the minimum
positive value required by the Cancun context, not a header observation. -/
def executionContext (block : Eip712.Json) (inclusion : Inclusion) :
    Option CallTransaction.BlockContext := do
  let coinbase := Secp.bytesToNat (← fixedData block "miner" 20)
  let gasLimit ← quantity block "gasLimit"
  let gasUsed ← quantity block "gasUsed"
  guard (inclusion.cumulative ≤ gasUsed && gasUsed ≤ gasLimit)
  return {
    chainId, coinbase, number := ← quantity block "number",
    timestamp := ← quantity block "timestamp", gasLimit, gasUsedBefore := inclusion.previous,
    baseFee := ← quantity block "baseFeePerGas",
    prevRandao := Secp.bytesToNat (← fixedData block "mixHash" 32), blobBaseFee := 1 }

def sameAccount (world : World.TxWorld) (expected : Account) : Bool :=
  let actual := TransactionList.refreshWitness world expected
  decide (actual.present = expected.present ∧ actual.balance = expected.balance ∧
    actual.nonce = expected.nonce ∧ actual.code = expected.code)

def matchesExecution (result : CallTransaction.Result) (post : Pair)
    (cumulative gas price fee : Nat) (success : Bool) : Bool :=
  decide (result.receiptStatus = success ∧ result.logs = [] ∧
    result.cumulativeGasUsed = cumulative ∧ result.charge.used = gas ∧
    result.effectiveGasPrice = price ∧ result.charge.tip + result.charge.burned = fee ∧
    sameAccount result.world post.sender = true ∧ sameAccount result.world post.recipient = true)

def checkedRun (request : CallTransaction.Request) (post : Pair)
    (cumulative gas price fee : Nat) (success : Bool) : Option CallTransaction.Result :=
  match CallTransaction.run request with
  | .executed result =>
    if matchesExecution result post cumulative gas price fee success then some result else none
  | _ => none

theorem checkedRun_executed {request post cumulative gas price fee success result}
    (h : checkedRun request post cumulative gas price fee success = some result) :
    CallTransaction.run request = .executed result ∧ result.receiptStatus = success ∧
    result.charge.tip + result.charge.burned = fee ∧
    sameAccount result.world post.sender = true ∧ sameAccount result.world post.recipient = true := by
  unfold checkedRun at h
  split at h
  · rename_i out ran
    split at h
    · rename_i matched
      cases Option.some.inj h
      unfold matchesExecution at matched
      obtain ⟨status, _, _, _, _, paid, sender, recipient⟩ := of_decide_eq_true matched
      exact ⟨ran, status, paid, sender, recipient⟩
    · contradiction
  · contradiction

/-- The outer reader has already matched every signed field to the expected
transfer. Independently admit the same raw bytes for execution. Exclude
reserved low addresses and overlapping beneficiaries from this profile. -/
def execute (k : Keccak.Acceptance) (c : SecpRecovery.Acceptance) (raw : ByteArray)
    (block : CallTransaction.BlockContext) (pre : Prestate) (post : Pair)
    (cumulative price fee : Nat) (success : Bool) : Option CallTransaction.Result := do
  let entry ← (SignedTransaction.admitEntry k c ⟨raw.data, 64⟩).toOption
  let tx := entry.tx
  guard (block.chainId == chainId && tx.kind == 2 && tx.gasLimit ≥ transferGas &&
    tx.data.isEmpty && tx.accessList.isEmpty && !tx.create && tx.value > 0 &&
    tx.sender ≥ 65536 && tx.to ≥ 65536 && tx.sender == pre.sender.address &&
    tx.to == pre.recipient.address && block.coinbase == pre.beneficiary.address &&
    tx.sender == post.sender.address && tx.to == post.recipient.address)
  let witnesses := [pre.sender, pre.recipient, pre.beneficiary]
  guard (witnesses.all (fun w => w.code.isEmpty && w.storage.isEmpty))
  checkedRun {
    fork := .cancun, fuel := entry.fuel, tx, block, witnesses,
    keccakAcceptance := some k } post cumulative transferGas price fee success

#print axioms checkedRun_executed
end EthereumWallet.Sepolia.Replay

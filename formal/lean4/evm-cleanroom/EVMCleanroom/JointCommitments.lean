import EVMCleanroom.SparseSettlement
import EVMCleanroom.OrderedCommitments

/-! Restricted Cancun commitment binding. One execution supplies every
    commitment. No canonical-parent, block-prelude or consensus verdict. -/
namespace EVMCleanroom.JointCommitments

structure Checked (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (accounts : List WitnessAdmission.AccountInput)
    (entries : List SignedTransaction.RawEntry) where
  execution : TransactionList.Result
  stateRoot : Array UInt8
  roots : OrderedCommitments.Roots
  ran : SignedTransaction.run a c parent child accounts entries = .accepted execution
  projected : SparseSettlement.project a (HeaderRLP.field parent 3) accounts
    execution.finalWitnesses execution.storageResets = .ok stateRoot
  computed : OrderedCommitments.compute a entries execution = .ok roots
  stateMatches : stateRoot = HeaderRLP.field child 3
  txMatches : roots.transactions = HeaderRLP.field child 4
  receiptMatches : roots.receipts = HeaderRLP.field child 5
  bloomMatches : roots.logsBloom = HeaderRLP.field child 6

inductive Refusal where
  | prior (result : TransactionList.Outcome)
  | projection (error : SparseReplace.Error)
  | ordered (error : OrderedCommitments.Error)
  | stateRootMismatch

/-- Execute once; never expose a partially checked commitment on refusal. -/
def run (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (accounts : List WitnessAdmission.AccountInput)
    (entries : List SignedTransaction.RawEntry) :
    Except Refusal (Checked a c parent child accounts entries) :=
  match h : SignedTransaction.run a c parent child accounts entries with
  | .rejected index why => .error (.prior (.rejected index why))
  | .indeterminate index why => .error (.prior (.indeterminate index why))
  | .accepted execution =>
    match hp : SparseSettlement.project a (HeaderRLP.field parent 3) accounts
        execution.finalWitnesses execution.storageResets with
    | .error e => .error (.projection e)
    | .ok stateRoot =>
      if hs : stateRoot = HeaderRLP.field child 3 then
        match hc : OrderedCommitments.compute a entries execution with
        | .error e => .error (.ordered e)
        | .ok roots =>
          if ht : roots.transactions = HeaderRLP.field child 4 then
            if hr : roots.receipts = HeaderRLP.field child 5 then
              if hb : roots.logsBloom = HeaderRLP.field child 6 then
                .ok ⟨execution, stateRoot, roots, h, hp, hc, hs, ht, hr, hb⟩
              else .error (.ordered .logsBloomMismatch)
            else .error (.ordered .receiptRootMismatch)
          else .error (.ordered .transactionRootMismatch)
      else .error .stateRootMismatch

/-- Kind: checked executable linkage.
Says: the single signed execution supplies both projections and all four child commitments.
Does not say: the restricted execution is a full Ethereum block transition. -/
theorem checked_source (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (accounts : List WitnessAdmission.AccountInput)
    (entries : List SignedTransaction.RawEntry) (out : Checked a c parent child accounts entries) :
    SignedTransaction.run a c parent child accounts entries = .accepted out.execution ∧
    SparseSettlement.project a (HeaderRLP.field parent 3) accounts
      out.execution.finalWitnesses out.execution.storageResets = .ok out.stateRoot ∧
    OrderedCommitments.compute a entries out.execution = .ok out.roots ∧
    out.stateRoot = HeaderRLP.field child 3 ∧
    out.roots.transactions = HeaderRLP.field child 4 ∧
    out.roots.receipts = HeaderRLP.field child 5 ∧
    out.roots.logsBloom = HeaderRLP.field child 6 :=
  ⟨out.ran, out.projected, out.computed, out.stateMatches, out.txMatches,
    out.receiptMatches, out.bloomMatches⟩

#print axioms checked_source
end EVMCleanroom.JointCommitments

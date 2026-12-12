import EVMCleanroom.JointCommitments

/-! Development-only proofs about the actual post-transaction withdrawal
credit path. No runtime import of this module is required. -/
namespace EVMCleanroom.JointCommitments

/-- Kind: executable refusal.
Says: after valid withdrawal encoding, an unavailable recipient witness
returns unavailable, rather than treating missing evidence as absence.
Does not say: the recipient is absent from the Ethereum state. -/
theorem credit_one_missing_refused (state : WithdrawalState) (w : Withdrawal)
    (encoded : Array UInt8) (hb : withdrawalBytes w = .ok encoded)
    (hf : state.witnesses.find? (fun account =>
      account.address == HeaderRLP.readNat #[w.address] 0) = none) :
    creditOne state w = .error .withdrawalStateUnavailable := by
  simp [creditOne, hb, hf] <;> rfl

/-- Kind: executable refusal.
Says: a found but invalid admitted record cannot be credited.
Does not say: the lookup authenticates an Ethereum account. -/
theorem credit_one_invalid_old_refused (state : WithdrawalState) (w : Withdrawal)
    (encoded : Array UInt8) (old : CallTransaction.WitnessAccount)
    (hb : withdrawalBytes w = .ok encoded)
    (hf : state.witnesses.find? (fun account =>
      account.address == HeaderRLP.readNat #[w.address] 0) = some old)
    (hv : old.validAuthenticated = false) :
    creditOne state w = .error .withdrawalStateUnavailable := by
  cases hn : (creditRecord old w.amount).validAuthenticated <;>
    simp [creditOne, hb, hf, hv, hn] <;> rfl

/-- Kind: executable refusal.
Says: crediting an admitted record refuses if the resulting record is invalid.
Does not say: every such refusal is a protocol-invalid withdrawal. -/
theorem credit_one_invalid_next_refused (state : WithdrawalState) (w : Withdrawal)
    (encoded : Array UInt8) (old : CallTransaction.WitnessAccount)
    (hb : withdrawalBytes w = .ok encoded)
    (hf : state.witnesses.find? (fun account =>
      account.address == HeaderRLP.readNat #[w.address] 0) = some old)
    (hv : old.validAuthenticated = true)
    (hn : (creditRecord old w.amount).validAuthenticated = false) :
    creditOne state w = .error .withdrawalStateUnavailable := by
  simp [creditOne, hb, hf, hv, hn] <;> rfl

/-- Kind: executable update equation.
Says: under successful wire and record admission, the recipient records
receive the exact credit, other records are unchanged, and an absent
recipient acquires a reset only if not already present in the reset list.
Does not say: the witness inventory is unique, authenticated, or complete;
those are separate obligations on the caller. -/
theorem credit_one_admitted (state : WithdrawalState) (w : Withdrawal)
    (encoded : Array UInt8) (old : CallTransaction.WitnessAccount)
    (hb : withdrawalBytes w = .ok encoded)
    (hf : state.witnesses.find? (fun account =>
      account.address == HeaderRLP.readNat #[w.address] 0) = some old)
    (hv : old.validAuthenticated = true)
    (hn : (creditRecord old w.amount).validAuthenticated = true) :
    creditOne state w = .ok {
      witnesses := state.witnesses.map (fun account =>
        if account.address == HeaderRLP.readNat #[w.address] 0 then
          creditRecord account w.amount else account)
      resets := if !old.present && !state.resets.contains (HeaderRLP.readNat #[w.address] 0) then
        HeaderRLP.readNat #[w.address] 0 :: state.resets else state.resets } := by
  simp [creditOne, hb, hf, hv, hn] <;> rfl

#print axioms credit_one_missing_refused
#print axioms credit_one_invalid_old_refused
#print axioms credit_one_invalid_next_refused
#print axioms credit_one_admitted

end EVMCleanroom.JointCommitments

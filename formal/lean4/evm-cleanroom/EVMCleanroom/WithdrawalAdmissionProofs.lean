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


/-- Kind: executable resource refusal.
Says: the settlement entry refuses an oversized withdrawal inventory.
Does not say: this local bound by itself establishes block validity. -/
theorem settle_withdrawal_count_refused (execution : TransactionList.Result)
    (ws : List Withdrawal) (h : TransactionList.countFits 16 ws = false) :
    settleWithdrawals execution ws = .error .withdrawalStateUnavailable := by
  simp [settleWithdrawals, h] <;> rfl

/-- Kind: executable resource refusal.
Says: the settlement entry refuses an oversized final witness inventory.
Does not say: witness availability is a consensus rule. -/
theorem settle_witness_count_refused (execution : TransactionList.Result)
    (ws : List Withdrawal)
    (h : TransactionList.countFits CallTransaction.maxAccounts execution.finalWitnesses = false) :
    settleWithdrawals execution ws = .error .withdrawalStateUnavailable := by
  simp [settleWithdrawals, h] <;> rfl

/-- Kind: executable resource refusal.
Says: the settlement entry refuses an oversized storage reset inventory.
Does not say: the reset inventory is a complete state transition. -/
theorem settle_reset_count_refused (execution : TransactionList.Result)
    (ws : List Withdrawal)
    (h : TransactionList.countFits TransactionList.maxTransactions execution.storageResets = false) :
    settleWithdrawals execution ws = .error .withdrawalStateUnavailable := by
  simp [settleWithdrawals, h] <;> rfl

/-- Kind: executable admission refusal.
Says: duplicate final witness addresses cannot reach the credit fold.
Does not say: uniqueness is sufficient for authentication. -/
theorem settle_duplicate_refused (execution : TransactionList.Result)
    (ws : List Withdrawal)
    (hw : TransactionList.countFits 16 ws = true)
    (ha : TransactionList.countFits CallTransaction.maxAccounts execution.finalWitnesses = true)
    (hr : TransactionList.countFits TransactionList.maxTransactions execution.storageResets = true)
    (hd : ¬ (execution.finalWitnesses.map (·.address)).Nodup) :
    settleWithdrawals execution ws = .error .withdrawalStateUnavailable := by
  simp [settleWithdrawals, hw, ha, hr, hd] <;> rfl

/-- Kind: executable composition equation.
Says: bounded unique input uses the actual ordered credit fold with the
signed execution's final witnesses and resets as its initial accumulator.
Does not say: the signed result was authenticated or the credits conform
to every normative Ethereum rule. -/
theorem settle_admitted_fold (execution : TransactionList.Result)
    (ws : List Withdrawal)
    (hw : TransactionList.countFits 16 ws = true)
    (ha : TransactionList.countFits CallTransaction.maxAccounts execution.finalWitnesses = true)
    (hr : TransactionList.countFits TransactionList.maxTransactions execution.storageResets = true)
    (hd : (execution.finalWitnesses.map (·.address)).Nodup) :
    settleWithdrawals execution ws =
      ws.foldlM creditOne { witnesses := execution.finalWitnesses, resets := execution.storageResets } := by
  simp [settleWithdrawals, hw, ha, hr, hd] <;> rfl

/-- Kind: executable composition refusal.
Says: for admitted input, a failure of the first credit is the settlement
result, independent of the remaining withdrawal values.
Does not say: a refused witness is a protocol-invalid block. -/
theorem settle_head_credit_refused (execution : TransactionList.Result)
    (w : Withdrawal) (ws : List Withdrawal) (e : BlockHashRefusal)
    (hw : TransactionList.countFits 16 (w :: ws) = true)
    (ha : TransactionList.countFits CallTransaction.maxAccounts execution.finalWitnesses = true)
    (hr : TransactionList.countFits TransactionList.maxTransactions execution.storageResets = true)
    (hd : (execution.finalWitnesses.map (·.address)).Nodup)
    (hf : creditOne { witnesses := execution.finalWitnesses, resets := execution.storageResets } w = .error e) :
    settleWithdrawals execution (w :: ws) = .error e := by
  rw [settle_admitted_fold execution (w :: ws) hw ha hr hd]
  simp [List.foldlM, hf] <;> rfl

#print axioms settle_withdrawal_count_refused
#print axioms settle_witness_count_refused
#print axioms settle_reset_count_refused
#print axioms settle_duplicate_refused
#print axioms settle_admitted_fold
#print axioms settle_head_credit_refused

end EVMCleanroom.JointCommitments

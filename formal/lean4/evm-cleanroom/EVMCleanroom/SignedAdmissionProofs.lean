import EVMCleanroom.SignedTransaction

/-!
# Ordered raw admission: prefix and refusal linkage

Proof-only module over the actual signed executable. Local resource refusal
is not Ethereum consensus invalidity. No assertion of full decoder or
cryptographic refinement is made here.
-/

namespace EVMCleanroom.SignedTransaction

/-- Kind: executable admission linkage.
Says: a decoder error is the exact admission error; recovery is not entered.
Does not say: the decoder implements all normative envelope rules. -/
theorem decode_failure_admission (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (raw : RawEntry) (e : Failure) (h : decode raw.raw = .error e) :
    admitEntry a c raw = .error e := by
  simp only [admitEntry, h]

/-- Kind: executable failure linkage.
Says: the loop reports a first-step failure at its actual cursor index,
independently of the contents of the remaining entries.
Does not say: every failure is a consensus-invalid transaction. -/
theorem loop_first_failure (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (input : TransactionList.Input) (fees : Nat × Nat) (cursor : TransactionList.Cursor)
    (raw : RawEntry) (rest : List RawEntry) (e : TransactionList.Failure)
    (h : runOne a c input fees cursor raw = .error e) :
    loop a c input fees cursor (raw :: rest) =
      .error { index := cursor.index, reason := e } := by
  simp only [loop, h]

/-- Kind: executable composition.
Says: a successful prefix supplies exactly the cursor used for the suffix.
Does not say: the loop refines an independent EELS transition model. -/
theorem loop_append_success (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (input : TransactionList.Input) (fees : Nat × Nat)
    (start finish : TransactionList.Cursor) (initialEntries rest : List RawEntry)
    (h : loop a c input fees start initialEntries = .ok finish) :
    loop a c input fees start (initialEntries ++ rest) =
      loop a c input fees finish rest := by
  induction initialEntries generalizing start with
  | nil =>
    simp only [loop] at h
    cases h
    rfl
  | cons raw remaining ih =>
    cases hs : runOne a c input fees start raw with
    | error e =>
      simp only [loop, hs] at h
      cases h
    | ok next =>
      simp only [loop, hs] at h
      simp only [List.cons_append, loop, hs]
      exact ih next h

/-- Kind: executable failure composition.
Says: a decoder failure after any successful prefix retains the exact
indexed failure of the first failing raw entry.
Does not say: successful prefixes exist for all fork-valid transactions. -/
theorem loop_prefix_decode_failure (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (input : TransactionList.Input) (fees : Nat × Nat)
    (start finish : TransactionList.Cursor) (initialEntries rest : List RawEntry)
    (raw : RawEntry) (e : Failure)
    (hp : loop a c input fees start initialEntries = .ok finish)
    (hd : decode raw.raw = .error e) :
    loop a c input fees start (initialEntries ++ (raw :: rest)) =
      .error { index := finish.index, reason := failure e } := by
  rw [loop_append_success a c input fees start finish initialEntries (raw :: rest) hp]
  exact loop_first_failure a c input fees finish raw rest (failure e)
    (refused_entry a c input fees finish raw e (decode_failure_admission a c raw e hd))

/-- Kind: executable refusal classification.
Says: the actual loop preserves a local transport refusal as indeterminate,
even after a successful prefix (including the empty prefix).
Does not say: the local resource limit is a consensus limit. -/
theorem loop_prefix_resource_refusal (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (input : TransactionList.Input) (fees : Nat × Nat)
    (start finish : TransactionList.Cursor) (initialEntries rest : List RawEntry)
    (raw : RawEntry)
    (hp : loop a c input fees start initialEntries = .ok finish)
    (hd : decode raw.raw = .error .resourceLimit) :
    loop a c input fees start (initialEntries ++ (raw :: rest)) =
      .error { index := finish.index, reason := .indeterminate (.frame .resourceLimit) } := by
  exact loop_prefix_decode_failure a c input fees start finish initialEntries rest raw .resourceLimit hp hd

#print axioms decode_failure_admission
#print axioms loop_first_failure
#print axioms loop_append_success
#print axioms loop_prefix_decode_failure
#print axioms loop_prefix_resource_refusal

/-- Kind: executable failure composition.
Says: once the actual ordered loop fails, appending any later raw entries
preserves the same indexed failure.
Does not say: every failed transition is consensus-invalid. -/
theorem loop_append_failure (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (input : TransactionList.Input) (fees : Nat × Nat)
    (start : TransactionList.Cursor) (initialEntries rest : List RawEntry)
    (f : TransactionList.IndexedFailure)
    (h : loop a c input fees start initialEntries = .error f) :
    loop a c input fees start (initialEntries ++ rest) = .error f := by
  induction initialEntries generalizing start with
  | nil =>
    simp only [loop] at h
    cases h
  | cons raw remaining ih =>
    cases hs : runOne a c input fees start raw with
    | error e =>
      simp only [loop, hs] at h
      simp only [List.cons_append, loop, hs]
      exact h
    | ok next =>
      simp only [loop, hs] at h
      simp only [List.cons_append, loop, hs]
      exact ih next h

/-- Kind: executable admission linkage.
Says: after a successful decode, failure of actual recovery is the admission
failure for both calls and creations.
Does not say: the curve implementation refines the normative recovery relation. -/
theorem admit_recovery_failure (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (raw : RawEntry) (d : Decoded) (e : Failure)
    (hd : decode raw.raw = .ok d) (hr : recover a c d = .error e) :
    admitEntry a c raw = .error e := by
  cases ht : d.to with
  | none => exact admit_creation_refused a c raw d e hd ht hr
  | some dest =>
    calc
      admitEntry a c raw = callEntry a c d raw.fuel := by
        simp only [admitEntry, hd, executionEntry, ht]
      _ = .error e := by
        delta callEntry
        simp only [hr]

/-- Kind: executable failure composition.
Says: recovery failure after a successful ordered prefix retains its exact
mapped failure and actual cursor index, irrespective of the suffix.
Does not say: all valid signed envelopes decode and recover successfully. -/
theorem loop_prefix_recovery_failure (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (input : TransactionList.Input) (fees : Nat × Nat)
    (start finish : TransactionList.Cursor) (initialEntries rest : List RawEntry)
    (raw : RawEntry) (d : Decoded) (e : Failure)
    (hp : loop a c input fees start initialEntries = .ok finish)
    (hd : decode raw.raw = .ok d) (hr : recover a c d = .error e) :
    loop a c input fees start (initialEntries ++ (raw :: rest)) =
      .error { index := finish.index, reason := failure e } := by
  rw [loop_append_success a c input fees start finish initialEntries (raw :: rest) hp]
  exact loop_first_failure a c input fees finish raw rest (failure e)
    (refused_entry a c input fees finish raw e (admit_recovery_failure a c raw d e hd hr))

/-- Kind: executable refusal classification.
Says: arithmetic refusal during actual recovery is indeterminate, not invalid.
Does not say: the arithmetic implementation cannot refuse a valid signature. -/
theorem loop_prefix_arithmetic_refusal (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (input : TransactionList.Input) (fees : Nat × Nat)
    (start finish : TransactionList.Cursor) (initialEntries rest : List RawEntry)
    (raw : RawEntry) (d : Decoded)
    (hp : loop a c input fees start initialEntries = .ok finish)
    (hd : decode raw.raw = .ok d) (hr : recover a c d = .error .arithmeticRefusal) :
    loop a c input fees start (initialEntries ++ (raw :: rest)) =
      .error { index := finish.index, reason := .indeterminate (.unsupported "secp-arithmetic-refusal") } := by
  exact loop_prefix_recovery_failure a c input fees start finish initialEntries rest raw d .arithmeticRefusal hp hd hr

/-- Kind: executable refusal classification.
Says: the actual loop maps an invalid-signature recovery result to rejection.
Does not say: the recovery routine never misclassifies a normative signature. -/
theorem loop_prefix_invalid_signature (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (input : TransactionList.Input) (fees : Nat × Nat)
    (start finish : TransactionList.Cursor) (initialEntries rest : List RawEntry)
    (raw : RawEntry) (d : Decoded)
    (hp : loop a c input fees start initialEntries = .ok finish)
    (hd : decode raw.raw = .ok d) (hr : recover a c d = .error .invalidSignature) :
    loop a c input fees start (initialEntries ++ (raw :: rest)) =
      .error { index := finish.index, reason := .rejected "invalid-signature" } := by
  exact loop_prefix_recovery_failure a c input fees start finish initialEntries rest raw d .invalidSignature hp hd hr

#print axioms loop_append_failure
#print axioms admit_recovery_failure
#print axioms loop_prefix_recovery_failure
#print axioms loop_prefix_arithmetic_refusal
#print axioms loop_prefix_invalid_signature

/-- Kind: executable public resource contract.
Says: the actual signed runner refuses an excessive entry count without
returning an accepted partial state or assigning a transaction index.
Does not say: this local count cap is a consensus rule. -/
theorem run_count_refusal (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (accounts : List WitnessAdmission.AccountInput)
    (entries : List RawEntry)
    (hc : TransactionList.countFits TransactionList.maxTransactions entries = false) :
    run a c parent child accounts entries = .indeterminate none (.frame .resourceLimit) := by
  simp [run, hc]

/-- Kind: executable public resource contract.
Says: with the count admitted, an excessive total reserved fuel is a
non-indexed resource refusal, before witness admission.
Does not say: reserved fuel measures actual Ethereum gas. -/
theorem run_fuel_refusal (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (accounts : List WitnessAdmission.AccountInput)
    (entries : List RawEntry)
    (hc : TransactionList.countFits TransactionList.maxTransactions entries = true)
    (hf : entries.foldl (fun acc e => acc + e.fuel) 0 > TransactionList.maxReservedFuel) :
    run a c parent child accounts entries = .indeterminate none (.frame .resourceLimit) := by
  simp [run, hc, hf]

/-- Kind: executable public resource contract.
Says: aggregate raw bytes above the local bound refuse before witness admission.
Does not say: the bytes are an Ethereum-invalid list. -/
theorem run_raw_bytes_refusal (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (accounts : List WitnessAdmission.AccountInput)
    (entries : List RawEntry)
    (hc : TransactionList.countFits TransactionList.maxTransactions entries = true)
    (hf : ¬ entries.foldl (fun acc e => acc + e.fuel) 0 > TransactionList.maxReservedFuel)
    (hb : entries.foldl (fun acc e => acc + e.raw.size) 0 > TransactionList.maxInputBytes) :
    run a c parent child accounts entries = .indeterminate none (.frame .resourceLimit) := by
  simp [run, hc, hf, hb]

/-- Kind: executable public authentication linkage.
Says: after raw resource admission, the actual failure of authentication
against the supplied parent's field 3 is the public indeterminate outcome.
Does not say: the supplied parent is a canonical-chain header. -/
theorem run_witness_refusal (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (accounts : List WitnessAdmission.AccountInput)
    (entries : List RawEntry) (err : WitnessAdmission.Error)
    (hc : TransactionList.countFits TransactionList.maxTransactions entries = true)
    (hf : ¬ entries.foldl (fun acc e => acc + e.fuel) 0 > TransactionList.maxReservedFuel)
    (hb : ¬ entries.foldl (fun acc e => acc + e.raw.size) 0 > TransactionList.maxInputBytes)
    (ha : WitnessAdmission.admit a (HeaderRLP.field parent 3) accounts = .error err) :
    run a c parent child accounts entries = .indeterminate none err.unavailable := by
  simp [run, hc, hf, hb, ha]

/-- Kind: executable public continuation linkage.
Says: after the actual resource, authentication, preflight, fork and fee
checks pass, the public result is precisely the ordered loop's indexed
refusal or settlement of the returned cursor. The input inventory is the
result of witness admission, not an independent caller-provided state.
Does not say: the checks or the loop refine all normative Cancun rules;
in particular this is not a proof of system operations or block roots. -/
theorem run_checked_continuation (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (accounts : List WitnessAdmission.AccountInput)
    (entries : List RawEntry) (witnesses : List CallTransaction.WitnessAccount)
    (input : TransactionList.Input) (fees : Nat × Nat)
    (hi : input = { parent, child, initialWitnesses := witnesses, transactions := [] })
    (hc : TransactionList.countFits TransactionList.maxTransactions entries = true)
    (hf : ¬ entries.foldl (fun acc e => acc + e.fuel) 0 > TransactionList.maxReservedFuel)
    (hb : ¬ entries.foldl (fun acc e => acc + e.raw.size) 0 > TransactionList.maxInputBytes)
    (ha : WitnessAdmission.admit a (HeaderRLP.field parent 3) accounts = .ok witnesses)
    (hCombined : ¬ entries.foldl (fun acc e => acc + e.raw.size)
        (TransactionList.inputBytes input) > TransactionList.maxInputBytes)
    (hp : TransactionList.preflight input true = .ok ())
    (hBefore : ¬ HeaderRLP.readNat child 11 < HeaderRLP.cancunTime)
    (hAfter : ¬ HeaderRLP.readNat child 11 ≥ HeaderRLP.pragueTime)
    (hFees : HeaderRLP.checkedFeePair a parent child = .ok fees) :
    run a c parent child accounts entries =
      (match loop a c input fees (TransactionList.initial input) entries with
       | .error fail => TransactionList.refusal (some fail.index) fail.reason
       | .ok cursor => TransactionList.finish input cursor) := by
  subst input
  simp [run, hc, hf, hb, ha, hCombined, hp, hBefore, hAfter, hFees] <;> rfl

#print axioms run_count_refusal
#print axioms run_fuel_refusal
#print axioms run_raw_bytes_refusal
#print axioms run_witness_refusal
#print axioms run_checked_continuation

/-- Kind: executable public guard linkage.
Says: the combined authenticated witness and raw-byte limit refuses before preflight.
Does not say: the local byte cap is a consensus rule. -/
theorem run_combined_bytes_refusal (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (accounts : List WitnessAdmission.AccountInput)
    (entries : List RawEntry) (witnesses : List CallTransaction.WitnessAccount)
    (input : TransactionList.Input)
    (hi : input = { parent, child, initialWitnesses := witnesses, transactions := [] })
    (hc : TransactionList.countFits TransactionList.maxTransactions entries = true)
    (hf : ¬ entries.foldl (fun acc e => acc + e.fuel) 0 > TransactionList.maxReservedFuel)
    (hb : ¬ entries.foldl (fun acc e => acc + e.raw.size) 0 > TransactionList.maxInputBytes)
    (ha : WitnessAdmission.admit a (HeaderRLP.field parent 3) accounts = .ok witnesses)
    (hCombined : entries.foldl (fun acc e => acc + e.raw.size)
        (TransactionList.inputBytes input) > TransactionList.maxInputBytes) :
    run a c parent child accounts entries = .indeterminate none (.frame .resourceLimit) := by
  subst input
  simp [run, hc, hf, hb, ha, hCombined] <;> rfl

/-- Kind: executable public guard linkage.
Says: the actual preflight failure is the non-indexed public refusal.
Does not say: preflight implements all normative block checks. -/
theorem run_preflight_refusal (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (accounts : List WitnessAdmission.AccountInput)
    (entries : List RawEntry) (witnesses : List CallTransaction.WitnessAccount)
    (input : TransactionList.Input)
    (hi : input = { parent, child, initialWitnesses := witnesses, transactions := [] })
    (hc : TransactionList.countFits TransactionList.maxTransactions entries = true)
    (hf : ¬ entries.foldl (fun acc e => acc + e.fuel) 0 > TransactionList.maxReservedFuel)
    (hb : ¬ entries.foldl (fun acc e => acc + e.raw.size) 0 > TransactionList.maxInputBytes)
    (ha : WitnessAdmission.admit a (HeaderRLP.field parent 3) accounts = .ok witnesses)
    (hCombined : ¬ entries.foldl (fun acc e => acc + e.raw.size)
        (TransactionList.inputBytes input) > TransactionList.maxInputBytes)
    (reason : TransactionList.Failure)
    (hp : TransactionList.preflight input true = .error reason) :
    run a c parent child accounts entries = TransactionList.refusal none reason := by
  subst input
  simp [run, hc, hf, hb, ha, hCombined, hp] <;> rfl

/-- Kind: executable public guard linkage.
Says: a timestamp before Cancun refuses after preflight, regardless of the fee pair.
Does not say: timestamp alone authenticates a fork. -/
theorem run_before_cancun_refusal (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (accounts : List WitnessAdmission.AccountInput)
    (entries : List RawEntry) (witnesses : List CallTransaction.WitnessAccount)
    (input : TransactionList.Input)
    (hi : input = { parent, child, initialWitnesses := witnesses, transactions := [] })
    (hc : TransactionList.countFits TransactionList.maxTransactions entries = true)
    (hf : ¬ entries.foldl (fun acc e => acc + e.fuel) 0 > TransactionList.maxReservedFuel)
    (hb : ¬ entries.foldl (fun acc e => acc + e.raw.size) 0 > TransactionList.maxInputBytes)
    (ha : WitnessAdmission.admit a (HeaderRLP.field parent 3) accounts = .ok witnesses)
    (hCombined : ¬ entries.foldl (fun acc e => acc + e.raw.size)
        (TransactionList.inputBytes input) > TransactionList.maxInputBytes)
    (hp : TransactionList.preflight input true = .ok ())
    (hBefore : HeaderRLP.readNat child 11 < HeaderRLP.cancunTime) :
    run a c parent child accounts entries = .indeterminate none (.unsupported "outside-cancun-transaction-rules") := by
  subst input
  simp [run, hc, hf, hb, ha, hCombined, hp, hBefore] <;> rfl

/-- Kind: executable public guard linkage.
Says: a timestamp at or after Prague refuses in the admitted Cancun-only path.
Does not say: a Prague block is consensus-invalid. -/
theorem run_from_prague_refusal (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (accounts : List WitnessAdmission.AccountInput)
    (entries : List RawEntry) (witnesses : List CallTransaction.WitnessAccount)
    (input : TransactionList.Input)
    (hi : input = { parent, child, initialWitnesses := witnesses, transactions := [] })
    (hc : TransactionList.countFits TransactionList.maxTransactions entries = true)
    (hf : ¬ entries.foldl (fun acc e => acc + e.fuel) 0 > TransactionList.maxReservedFuel)
    (hb : ¬ entries.foldl (fun acc e => acc + e.raw.size) 0 > TransactionList.maxInputBytes)
    (ha : WitnessAdmission.admit a (HeaderRLP.field parent 3) accounts = .ok witnesses)
    (hCombined : ¬ entries.foldl (fun acc e => acc + e.raw.size)
        (TransactionList.inputBytes input) > TransactionList.maxInputBytes)
    (hp : TransactionList.preflight input true = .ok ())
    (hBefore : ¬ HeaderRLP.readNat child 11 < HeaderRLP.cancunTime)
    (hAfter : HeaderRLP.readNat child 11 ≥ HeaderRLP.pragueTime) :
    run a c parent child accounts entries = .indeterminate none (.unsupported "outside-cancun-transaction-rules") := by
  subst input
  simp [run, hc, hf, hb, ha, hCombined, hp, hBefore, hAfter] <;> rfl

/-- Kind: executable public guard linkage.
Says: after the preceding checks, a failed checked fee pair refuses without running entries.
Does not say: the header pair check is a complete normative validator. -/
theorem run_fee_pair_refusal (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (accounts : List WitnessAdmission.AccountInput)
    (entries : List RawEntry) (witnesses : List CallTransaction.WitnessAccount)
    (input : TransactionList.Input)
    (hi : input = { parent, child, initialWitnesses := witnesses, transactions := [] })
    (hc : TransactionList.countFits TransactionList.maxTransactions entries = true)
    (hf : ¬ entries.foldl (fun acc e => acc + e.fuel) 0 > TransactionList.maxReservedFuel)
    (hb : ¬ entries.foldl (fun acc e => acc + e.raw.size) 0 > TransactionList.maxInputBytes)
    (ha : WitnessAdmission.admit a (HeaderRLP.field parent 3) accounts = .ok witnesses)
    (hCombined : ¬ entries.foldl (fun acc e => acc + e.raw.size)
        (TransactionList.inputBytes input) > TransactionList.maxInputBytes)
    (hp : TransactionList.preflight input true = .ok ())
    (hBefore : ¬ HeaderRLP.readNat child 11 < HeaderRLP.cancunTime)
    (hAfter : ¬ HeaderRLP.readNat child 11 ≥ HeaderRLP.pragueTime)
    (err : HeaderRLP.Error)
    (hFees : HeaderRLP.checkedFeePair a parent child = .error err) :
    run a c parent child accounts entries = .indeterminate none (.unsupported "header-pair-refused") := by
  subst input
  simp [run, hc, hf, hb, ha, hCombined, hp, hBefore, hAfter, hFees] <;> rfl

#print axioms run_combined_bytes_refusal
#print axioms run_preflight_refusal
#print axioms run_before_cancun_refusal
#print axioms run_from_prague_refusal
#print axioms run_fee_pair_refusal

end EVMCleanroom.SignedTransaction

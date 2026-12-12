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

end EVMCleanroom.SignedTransaction

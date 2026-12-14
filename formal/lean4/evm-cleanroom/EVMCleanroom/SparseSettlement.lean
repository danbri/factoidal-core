import EVMCleanroom.SignedTransaction
import EVMCleanroom.SparseDelete

/-! Project the covered settled inventory of actual signed-list execution
onto its authenticated parent trie. Existing-account replacement, nonzero storage replacement and
storage insertion and deletion, and insertion of newly present accounts with
empty or derived storage inventory, and deletion of settled absent accounts are implemented.
This is not a complete block transition: system operations and complete effect
coverage/refinement remain separate obligations. -/
namespace EVMCleanroom.SparseSettlement

open CallTransaction

def fromWitness {α : Type} : Except WitnessAdmission.Error α → Except SparseReplace.Error α
  | .ok x => .ok x
  | .error (.invalidWitness why) => .error (.witness why)
  | .error (.unsupported why) => .error (.unsupported why)
  | .error .resourceLimit => .error .resourceLimit

def addProof (bag proof : Array (Array UInt8)) : Except SparseReplace.Error (Array (Array UInt8)) :=
  if bag.size + proof.size > MPTPathStore.maxStoreNodes then .error .resourceLimit
  else .ok (bag ++ proof)

def addAccountProofs (bag : Array (Array UInt8)) (input : WitnessAdmission.AccountInput) :
    Except SparseReplace.Error (Array (Array UInt8)) := do
  let bag ← addProof bag input.accountProof
  input.storage.foldlM (fun acc slot => addProof acc slot.proof) bag

/-- The input and output scalar encodings are derived from the covered values;
zero remains absence, never a present zero-valued storage leaf. -/
def projectSlot (a : Keccak.Acceptance) (state : SparseSequence.State a)
    (slots : Slot × Slot) : Except SparseReplace.Error (SparseSequence.State a) := do
  let (old, new) := slots
  if old.key != new.key then throw (.internal "slot-inventory")
  if old.value = new.value then return state
  if old.value = 0 then
    let out ← SparseInsert.insert a state (WitnessAdmission.storageKey a old.key)
      (SignedTransaction.encodeScalar new.value)
    return out.next
  if new.value = 0 then
    let out ← SparseDelete.delete a state (WitnessAdmission.storageKey a old.key)
      (SignedTransaction.encodeScalar old.value)
    return out.next
  let write : SparseSequence.Write := {
    key := WitnessAdmission.storageKey a old.key
    old := SignedTransaction.encodeScalar old.value
    value := SignedTransaction.encodeScalar new.value }
  let out ← SparseSequence.step a state write
  return out.next

def accountBytes (a : Keccak.Acceptance) (w : WitnessAccount) (root : Array UInt8) :
    Except SparseReplace.Error (Array UInt8) :=
  SparseReplace.encodeFields #[
    SignedTransaction.encodeScalar w.nonce, SignedTransaction.encodeScalar w.balance,
    SparseReplace.encodeBytes root, SparseReplace.encodeBytes (MPT.hashBytes a w.code)]

/-- An account insertion carries the actual account encoding equation and the
checked old-absence/new-membership result for the secure address key. -/
structure NewAccountChecked (a : Keccak.Acceptance) (state : SparseSequence.State a)
    (w : WitnessAccount) where
  encoded : Array UInt8
  encoding : accountBytes a w (MPT.emptyRoot a) = .ok encoded
  checked : SparseInsert.Checked a state (WitnessAdmission.accountKey a w.address) encoded

/-- The admitted absent-account profile has no requested storage slots.
Do not invent initial storage for a slot-bearing creation. -/
def insertNewAccount (a : Keccak.Acceptance) (state : SparseSequence.State a)
    (w : WitnessAccount) : Except SparseReplace.Error (NewAccountChecked a state w) := do
  if !w.present || !w.valid then throw (.internal "new-account-shape")
  if !w.storage.isEmpty then throw (.unsupported "new-account-storage-not-yet")
  if w.code.size > WitnessAdmission.maxCodeBytes then throw .resourceLimit
  match h : accountBytes a w (MPT.emptyRoot a) with
  | .error why => throw why
  | .ok encoded =>
    let checked ← SparseInsert.insert a state (WitnessAdmission.accountKey a w.address) encoded
    return { encoded, encoding := h, checked }

/-- Kind: executable account insertion linkage.
Says: successful insertion checks old absence and new membership of the actual
settled account encoding with empty storage root, at the secure address key.
Does not say: the full state transition is covered or the old root is canonical. -/
theorem inserted_account_checked (a : Keccak.Acceptance) (state : SparseSequence.State a)
    (w : WitnessAccount) (out : NewAccountChecked a state w)
    (_h : insertNewAccount a state w = .ok out) :
    accountBytes a w (MPT.emptyRoot a) = .ok out.encoded ∧
    MPT.lookup a state.root (WitnessAdmission.accountKey a w.address) out.checked.oldProof = .ok none ∧
    MPT.lookup a out.checked.next.root (WitnessAdmission.accountKey a w.address)
      out.checked.newProof = .ok (some out.encoded) :=
  ⟨out.encoding, out.checked.oldChecked, out.checked.newChecked⟩

/-- Construct new storage from authenticated absence (an empty initial trie).
    Only values in the actual settled inventory are inserted. -/
def projectNewSlots (a : Keccak.Acceptance) (state : SparseSequence.State a)
    (slots : List Slot) : Except SparseReplace.Error (SparseSequence.State a) :=
  slots.foldlM (fun acc slot => projectSlot a acc ({ key := slot.key, value := 0 }, slot)) state

structure NewStorageAccountChecked (a : Keccak.Acceptance) (state : SparseSequence.State a)
    (w : WitnessAccount) where
  storage : SparseSequence.State a
  encoded : Array UInt8
  encoding : accountBytes a w storage.root = .ok encoded
  checked : SparseInsert.Checked a { state with store := storage.store }
    (WitnessAdmission.accountKey a w.address) encoded

def insertNewAccountWithStorage (a : Keccak.Acceptance) (state : SparseSequence.State a)
    (w : WitnessAccount) : Except SparseReplace.Error (NewStorageAccountChecked a state w) := do
  if !w.present || !w.valid then throw (.internal "new-account-shape")
  if w.code.size > WitnessAdmission.maxCodeBytes ||
      !TransactionList.countFits maxKeysPerAccount w.storage then throw .resourceLimit
  let storage ← projectNewSlots a { root := MPT.emptyRoot a, store := state.store } w.storage
  match h : accountBytes a w storage.root with
  | .error why => throw why
  | .ok encoded =>
    let checked ← SparseInsert.insert a { state with store := storage.store }
      (WitnessAdmission.accountKey a w.address) encoded
    return { storage, encoded, encoding := h, checked }

/-- Kind: executable account insertion linkage.
    Says: the outer leaf binds the actual account encoding with the constructed
    storage root, with checked old absence and new membership.
    Does not say: the storage inventory is complete or the trie is canonical. -/
theorem inserted_storage_account_checked (a : Keccak.Acceptance) (state : SparseSequence.State a)
    (w : WitnessAccount) (out : NewStorageAccountChecked a state w)
    (_h : insertNewAccountWithStorage a state w = .ok out) :
    accountBytes a w out.storage.root = .ok out.encoded ∧
    MPT.lookup a state.root (WitnessAdmission.accountKey a w.address) out.checked.oldProof = .ok none ∧
    MPT.lookup a out.checked.next.root (WitnessAdmission.accountKey a w.address)
      out.checked.newProof = .ok (some out.encoded) :=
  ⟨out.encoding, out.checked.oldChecked, out.checked.newChecked⟩

/-- Deletion binds the exact old account encoding to authenticated membership
and proves absence under the new root. The discarded storage subtree need
not be opened. This is not a proof of the execution engine's deletion policy. -/
structure DeletedAccountChecked (a : Keccak.Acceptance) (state : SparseSequence.State a)
    (old : WitnessAccount) (root raw : Array UInt8) where
  encoding : accountBytes a old root = .ok raw
  checked : SparseDelete.Checked a state (WitnessAdmission.accountKey a old.address) raw

def deleteOldAccount (a : Keccak.Acceptance) (state : SparseSequence.State a)
    (old : WitnessAccount) (root raw : Array UInt8) :
    Except SparseReplace.Error (DeletedAccountChecked a state old root raw) := do
  if !old.present || !old.validAuthenticated then throw (.internal "old-account-shape")
  match h : accountBytes a old root with
  | .error why => throw why
  | .ok encoded =>
    if hRaw : encoded = raw then
      let encoding : accountBytes a old root = .ok raw := by simpa only [hRaw] using h
      let checked ← SparseDelete.delete a state (WitnessAdmission.accountKey a old.address) raw
      return { encoding, checked }
    else throw (.witness "old-account-encoding-mismatch")

theorem deleted_account_checked (a : Keccak.Acceptance) (state : SparseSequence.State a)
    (old : WitnessAccount) (root raw : Array UInt8)
    (out : DeletedAccountChecked a state old root raw)
    (_h : deleteOldAccount a state old root raw = .ok out) :
    accountBytes a old root = .ok raw ∧
    MPT.lookup a state.root (WitnessAdmission.accountKey a old.address) out.checked.oldProof = .ok (some raw) ∧
    MPT.lookup a out.checked.next.root (WitnessAdmission.accountKey a old.address)
      out.checked.newProof = .ok none :=
  ⟨out.encoding, out.checked.oldChecked, out.checked.newChecked⟩

/-- Reset projection starts from the canonical empty storage root; an
ordinary projection preserves unopened branches of the authenticated old root. -/
def projectStorage (a : Keccak.Acceptance) (store : MPTPathStore.Store a)
    (oldRoot : Array UInt8) (old new : WitnessAccount) (reset : Bool) :
    Except SparseReplace.Error (SparseSequence.State a) := do
  if reset then
    if new.residualStorage then throw (.internal "reset-residual-storage")
    projectNewSlots a { root := MPT.emptyRoot a, store } new.storage
  else
    let extra := new.storage.drop old.storage.length
    if !extra.isEmpty && oldRoot != MPT.emptyRoot a then
      throw (.unsupported "expanded-nonempty-storage")
    let storage ← (old.storage.zip new.storage).foldlM (projectSlot a) { root := oldRoot, store }
    projectNewSlots a storage extra

theorem reset_storage_starts_empty (a : Keccak.Acceptance) (store : MPTPathStore.Store a)
    (oldRoot : Array UInt8) (old new : WitnessAccount) (h : new.residualStorage = false) :
    projectStorage a store oldRoot old new true =
      projectNewSlots a { root := MPT.emptyRoot a, store } new.storage := by
  simp [projectStorage, h]

#print axioms reset_storage_starts_empty

/-- The current outer root supplies the storage root, not the host or a stale
proof. All other account fields are checked against the admitted old inventory.
Storage updates extend the same bounded node store before rebuilding the outer
leaf. Unopened branches remain opaque commitments. -/
def projectAccount (a : Keccak.Acceptance) (state : SparseSequence.State a)
    (pair : WitnessAccount × WitnessAccount) (reset : Bool := false) :
    Except SparseReplace.Error (SparseSequence.State a) := do
  let (old, new) := pair
  if old.address != new.address ||
      old.storage.map (·.key) != (new.storage.take old.storage.length).map (·.key) then
    throw (.internal "account-inventory")
  if !TransactionList.countFits maxKeysPerAccount new.storage then throw .resourceLimit
  if new.code.size > WitnessAdmission.maxCodeBytes then throw .resourceLimit
  -- Existing present empty leaves may survive a zero-entry signed list.
  -- Insertion and deletion still use the restricted transaction profile.
  if !new.valid && !(old.present && new.present && new.validAuthenticated) then
    throw (.internal "settled-account-shape")
  if !old.present then
    if !new.present then return state
    if new.storage.isEmpty then
      let inserted ← insertNewAccount a state new
      return inserted.checked.next
    else
      let inserted ← insertNewAccountWithStorage a state new
      return inserted.checked.next
  let key := WitnessAdmission.accountKey a old.address
  let selected ← SparseReplace.fromMPT (MPTPathStore.select a state.store state.root key)
  let raw ← match selected.value with
    | none => throw (.witness "missing-settled-account")
    | some raw => pure raw
  let leaf ← fromWitness (WitnessAdmission.readAccount raw)
  if leaf.nonce != old.nonce || leaf.balance != old.balance ||
      leaf.codeHash != MPT.hashBytes a old.code then
    throw (.witness "old-account-mismatch")
  if !new.present then
    let deleted ← deleteOldAccount a state old leaf.storageRoot raw
    return deleted.checked.next
  let storage ← projectStorage a state.store leaf.storageRoot old new reset
  let value ← accountBytes a new storage.root
  if value = raw then return { state with store := storage.store }
  let out ← SparseSequence.step a { state with store := storage.store } { key, old := raw, value }
  return out.next

/-- Independent old witness admission is retained; the caller's new inventory
is not exposed by the signed entry point. Failure exposes no partial root. -/
def project (a : Keccak.Acceptance) (root : Array UInt8)
    (accounts : List WitnessAdmission.AccountInput) (final : List WitnessAccount) (resets : List Nat := []) :
    Except SparseReplace.Error (Array UInt8) := do
  if !TransactionList.countFits maxAccounts final || !TransactionList.countFits TransactionList.maxTransactions resets then throw .resourceLimit
  let initial ← fromWitness (WitnessAdmission.admit a root accounts)
  if initial.map (·.address) != final.map (·.address) then
    throw (.internal "settled-inventory")
  let bag ← accounts.foldlM addAccountProofs #[]
  let store ← SparseReplace.fromMPT (MPTPathStore.admit a bag)
  let out ← (initial.zip final).foldlM (fun state pair => projectAccount a state pair (resets.contains pair.1.address)) { root, store }
  return out.root

structure Checked (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (accounts : List WitnessAdmission.AccountInput)
    (entries : List SignedTransaction.RawEntry) where
  executed : TransactionList.Result
  root : Array UInt8
  execution : SignedTransaction.run a c parent child accounts entries = .accepted executed
  projection : project a (HeaderRLP.field parent 3) accounts executed.finalWitnesses executed.storageResets = .ok root

inductive Outcome (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (accounts : List WitnessAdmission.AccountInput)
    (entries : List SignedTransaction.RawEntry) where
  | projected (result : Checked a c parent child accounts entries)
  | rejected (index : Option Nat) (reason : String)
  | indeterminate (index : Option Nat) (reason : Unavailable)
  | projectionRefused (reason : SparseReplace.Error)

/-- No host-provided sender or settled-state inventory enters this entry.
First execution refusal is preserved; projection failure is separate. -/
def run (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (accounts : List WitnessAdmission.AccountInput)
    (entries : List SignedTransaction.RawEntry) : Outcome a c parent child accounts entries :=
  match h : SignedTransaction.run a c parent child accounts entries with
  | .rejected index reason => .rejected index reason
  | .indeterminate index reason => .indeterminate index reason
  | .accepted executed =>
    match hp : project a (HeaderRLP.field parent 3) accounts executed.finalWitnesses executed.storageResets with
    | .error why => .projectionRefused why
    | .ok root => .projected { executed, root, execution := h, projection := hp }

/-- Kind: actual signed-execution linkage. Says: successful projection
uses the accepted actual signed result and its exact settled inventory.
Does not say: all state effects are covered or the child block is valid. -/
theorem projected_source (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (accounts : List WitnessAdmission.AccountInput)
    (entries : List SignedTransaction.RawEntry)
    (out : Checked a c parent child accounts entries)
    (_h : run a c parent child accounts entries = .projected out) :
    SignedTransaction.run a c parent child accounts entries = .accepted out.executed ∧
    project a (HeaderRLP.field parent 3) accounts out.executed.finalWitnesses out.executed.storageResets = .ok out.root :=
  ⟨out.execution, out.projection⟩

/-- Kind: unchanged slot. Says: identical old and new slots preserve root and
store exactly. Does not say: the input root is canonical. -/
theorem slot_unchanged (a : Keccak.Acceptance) (state : SparseSequence.State a)
    (slot : Slot) : projectSlot a state (slot, slot) = .ok state := by
  simp [projectSlot] <;> rfl

#print axioms inserted_storage_account_checked
#print axioms inserted_account_checked
#print axioms deleted_account_checked
#print axioms projected_source
#print axioms slot_unchanged

end EVMCleanroom.SparseSettlement

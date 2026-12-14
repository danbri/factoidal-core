import EVMCleanroom.SecpRecovery
import EVMCleanroom.WitnessAdmission

/-!
# Raw signed Cancun transaction admission
EIP-155, EIP-2718, EIP-2930, EIP-1559, EIP-4844 and EIP-2.
Raw bytes are the sole authority for transaction fields and sender. The
parent header is still a supplied anchor, not authenticated chain membership.
Blob sidecars, full fork coverage and general state lifecycle remain open.
-/
namespace EVMCleanroom.SignedTransaction

open CanonicalRLP

inductive Failure where
  | malformed (reason : String)
  | resourceLimit
  | unsupported (reason : String)
  | invalidSignature
  | arithmeticRefusal
  deriving Repr, BEq

def fromRLP {α : Type} : Except CanonicalRLP.Error α → Except Failure α
  | .ok x => .ok x
  | .error .resourceLimit => .error .resourceLimit
  | .error (.malformed why) => .error (.malformed why)

/-- Local transport policy, not a consensus transaction-size limit. -/
def maxRawBytes : Nat := CallTransaction.maxDataBytes

def decodeRoot (raw : Array UInt8) : Except Failure Item := do
  if raw.size > maxRawBytes then throw .resourceLimit
  let h ← fromRLP (readHeader raw 0 raw.size)
  if h.stop != raw.size then throw (.malformed "trailing bytes")
  fromRLP (validateSegments raw (raw.size+1) [⟨0, raw.size, 0⟩])
  return { isList := h.isList, payload := raw.extract h.payloadStart h.stop, encoded := raw }

/-- Count cap is checked before allocating further child views. Each read
uses the already checked canonical header and containing extent. -/
def childrenLoop (raw : Array UInt8) :
    Nat → Nat → Array Item → Except Failure (Array Item)
  | 0, pos, acc => if pos == raw.size then .ok acc else .error .resourceLimit
  | fuel+1, pos, acc =>
    if pos == raw.size then .ok acc
    else
      match fromRLP (readHeader raw pos raw.size) with
      | .error e => .error e
      | .ok h => childrenLoop raw fuel h.stop
          (acc.push ⟨h.isList, raw.extract h.payloadStart h.stop, raw.extract pos h.stop⟩)

def members (item : Item) (cap : Nat) : Except Failure (Array Item) :=
  if !item.isList then .error (.malformed "expected list")
  else childrenLoop item.payload cap 0 #[]

def get (items : Array Item) (i : Nat) : Except Failure Item :=
  match items[i]? with
  | none => .error (.malformed "missing field")
  | some item => .ok item

def scalarAt (items : Array Item) (i : Nat) (width : Nat := 32) : Except Failure Nat := do
  fromRLP (CanonicalRLP.scalar (← get items i) width)

def byteString (item : Item) : Except Failure (Array UInt8) :=
  if item.isList then .error (.malformed "expected byte string") else .ok item.payload

def fixedBytes (item : Item) (width : Nat) : Except Failure (Array UInt8) := do
  let b ← byteString item
  if b.size != width then throw (.malformed "fixed byte width")
  return b

def asNat (bytes : Array UInt8) : Nat :=
  bytes.foldl (fun acc b => acc*256+b.toNat) 0

def destination (item : Item) : Except Failure (Option Nat) := do
  let b ← byteString item
  if b.isEmpty then return none
  if b.size != 20 then throw (.malformed "destination width")
  return some (asNat b)

def readAccess (item : Item) : Except Failure CallTransaction.Access := do
  let pair ← members item 3
  if pair.size != 2 then throw (.malformed "access tuple width")
  let address ← fixedBytes (← get pair 0) 20
  let keys ← members (← get pair 1) CallTransaction.maxKeysPerAccount
  let slots ← keys.mapM fun key => do
    return asNat (← fixedBytes key 32)
  return { address := asNat address, storageKeys := slots.toList }

def readAccessList (item : Item) : Except Failure (List CallTransaction.Access) := do
  let entries ← members item CallTransaction.maxAccessEntries
  let accesses ← entries.mapM readAccess
  if accesses.foldl (fun acc entry => acc + entry.storageKeys.length) 0 > 16384 then
    throw .resourceLimit
  return accesses.toList

/-- Exact prefix stripping for small unsigned integers. -/
def minimalBytes (x : Nat) : Array UInt8 :=
  let bytes := (Array.range 33).map fun i => UInt8.ofNat (x / 256^(32-i) % 256)
  let start := (Array.range 33).foldl (fun i j =>
    if i == j && (bytes[j]?).getD 1 == 0 then i+1 else i) 0
  bytes.extract start bytes.size

def rlpLengthPrefix (shortBase longBase len : Nat) : Array UInt8 :=
  if len ≤ 55 then #[UInt8.ofNat (shortBase + len)]
  else
    let size := minimalBytes len
    #[UInt8.ofNat (longBase + size.size)] ++ size

def encodeScalar (x : Nat) : Array UInt8 :=
  let bytes := minimalBytes x
  if bytes.size == 1 && (bytes[0]?).getD 0 < 128 then bytes
  else rlpLengthPrefix 128 183 bytes.size ++ bytes

/-- Original canonical unsigned fields are kept verbatim, including nested
access lists and leading zero address bytes. Only the outer list prefix
and EIP-155 suffix are reconstructed. -/
def signingBytes (kind : Nat) (fields : Array Item) (unsignedCount : Nat)
    (chain : Option Nat) : Array UInt8 :=
  let payload := (fields.extract 0 unsignedCount).foldl (fun acc item => acc ++ item.encoded) #[]
  let payload := if kind == 0 then
      match chain with
      | none => payload
      | some id => payload ++ encodeScalar id ++ #[0x80, 0x80]
    else payload
  let encoded := rlpLengthPrefix 192 247 payload.size ++ payload
  if kind == 0 then encoded else #[UInt8.ofNat kind] ++ encoded

def legacyDomain (v : Nat) : Except Failure (Option Nat × Nat) :=
  if v == 27 || v == 28 then .ok (none, v-27)
  else if v ≥ 35 then .ok (some ((v-35)/2), (v-35)%2)
  else .error .invalidSignature

structure Decoded where
  kind : Nat
  chain : Option Nat
  nonce : Nat
  gasLimit : Nat
  gasPriceCap : Nat
  priorityFeeCap : Nat
  to : Option Nat
  value : Nat
  data : Array UInt8
  accessList : List CallTransaction.Access
  blob : Option TransactionList.BlobFields
  signing : Array UInt8
  parity : Nat
  r : Nat
  s : Nat

def decode (raw : Array UInt8) : Except Failure Decoded :=
  if raw.size > maxRawBytes then .error .resourceLimit
  else do
    if raw.isEmpty then throw (.malformed "empty envelope")
    let tag := (raw[0]?).getD 0
    let kind := if tag ≥ 192 then 0 else tag.toNat
    if tag < 192 && (kind < 1 || kind > 3) then
      if tag < 128 then throw (.unsupported "unknown-typed-envelope")
      else throw (.malformed "legacy-envelope-not-list")
    let root ← decodeRoot (if kind == 0 then raw else raw.extract 1 raw.size)
    let fs ← members root 15
    let expected := if kind == 0 then 9 else if kind == 1 then 11 else if kind == 2 then 12 else 14
    if fs.size != expected then throw (.malformed "signed-field-count")
    let last := expected-3
    let v ← scalarAt fs last 33
    let domain ← if kind == 0 then legacyDomain v else do
      if v > 1 then throw .invalidSignature
      let chain ← scalarAt fs 0
      pure (some chain, v)
    let gasIndex := if kind == 0 then 2 else if kind == 1 then 3 else 4
    let dest ← destination (← get fs (gasIndex+1))
    if kind == 3 && dest.isNone then throw (.malformed "blob-creation")
    let access ← if kind == 0 then pure [] else readAccessList (← get fs (gasIndex+4))
    let blob ← if kind == 3 then do
        let cap ← scalarAt fs 9
        let hashes ← members (← get fs 10) 128
        let hashes ← hashes.mapM fun hash => fixedBytes hash 32
        pure (some ({ hashes, maxFeePerBlobGas := cap } : TransactionList.BlobFields))
      else pure none
    return {
      kind, chain := domain.1, parity := domain.2, to := dest,
      nonce := ← scalarAt fs (if kind == 0 then 0 else 1),
      gasLimit := ← scalarAt fs gasIndex,
      gasPriceCap := ← scalarAt fs (gasIndex-1),
      priorityFeeCap := ← (if kind ≥ 2 then scalarAt fs 2 else pure 0),
      value := ← scalarAt fs (gasIndex+2),
      data := ← byteString (← get fs (gasIndex+3)),
      accessList := access, blob,
      signing := signingBytes kind fs last domain.1,
      r := ← scalarAt fs (last+1), s := ← scalarAt fs (last+2) }

def recover (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance) (d : Decoded) :
    Except Failure Nat :=
  match SecpRecovery.recoverAddress a c
      (Keccak.experimentalDigestWord a (ByteView.ofArray d.signing)) d.parity d.r d.s with
  | .ok sender => .ok sender
  | .error .invalidSignature => .error .invalidSignature
  | .error .arithmeticRefusal => .error .arithmeticRefusal

def entryFor (d : Decoded) (sender dest fuel : Nat) : TransactionList.Entry :=
  { tx := {
      kind := d.kind, signedChainId := d.chain, sender, to := dest,
      nonce := d.nonce, value := d.value, gasLimit := d.gasLimit,
      gasPriceCap := d.gasPriceCap, priorityFeeCap := d.priorityFeeCap,
      data := d.data, accessList := d.accessList },
    fuel, blob := d.blob }

def callEntry (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (d : Decoded) (fuel : Nat) : Except Failure TransactionList.Entry :=
  match recover a c d with
  | .error e => .error e
  | .ok sender =>
    match d.to with
    | none => .error (.unsupported "contract-creation")
    | some dest => .ok (entryFor d sender dest fuel)

/-- Reuse the actual creation constructor; no supplied target or sender. -/
def creationEntryFor (a : Keccak.Acceptance) (d : Decoded)
    (sender fuel : Nat) : TransactionList.Entry :=
  let entry := entryFor d sender 0 fuel
  { entry with tx := CallTransaction.Envelope.creation (some a) entry.tx }

/-- An empty destination is creation; a present zero address is a call. -/
def executionEntry (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (d : Decoded) (fuel : Nat) : Except Failure TransactionList.Entry :=
  match d.to with
  | some _ => callEntry a c d fuel
  | none =>
    match recover a c d with
    | .error e => .error e
    | .ok sender =>
      if d.kind ≤ 2 then .ok (creationEntryFor a d sender fuel)
      else .error (.malformed "blob-creation")

structure RawEntry where
  raw : Array UInt8
  fuel : Nat

def admitEntry (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (entry : RawEntry) : Except Failure TransactionList.Entry :=
  match decode entry.raw with
  | .error e => .error e
  | .ok d => executionEntry a c d entry.fuel

def failure : Failure → TransactionList.Failure
  | .resourceLimit => .indeterminate (.frame .resourceLimit)
  | .arithmeticRefusal => .indeterminate (.unsupported "secp-arithmetic-refusal")
  | .unsupported why => .indeterminate (.unsupported why)
  | .invalidSignature => .rejected "invalid-signature"
  | .malformed why => .rejected ("signed-envelope: " ++ why)

/-- Preserve authenticated presence only for a direct, non-precompile call
whose code cannot execute any instruction other than STOP. This is a narrow
non-touching profile, not a general EIP-161 journal. -/
def protectedWitness (w : CallTransaction.WitnessAccount) : Bool :=
  w.present && !CallValue.accountAlive w.account

def protectedRestore (pair : CallTransaction.WitnessAccount × CallTransaction.WitnessAccount) :
    CallTransaction.WitnessAccount :=
  if protectedWitness pair.1 then pair.1 else pair.2

theorem protected_restore (old settled : CallTransaction.WitnessAccount)
    (h : protectedWitness old = true) : protectedRestore (old, settled) = old := by
  simp [protectedRestore, h]

theorem ordinary_restore (old settled : CallTransaction.WitnessAccount)
    (h : protectedWitness old = false) : protectedRestore (old, settled) = settled := by
  simp [protectedRestore, h]

/-- A direct empty-code recipient with proven empty storage has the same
ordinary execution view as an absent account; the authenticated original
record remains in the cursor for final projection. -/
def recipientView (w : CallTransaction.WitnessAccount) :
    CallTransaction.WitnessAccount :=
  { w with present := false }

/-- Kind: executable inventory projection.
Says: the recipient view changes neither address nor covered storage.
Does not say: arbitrary present accounts can be represented as absent. -/
theorem recipient_view_inventory (w : CallTransaction.WitnessAccount) :
    (recipientView w).address = w.address ∧
    (recipientView w).storage = w.storage := ⟨rfl, rfl⟩

def restoreAfterTouch (dest : Nat)
    (pair : CallTransaction.WitnessAccount × CallTransaction.WitnessAccount) :
    CallTransaction.WitnessAccount :=
  if pair.1.address == dest then pair.2 else protectedRestore pair

/-- Kind: executable settlement selection.
Says: the direct destination selects the actual settled witness, not the
protected original.
Does not say: the general rollback-aware EIP-161 deletion rule is proved. -/
theorem touched_restore (dest : Nat) (old settled : CallTransaction.WitnessAccount)
    (h : (old.address == dest) = true) :
    restoreAfterTouch dest (old, settled) = settled := by
  simp [restoreAfterTouch, h]

#print axioms recipient_view_inventory
#print axioms touched_restore

/-- Positive direct funding of an empty-code storage-only account can use
the absent view because no storage operation executes. Preserve the keys for
the existing bounded runner; restore the original values after settlement. -/
def storageRecipientView (w : CallTransaction.WitnessAccount) :
    CallTransaction.WitnessAccount :=
  { w with
    present := false
    residualStorage := false
    storage := w.storage.map (fun slot => { slot with value := 0 }) }

/-- Kind: executable inventory projection.
Says: the temporary view retains address and key inventory.
Does not say: arbitrary executable accounts can use this view. -/
theorem storage_recipient_inventory (w : CallTransaction.WitnessAccount) :
    (storageRecipientView w).address = w.address ∧
    (storageRecipientView w).storage.map (·.key) = w.storage.map (·.key) := by
  constructor
  · rfl
  · simp [storageRecipientView, List.map_map, Function.comp_def]

def restoreFundedStorage (old settled : CallTransaction.WitnessAccount) :
    CallTransaction.WitnessAccount :=
  { settled with storage := old.storage, residualStorage := old.residualStorage }

/-- Kind: executable settlement projection.
Says: the funded record retains the actual settled account fields and
the original covered storage values and residual storage marker.
Does not say: arbitrary storage effects or deletion/recreation are correct. -/
theorem funded_storage_restore (old settled : CallTransaction.WitnessAccount) :
    (restoreFundedStorage old settled).address = settled.address ∧
    (restoreFundedStorage old settled).present = settled.present ∧
    (restoreFundedStorage old settled).balance = settled.balance ∧
    (restoreFundedStorage old settled).nonce = settled.nonce ∧
    (restoreFundedStorage old settled).code = settled.code ∧
    (restoreFundedStorage old settled).storage = old.storage ∧
    (restoreFundedStorage old settled).residualStorage = old.residualStorage :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def storageFundingTarget (dest : Nat) (w : CallTransaction.WitnessAccount) : Bool :=
  protectedWitness w && w.address == dest && w.account.hasStorage

def restoreStorageRecipient (old settled : CallTransaction.WitnessAccount) :
    CallTransaction.WitnessAccount :=
  if settled.present then restoreFundedStorage old settled else settled

/-- Kind: executable settlement selection.
Says: a settled absent storage-only recipient is not restored from its old witness.
Does not say: arbitrary rollback-aware deletion or later recreation is supported. -/
theorem deleted_storage_restore (old settled : CallTransaction.WitnessAccount)
    (h : settled.present = false) :
    restoreStorageRecipient old settled = settled := by
  simp [restoreStorageRecipient, h]

#print axioms deleted_storage_restore

def restoreAfterFunding (dest : Nat)
    (pair : CallTransaction.WitnessAccount × CallTransaction.WitnessAccount) :
    CallTransaction.WitnessAccount :=
  if storageFundingTarget dest pair.1 then restoreStorageRecipient pair.1 pair.2
  else restoreAfterTouch dest pair

#print axioms storage_recipient_inventory
#print axioms funded_storage_restore

/-- Access-list warmth alone is not an EIP-161 touch. Exclude all accounts
which can be changed by the admitted direct transaction and any executable
destination code or precompile. Only ordinary type 0/1/2 calls are admitted
through this restricted path. -/
def protectedProfile (input : TransactionList.Input)
    (cursor : TransactionList.Cursor) (entry : TransactionList.Entry) : Bool :=
  let tx := entry.tx
  let coinbase := HeaderRLP.readNat input.child 2
  !tx.create && decide (tx.kind ≤ 2) &&
    !World.PrecompileSet.cancun.active tx.to &&
    !(cursor.witnesses.any (fun w => protectedWitness w &&
      (w.address == tx.sender || w.address == coinbase))) &&
    (cursor.witnesses.find? (fun w => w.address == tx.to)).any
      (fun w => w.code.isEmpty || w.code == #[0])

def recordStorageReset (cursor : TransactionList.Cursor) (address : Nat) : TransactionList.Cursor :=
  { cursor with storageResets := address :: cursor.storageResets }

theorem record_storage_reset (cursor : TransactionList.Cursor) (address : Nat) :
    (recordStorageReset cursor address).storageResets = address :: cursor.storageResets := rfl

#print axioms record_storage_reset

/-- Run the existing settled transaction, without exposing protected
witnesses to the restricted world representation. Recombine the exact
authenticated records in their original order only after address matching. -/
def runProtectedEntry (a : Keccak.Acceptance) (input : TransactionList.Input)
    (fees : Nat × Nat) (cursor : TransactionList.Cursor) (entry : TransactionList.Entry) : Except TransactionList.Failure TransactionList.Cursor := do
  if !protectedProfile input cursor entry then
    throw (.indeterminate (.unsupported "authenticated-empty-account-profile"))
  let visible := cursor.witnesses.filterMap fun w =>
    if !protectedWitness w then some w
    else if w.address == entry.tx.to then
      some (if w.account.hasStorage then storageRecipientView w else recipientView w)
    else none
  let step ← TransactionList.runEntry a input fees visible cursor.gasUsed cursor.blobGasUsed entry
  if cursor.witnesses.any (fun w => protectedWitness w && w.address == entry.tx.to) &&
      !step.result.receiptStatus then
    throw (.indeterminate (.unsupported "authenticated-empty-account-rollback"))
  let next ← TransactionList.advance cursor entry step
  if cursor.witnesses.map (·.address) != next.witnesses.map (·.address) then
    throw (.indeterminate .invalidWitness)
  if cursor.witnesses.any (storageFundingTarget entry.tx.to) then
    if entry.tx.value == 0 then
      -- Journal the reset only after successful settlement of absence.
      if !(next.witnesses.find? (fun w => w.address == entry.tx.to)).any
          (fun w => !w.present && w.valid) then
        throw (.indeterminate (.unsupported "authenticated-storage-deletion-settlement"))
    else if !(next.witnesses.find? (fun w => w.address == entry.tx.to)).any
        (fun w => w.present && w.balance != 0) then
      throw (.indeterminate (.unsupported "authenticated-storage-funding-settlement"))
  let next := if cursor.witnesses.any (storageFundingTarget entry.tx.to) && entry.tx.value == 0 then recordStorageReset next entry.tx.to else next
  return { next with witnesses := (cursor.witnesses.zip next.witnesses).map (restoreAfterFunding entry.tx.to) }

#print axioms protected_restore
#print axioms ordinary_restore

def runOne (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (input : TransactionList.Input) (fees : Nat × Nat) (cursor : TransactionList.Cursor)
    (raw : RawEntry) : Except TransactionList.Failure TransactionList.Cursor :=
  match admitEntry a c raw with
  | .error why => .error (failure why)
  | .ok entry =>
    if WitnessAdmission.hasUnusableEmptyAccount cursor.witnesses then
      runProtectedEntry a input fees cursor entry
    else
      match TransactionList.runEntry a input fees cursor.witnesses cursor.gasUsed cursor.blobGasUsed entry with
      | .error e => .error e
      | .ok transition => TransactionList.advance cursor entry transition

/-- Recover signatures in execution order, not by eagerly rejecting a later
signature ahead of an earlier failing transition. -/
def loop (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (input : TransactionList.Input) (fees : Nat × Nat) :
    TransactionList.Cursor → List RawEntry → Except TransactionList.IndexedFailure TransactionList.Cursor
  | cursor, [] => .ok cursor
  | cursor, raw :: rest =>
    match runOne a c input fees cursor raw with
    | .error e => .error { index := cursor.index, reason := e }
    | .ok next => loop a c input fees next rest

/-- Neither decoded sender nor initial account values appear in the input. -/
def run (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (accounts : List WitnessAdmission.AccountInput)
    (entries : List RawEntry) : TransactionList.Outcome :=
  if !TransactionList.countFits TransactionList.maxTransactions entries then
    .indeterminate none (.frame .resourceLimit)
  else if entries.foldl (fun acc e => acc+e.fuel) 0 > TransactionList.maxReservedFuel ||
      entries.foldl (fun acc e => acc+e.raw.size) 0 > TransactionList.maxInputBytes then
    .indeterminate none (.frame .resourceLimit)
  else
    match WitnessAdmission.admit a (HeaderRLP.field parent 3) accounts with
    | .error error => .indeterminate none error.unavailable
    | .ok witnesses =>
      let input : TransactionList.Input := { parent, child, initialWitnesses := witnesses, transactions := [] }
      if entries.foldl (fun acc e => acc+e.raw.size) (TransactionList.inputBytes input) >
          TransactionList.maxInputBytes then .indeterminate none (.frame .resourceLimit)
      else
        match TransactionList.preflight input true with
        | .error reason => TransactionList.refusal none reason
        | .ok () =>
          let time := HeaderRLP.readNat child 11
          if time < HeaderRLP.cancunTime || time ≥ HeaderRLP.pragueTime then
            .indeterminate none (.unsupported "outside-cancun-transaction-rules")
          else
            match HeaderRLP.checkedFeePair a parent child with
            | .error _ => .indeterminate none (.unsupported "header-pair-refused")
            | .ok fees =>
              match loop a c input fees (TransactionList.initial input) entries with
              | .error fail => TransactionList.refusal (some fail.index) fail.reason
              | .ok cursor => TransactionList.finish input cursor

/-- Kind: executable linkage.
Says: successful call admission uses the actual recovery result and nonempty destination.
Does not say: the curve or RLP algorithm refines all normative semantics. -/
theorem call_entry_source (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (d : Decoded) (fuel : Nat) (entry : TransactionList.Entry)
    (h : callEntry a c d fuel = .ok entry) :
    ∃ sender dest, recover a c d = .ok sender ∧ d.to = some dest ∧
      entry = entryFor d sender dest fuel := by
  unfold callEntry at h
  cases recovered : recover a c d with
  | error e => simp only [recovered] at h; cases h
  | ok sender =>
    simp only [recovered] at h
    cases dest : d.to with
    | none => simp only [dest] at h; cases h
    | some value =>
      simp only [dest] at h
      cases h
      exact ⟨sender, value, rfl, rfl, rfl⟩

/-- Kind: execution refusal.
Says: the actual raw step propagates admission failure without calling the EVM.
Does not say: failure is necessarily consensus-invalid. -/
theorem refused_entry (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (input : TransactionList.Input) (fees : Nat × Nat) (cursor : TransactionList.Cursor)
    (raw : RawEntry) (error : Failure) (h : admitEntry a c raw = .error error) :
    runOne a c input fees cursor raw = .error (failure error) := by
  simp only [runOne, h]

/-- Kind: input resource contract.
Says: a raw envelope exceeding the local cap refuses before RLP processing.
Does not say: the envelope is Ethereum-invalid. -/
theorem over_limit (raw : Array UInt8) (h : raw.size > maxRawBytes) :
    decode raw = .error .resourceLimit := by
  simp only [decode, if_pos h]

/-- Kind: executable empty-list linkage.
Says: the actual signed loop on zero entries does not change any cursor field.
Does not say: a full block has no system operations. -/
theorem empty_loop_preserves (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (input : TransactionList.Input) (fees : Nat × Nat) (cursor : TransactionList.Cursor) :
    loop a c input fees cursor [] = .ok cursor := rfl

/-- Kind: executable empty-list settlement.
Says: acceptance of the initial cursor preserves the exact admitted inventory.
Does not say: the initial inventory or block has been authenticated by this lemma. -/
theorem empty_finish_preserves (input : TransactionList.Input) (result : TransactionList.Result)
    (h : TransactionList.finish input (TransactionList.initial input) = .accepted result) :
    result.finalWitnesses = input.initialWitnesses := by
  unfold TransactionList.finish at h
  split at h
  · cases h
  split at h
  · cases h
  cases h
  rfl

#print axioms empty_loop_preserves
#print axioms empty_finish_preserves

/-- Kind: executable linkage. Successful raw creation admission uses the
existing creation constructor on the recovered sender, not a supplied target.
This is conditional on decoder and recovery results, not cryptographic refinement. -/
theorem admit_creation (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (raw : RawEntry) (d : Decoded) (sender : Nat)
    (hd : decode raw.raw = .ok d) (ht : d.to = none) (hk : d.kind ≤ 2)
    (hr : recover a c d = .ok sender) :
    admitEntry a c raw = .ok (creationEntryFor a d sender raw.fuel) := by
  simp only [admitEntry, hd, executionEntry, ht, hr, if_pos hk]

/-- Kind: executable linkage. Creation sets the flag, preserves the recovered
sender, and derives the destination from the same sender and nonce. -/
theorem creation_entry_fields (a : Keccak.Acceptance) (d : Decoded) (sender fuel : Nat) :
    (creationEntryFor a d sender fuel).tx.create = true ∧
    (creationEntryFor a d sender fuel).tx.sender = sender ∧
    (creationEntryFor a d sender fuel).tx.to = Create.createAddress a sender d.nonce := by
  exact ⟨rfl, rfl, rfl⟩

/-- Kind: executable linkage. A present destination, including zero, retains
the ordinary call path. -/
theorem admit_call (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (raw : RawEntry) (d : Decoded) (sender dest : Nat)
    (hd : decode raw.raw = .ok d) (ht : d.to = some dest)
    (hr : recover a c d = .ok sender) :
    admitEntry a c raw = .ok (entryFor d sender dest raw.fuel) := by
  calc
    admitEntry a c raw = callEntry a c d raw.fuel := by
      simp only [admitEntry, hd, executionEntry, ht]
    _ = .ok (entryFor d sender dest raw.fuel) := by
      delta callEntry
      simp only [hr, ht]

/-- Kind: executable refusal. Failed creation recovery cannot yield an entry. -/
theorem admit_creation_refused (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (raw : RawEntry) (d : Decoded) (e : Failure)
    (hd : decode raw.raw = .ok d) (ht : d.to = none)
    (hr : recover a c d = .error e) :
    admitEntry a c raw = .error e := by
  simp only [admitEntry, hd, executionEntry, ht, hr]

#print axioms admit_creation
#print axioms creation_entry_fields
#print axioms admit_call
#print axioms admit_creation_refused
#print axioms call_entry_source
#print axioms refused_entry
#print axioms over_limit

end EVMCleanroom.SignedTransaction

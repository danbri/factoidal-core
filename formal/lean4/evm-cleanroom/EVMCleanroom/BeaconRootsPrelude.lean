import EVMCleanroom.JointCommitments

/-! Restricted mainnet Cancun EIP-4788 prelude. The canonical code is an
EIP-specified protocol constant, not an external executable dependency.
No-code is a no-op only with authenticated admission. Other code or missing
witnesses are unavailable. The parent beacon root still needs CL binding. -/
namespace EVMCleanroom.BeaconRootsPrelude
open JointCommitments

def address : Nat := 0x000f3df6d732807ef1319fb7b8bb8522d0beac02
def historyLength : Nat := 8191

/-- Exact 97-byte runtime code specified by EIP-4788 (deployment input
without the nine-byte constructor). -/
def runtimeCode : Array UInt8 :=
    #[0x33, 0x73, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xfe, 0x14, 0x60,
    0x4d, 0x57, 0x60, 0x20, 0x36, 0x14, 0x60, 0x24, 0x57, 0x5f, 0x5f, 0xfd,
    0x5b, 0x5f, 0x35, 0x80, 0x15, 0x60, 0x49, 0x57, 0x62, 0x00, 0x1f, 0xff,
    0x81, 0x06, 0x90, 0x81, 0x54, 0x14, 0x60, 0x3c, 0x57, 0x5f, 0x5f, 0xfd,
    0x5b, 0x62, 0x00, 0x1f, 0xff, 0x01, 0x54, 0x5f, 0x52, 0x60, 0x20, 0x5f,
    0xf3, 0x5b, 0x5f, 0x5f, 0xfd, 0x5b, 0x62, 0x00, 0x1f, 0xff, 0x42, 0x06,
    0x42, 0x81, 0x55, 0x5f, 0x35, 0x90, 0x62, 0x00, 0x1f, 0xff, 0x01, 0x55,
    0x00]

def writeSlot (timestamp root : Nat) (slot : CallTransaction.Slot) : CallTransaction.Slot :=
  { slot with value :=
      if slot.key = timestamp % historyLength then timestamp
      else if slot.key = timestamp % historyLength + historyLength then root
      else slot.value }

/-- Kind: storage update equation.
Says: the key is retained and the value is the timestamp, root or old value.
Does not say: the supplied slot was authenticated or the EVM bytecode refines this equation. -/
theorem slot_equation (timestamp root : Nat) (slot : CallTransaction.Slot) :
    (writeSlot timestamp root slot).key = slot.key ∧
    (writeSlot timestamp root slot).value =
      (if slot.key = timestamp % historyLength then timestamp
       else if slot.key = timestamp % historyLength + historyLength then root
       else slot.value) := ⟨rfl, rfl⟩

def writeAccount (timestamp root : Nat) (old : CallTransaction.WitnessAccount) :
    CallTransaction.WitnessAccount :=
  { old with storage := old.storage.map (writeSlot timestamp root) }

/-- Kind: record preservation.
Says: the actual update leaves account metadata unchanged and maps the old slot inventory.
Does not say: the original account is a canonical-chain account. -/
theorem account_equation (timestamp root : Nat) (old : CallTransaction.WitnessAccount) :
    (writeAccount timestamp root old).address = old.address ∧
    (writeAccount timestamp root old).present = old.present ∧
    (writeAccount timestamp root old).balance = old.balance ∧
    (writeAccount timestamp root old).nonce = old.nonce ∧
    (writeAccount timestamp root old).code = old.code ∧
    (writeAccount timestamp root old).residualStorage = old.residualStorage ∧
    (writeAccount timestamp root old).storage = old.storage.map (writeSlot timestamp root) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The caller is the authenticated signed-list entry below. It has already
checked inventory bounds and uniqueness. The two slot keys must be present,
even if their old authenticated values are zero. -/
def applyPrelude (timestamp root : Nat) (witnesses : List CallTransaction.WitnessAccount) :
    Except String (List CallTransaction.WitnessAccount) :=
  match witnesses.find? (fun w => w.address == address) with
  | none => .error "beacon-roots-account-unavailable"
  | some old =>
    if old.code.isEmpty then .ok witnesses
    else if old.code != runtimeCode then .error "beacon-roots-code-unavailable"
    else
      let index := timestamp % historyLength
      if !(old.storage.any (fun s => s.key == index) &&
          old.storage.any (fun s => s.key == index + historyLength)) then
        .error "beacon-roots-storage-unavailable"
      else .ok (witnesses.map (fun w =>
        if w.address == address then writeAccount timestamp root w else w))

/-- Kind: executable refusal.
Says: missing target witness cannot be interpreted as a no-code account.
Does not say: a missing witness makes the block protocol-invalid. -/
theorem missing_account (timestamp root : Nat) (witnesses : List CallTransaction.WitnessAccount)
    (h : witnesses.find? (fun w => w.address == address) = none) :
    applyPrelude timestamp root witnesses = .error "beacon-roots-account-unavailable" := by
  simp [applyPrelude, h]

/-- The original raw list checks, with the prelude applied after authenticating
the parent state and checking the Cancun header pair, before the first signed
transaction. The ordinary cursor starts with zero block gas and no receipts.
The legacy signed runner is unchanged. -/
def runSigned (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (accounts : List WitnessAdmission.AccountInput)
    (entries : List SignedTransaction.RawEntry) : TransactionList.Outcome :=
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
            | .error .blobFeeResourceLimit => .indeterminate none (.unsupported "blob-fee-resource-limit")
            | .error _ => .indeterminate none (.unsupported "header-pair-refused")
            | .ok fees =>
              match applyPrelude time (HeaderRLP.readNat child 19) witnesses with
              | .error why => .indeterminate none (.unsupported why)
              | .ok updated =>
                let ready := { input with initialWitnesses := updated }
                match SignedTransaction.loop a c ready fees (TransactionList.initial ready) entries with
                | .error fail => TransactionList.refusal (some fail.index) fail.reason
                | .ok cursor => TransactionList.finish ready cursor


/-- Kind: executable refusal.
Says: after earlier admission succeeds, the blob fee resource refusal is
returned by the actual signed prelude runner without executing the entries.
Does not say: a resource-limited header is protocol-invalid. -/
theorem run_signed_blob_fee_resource_refusal (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (accounts : List WitnessAdmission.AccountInput)
    (entries : List SignedTransaction.RawEntry) (witnesses : List CallTransaction.WitnessAccount)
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
    (hFees : HeaderRLP.checkedFeePair a parent child = .error .blobFeeResourceLimit) :
    runSigned a c parent child accounts entries =
      .indeterminate none (.unsupported "blob-fee-resource-limit") := by
  subst input
  simp [runSigned, hc, hf, hb, ha, hCombined, hp, hBefore, hAfter, hFees] <;> rfl

#print axioms run_signed_blob_fee_resource_refusal

structure BlockChecked (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (anchor declared : Array UInt8)
    (accounts : List WitnessAdmission.AccountInput) (entries : List SignedTransaction.RawEntry)
    (ws : List Withdrawal) where
  parentBound : DigestBound a parent anchor
  childBound : DigestBound a child declared
  parentConstants : PostMergeConstants parent
  childConstants : PostMergeConstants child
  withdrawal : Array UInt8
  withdrawalComputed : withdrawalRoot a ws = .ok withdrawal
  withdrawalMatches : withdrawal = HeaderRLP.field child 16
  execution : TransactionList.Result
  ran : runSigned a c parent child accounts entries = .accepted execution
  settled : WithdrawalState
  credits : settleWithdrawals execution ws = .ok settled
  stateRoot : Array UInt8
  projected : SparseSettlement.project a (HeaderRLP.field parent 3) accounts
    settled.witnesses settled.resets = .ok stateRoot
  roots : OrderedCommitments.Roots
  computed : OrderedCommitments.compute a entries execution = .ok roots
  stateMatches : stateRoot = HeaderRLP.field child 3
  txMatches : roots.transactions = HeaderRLP.field child 4
  receiptMatches : roots.receipts = HeaderRLP.field child 5
  bloomMatches : roots.logsBloom = HeaderRLP.field child 6

/-- Restricted Cancun entry, not full block validity. In particular, the
parent anchor and beacon root are external; the canonical EIP-4788 prelude
is executed by runSigned. The final
state comparison occurs only after executing the signed bytes and settling
the ordered withdrawals. No partial commitment is returned on refusal. -/
def runBlock (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (anchor declared : Array UInt8)
    (accounts : List WitnessAdmission.AccountInput) (entries : List SignedTransaction.RawEntry)
    (ws : List Withdrawal) :
    Except BlockHashRefusal (BlockChecked a c parent child anchor declared accounts entries ws) := do
  match hw : withdrawalRoot a ws with
  | .error e => throw e
  | .ok withdrawal =>
    if hwm : withdrawal = HeaderRLP.field child 16 then
      let parentBound ← bindDigest a parent anchor .parentHashWidth .parentHashMismatch .parentHeader
      let childBound ← bindDigest a child declared .hashWidth .hashMismatch .header
      if hpc : PostMergeConstants parent then
        if hcc : PostMergeConstants child then
          match hr : runSigned a c parent child accounts entries with
          | .rejected index why => throw (.postMerge (.joint (.prior (.rejected index why))))
          | .indeterminate index why => throw (.postMerge (.joint (.prior (.indeterminate index why))))
          | .accepted execution =>
            match hs : settleWithdrawals execution ws with
            | .error e => throw e
            | .ok settled =>
              match hp : SparseSettlement.project a (HeaderRLP.field parent 3) accounts
                  settled.witnesses settled.resets with
              | .error e => throw (.postMerge (.joint (.projection e)))
              | .ok stateRoot =>
                if hstate : stateRoot = HeaderRLP.field child 3 then
                  match hc : OrderedCommitments.compute a entries execution with
                  | .error e => throw (.postMerge (.joint (.ordered e)))
                  | .ok roots =>
                    if ht : roots.transactions = HeaderRLP.field child 4 then
                      if hreceipt : roots.receipts = HeaderRLP.field child 5 then
                        if hb : roots.logsBloom = HeaderRLP.field child 6 then
                          return ⟨parentBound, childBound, hpc, hcc, withdrawal, hw, hwm,
                            execution, hr, settled, hs, stateRoot, hp, roots, hc, hstate, ht, hreceipt, hb⟩
                        else throw (.postMerge (.joint (.ordered .logsBloomMismatch)))
                      else throw (.postMerge (.joint (.ordered .receiptRootMismatch)))
                    else throw (.postMerge (.joint (.ordered .transactionRootMismatch)))
                else throw (.postMerge (.joint .stateRootMismatch))
        else throw (.postMerge .childConstants)
      else throw (.postMerge .parentConstants)
    else throw .withdrawalRootMismatch

/-- Kind: executable linkage.
Says: the checked result carries the signed execution, ordered credit fold,
sparse projection and all child commitment equations, with both header
digest bindings.
Does not say: full Ethereum refinement, canonical anchor, or complete later-fork system operations. -/
theorem checked_source (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (anchor declared : Array UInt8)
    (accounts : List WitnessAdmission.AccountInput) (entries : List SignedTransaction.RawEntry)
    (ws : List Withdrawal)
    (out : BlockChecked a c parent child anchor declared accounts entries ws) :
    HeaderRLP.hash a parent = .ok (out.parentBound.wire, out.parentBound.digest) ∧
    out.parentBound.digest = HeaderRLP.readNat #[anchor] 0 ∧
    HeaderRLP.hash a child = .ok (out.childBound.wire, out.childBound.digest) ∧
    out.childBound.digest = HeaderRLP.readNat #[declared] 0 ∧
    withdrawalRoot a ws = .ok out.withdrawal ∧
    out.withdrawal = HeaderRLP.field child 16 ∧
    runSigned a c parent child accounts entries = .accepted out.execution ∧
    settleWithdrawals out.execution ws = .ok out.settled ∧
    SparseSettlement.project a (HeaderRLP.field parent 3) accounts
      out.settled.witnesses out.settled.resets = .ok out.stateRoot ∧
    OrderedCommitments.compute a entries out.execution = .ok out.roots ∧
    out.stateRoot = HeaderRLP.field child 3 ∧
    out.roots.transactions = HeaderRLP.field child 4 ∧
    out.roots.receipts = HeaderRLP.field child 5 ∧
    out.roots.logsBloom = HeaderRLP.field child 6 :=
  ⟨out.parentBound.computed, out.parentBound.digestMatches, out.childBound.computed,
    out.childBound.digestMatches, out.withdrawalComputed, out.withdrawalMatches,
    out.ran, out.credits, out.projected, out.computed, out.stateMatches, out.txMatches,
    out.receiptMatches, out.bloomMatches⟩


#print axioms slot_equation
#print axioms account_equation
#print axioms missing_account
#print axioms checked_source

/-- A header admitted from actual canonical serialized bytes. The exact
wire equation is erased in native execution. -/
structure RawHeader (raw : Array UInt8) where
  fields : HeaderRLP.Fields
  exactWire : HeaderRLP.wire fields = .ok raw

private def rawRLPError : CanonicalRLP.Error → String
  | .resourceLimit => "header-rlp-resource-limit"
  | .malformed why => "header-rlp:" ++ why

/-- The existing bounded RLP decoder supplies flat byte-string fields.
Re-encoding must give the identical wire, including the list prefix. -/
def admitRawHeader (raw : Array UInt8) : Except String (RawHeader raw) := do
  let item ← (CanonicalRLP.decode raw).mapError rawRLPError
  let members ← (CanonicalRLP.children item).mapError rawRLPError
  if members.any (fun member => member.isList) then
    throw "header-rlp:nested member"
  let fields := members.map (fun member => member.payload)
  match hw : HeaderRLP.wire fields with
  | .error why => throw ("header-wire:" ++ reprStr why)
  | .ok encoded =>
    if he : encoded = raw then
      return { fields := fields, exactWire := by rw [hw, he] }
    else throw "header-wire:roundtrip mismatch"

/-- Kind: exact serialized input linkage.
Says: an admitted header re-encodes to the actual input bytes.
Does not say: complete RLP grammar refinement or canonical-chain membership. -/
theorem raw_header_exact (raw : Array UInt8) (out : RawHeader raw)
    (_h : admitRawHeader raw = .ok out) :
    HeaderRLP.wire out.fields = .ok raw := out.exactWire

inductive RawBlockError where
  | parentWire (reason : String)
  | childWire (reason : String)
  | block (reason : BlockHashRefusal)

structure RawBlockChecked (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child anchor declared : Array UInt8)
    (accounts : List WitnessAdmission.AccountInput) (entries : List SignedTransaction.RawEntry)
    (ws : List Withdrawal) where
  parentHeader : RawHeader parent
  childHeader : RawHeader child
  checked : BlockChecked a c parentHeader.fields childHeader.fields anchor declared accounts entries ws

/-- Both actual wire inputs are the sole authority for header fields.
The existing checked block runner supplies all execution and commitments. -/
def runRawBlock (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child anchor declared : Array UInt8)
    (accounts : List WitnessAdmission.AccountInput) (entries : List SignedTransaction.RawEntry)
    (ws : List Withdrawal) :
    Except RawBlockError (RawBlockChecked a c parent child anchor declared accounts entries ws) := do
  let p ← (admitRawHeader parent).mapError RawBlockError.parentWire
  let h ← (admitRawHeader child).mapError RawBlockError.childWire
  let checked ← (runBlock a c p.fields h.fields anchor declared accounts entries ws).mapError RawBlockError.block
  return ⟨p, h, checked⟩

/-- Kind: serialized execution boundary.
Says: the checked block uses the two exact encoded headers and carries the
actual signed execution equation for those fields.
Does not say: the parent anchor or beacon root is consensus-authenticated. -/
theorem raw_block_source (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child anchor declared : Array UInt8)
    (accounts : List WitnessAdmission.AccountInput) (entries : List SignedTransaction.RawEntry)
    (ws : List Withdrawal)
    (out : RawBlockChecked a c parent child anchor declared accounts entries ws)
    (_h : runRawBlock a c parent child anchor declared accounts entries ws = .ok out) :
    HeaderRLP.wire out.parentHeader.fields = .ok parent ∧
    HeaderRLP.wire out.childHeader.fields = .ok child ∧
    runSigned a c out.parentHeader.fields out.childHeader.fields accounts entries =
      .accepted out.checked.execution :=
  ⟨out.parentHeader.exactWire, out.childHeader.exactWire, out.checked.ran⟩

#print axioms raw_header_exact
#print axioms raw_block_source

/-- Wire admission for the bounded Cancun withdrawal list. Resource
refusals are distinct from malformed or unsupported wire shapes. -/
private def withdrawalRLPError : CanonicalRLP.Error → String
  | .resourceLimit => "withdrawal-rlp-resource-limit"
  | .malformed why => "withdrawal-rlp:" ++ why

private def decodeWithdrawal (item : CanonicalRLP.Item) : Except String Withdrawal := do
  let fields ← (CanonicalRLP.children item).mapError withdrawalRLPError
  match fields.toList with
  | [i, v, addr, m] =>
    if addr.isList || addr.payload.size != 20 then throw "withdrawal-rlp:address"
    let index ← (CanonicalRLP.scalar i 8).mapError withdrawalRLPError
    let validatorIndex ← (CanonicalRLP.scalar v 8).mapError withdrawalRLPError
    let amount ← (CanonicalRLP.scalar m 8).mapError withdrawalRLPError
    if amount == 0 then throw "withdrawal-rlp:zero amount"
    return { index := index, validatorIndex := validatorIndex, address := addr.payload, amount := amount }
  | _ => throw "withdrawal-rlp:arity"

/-- Re-encode the exact ordered withdrawal records with the existing
commitment encoder. Cancun permits at most sixteen withdrawals. -/
def withdrawalsWire (ws : List Withdrawal) : Except String (Array UInt8) := do
  if !TransactionList.countFits 16 ws then throw "withdrawal-rlp:count"
  let values ← ws.mapM fun w => (withdrawalBytes w).mapError (fun _ => "withdrawal-rlp:shape")
  return OrderedCommitments.listRLP values.toArray

structure RawWithdrawals (raw : Array UInt8) where
  records : List Withdrawal
  exactWire : withdrawalsWire records = .ok raw

def admitRawWithdrawals (raw : Array UInt8) : Except String (RawWithdrawals raw) := do
  let item ← (CanonicalRLP.decode raw).mapError withdrawalRLPError
  let members ← (CanonicalRLP.children item).mapError withdrawalRLPError
  if members.size > 16 then throw "withdrawal-rlp:count"
  let records ← members.toList.mapM decodeWithdrawal
  match hw : withdrawalsWire records with
  | .error why => throw why
  | .ok encoded =>
    if he : encoded = raw then
      return { records := records, exactWire := by rw [hw, he] }
    else throw "withdrawal-rlp:roundtrip mismatch"

/-- Kind: exact wire linkage.
Says: an admitted withdrawal list re-encodes to the supplied bytes.
Does not say: complete RLP grammar refinement or consensus authentication. -/
theorem raw_withdrawals_exact (raw : Array UInt8) (out : RawWithdrawals raw)
    (_h : admitRawWithdrawals raw = .ok out) :
    withdrawalsWire out.records = .ok raw := out.exactWire

inductive RawBodyError where
  | withdrawals (reason : String)
  | block (reason : RawBlockError)

structure RawBodyChecked (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child anchor declared raw : Array UInt8)
    (accounts : List WitnessAdmission.AccountInput) (entries : List SignedTransaction.RawEntry) where
  withdrawals : RawWithdrawals raw
  block : RawBlockChecked a c parent child anchor declared accounts entries withdrawals.records

/-- The raw withdrawal list is the sole withdrawal authority, including
the list used for balance credits and the checked withdrawal commitment. -/
def runRawBody (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child anchor declared raw : Array UInt8)
    (accounts : List WitnessAdmission.AccountInput) (entries : List SignedTransaction.RawEntry) :
    Except RawBodyError (RawBodyChecked a c parent child anchor declared raw accounts entries) := do
  let ws ← (admitRawWithdrawals raw).mapError RawBodyError.withdrawals
  let block ← (runRawBlock a c parent child anchor declared accounts entries ws.records).mapError RawBodyError.block
  return ⟨ws, block⟩

/-- Kind: executable settlement linkage.
Says: the admitted exact wire supplies the same ordered records as actual
settlement and withdrawal-root verification.
Does not say: canonical-chain membership or complete Ethereum refinement. -/
theorem raw_body_source (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child anchor declared raw : Array UInt8)
    (accounts : List WitnessAdmission.AccountInput) (entries : List SignedTransaction.RawEntry)
    (out : RawBodyChecked a c parent child anchor declared raw accounts entries)
    (_h : runRawBody a c parent child anchor declared raw accounts entries = .ok out) :
    withdrawalsWire out.withdrawals.records = .ok raw ∧
    settleWithdrawals out.block.checked.execution out.withdrawals.records = .ok out.block.checked.settled ∧
    withdrawalRoot a out.withdrawals.records = .ok out.block.checked.withdrawal ∧
    out.block.checked.withdrawal = HeaderRLP.field out.block.childHeader.fields 16 :=
  ⟨out.withdrawals.exactWire, out.block.checked.credits, out.block.checked.withdrawalComputed,
    out.block.checked.withdrawalMatches⟩

#print axioms raw_withdrawals_exact
#print axioms raw_body_source

/-- Body-list transport failures, not a block-validity judgement. -/
private def transactionRLPError : CanonicalRLP.Error → String
  | .resourceLimit => "transaction-list-resource-limit"
  | .malformed why => "transaction-list-rlp:" ++ why

private def transactionMember (item : CanonicalRLP.Item) : Except String (Array UInt8) := do
  if item.isList then return item.encoded
  let tag := (item.payload[0]?).getD 0
  if item.payload.isEmpty || tag ≥ 128 then
    throw "transaction-list-rlp:expected legacy list or typed bytes"
  if tag != 1 && tag != 2 && tag != 3 then
    throw "transaction-list-type-unavailable"
  return item.payload

/-- EIP-2718 block list encoding, distinct from the transaction trie values.
Legacy entries are list items; typed entries are RLP byte strings. -/
def transactionsWire (entries : List SignedTransaction.RawEntry) : Except String (Array UInt8) := do
  if !TransactionList.countFits TransactionList.maxTransactions entries ||
      entries.foldl (fun n e => n + e.raw.size) 0 > TransactionList.maxInputBytes then
    throw "transaction-list-resource-limit"
  if entries.any (fun e => e.raw.isEmpty) then throw "transaction-list-rlp:empty member"
  return OrderedCommitments.listRLP (entries.toArray.map fun e =>
    if (e.raw[0]?).getD 0 ≥ 192 then e.raw else OrderedCommitments.bytesRLP e.raw)

structure RawTransactions (raw : Array UInt8) where
  entries : List SignedTransaction.RawEntry
  exactWire : transactionsWire entries = .ok raw

/-- Bounded outer RLP admission; reuse the signed-list member walker rather
than the 4096-byte trie-node decoder. Fuel is positional resource policy,
not a transaction field. Signature/envelope semantics remain in runSigned. -/
def admitRawTransactions (raw : Array UInt8) (fuels : List Nat) :
    Except String (RawTransactions raw) := do
  if raw.size > TransactionList.maxInputBytes ||
      !TransactionList.countFits TransactionList.maxTransactions fuels ||
      fuels.foldl (· + ·) 0 > TransactionList.maxReservedFuel then
    throw "transaction-list-resource-limit"
  let h ← (CanonicalRLP.readHeader raw 0 raw.size).mapError transactionRLPError
  if h.stop != raw.size then throw "transaction-list-rlp:trailing bytes"
  if !h.isList then throw "transaction-list-rlp:expected list"
  (CanonicalRLP.validateSegments raw (raw.size + 1) [⟨0, raw.size, 0⟩]).mapError transactionRLPError
  let item : CanonicalRLP.Item := ⟨true, raw.extract h.payloadStart h.stop, raw⟩
  let members ← (SignedTransaction.members item TransactionList.maxTransactions).mapError
    (fun e => match e with
      | .resourceLimit => "transaction-list-resource-limit"
      | _ => "transaction-list-rlp:member")
  if members.size != fuels.length then throw "transaction-list-fuel-count"
  let raws ← members.mapM transactionMember
  let fuelArray := fuels.toArray
  let entries : List SignedTransaction.RawEntry :=
    (raws.mapIdx fun i bytes => ⟨bytes, (fuelArray[i]?).getD 0⟩).toList
  match hw : transactionsWire entries with
  | .error why => throw why
  | .ok encoded =>
    if he : encoded = raw then
      return { entries := entries, exactWire := by rw [hw, he] }
    else throw "transaction-list-rlp:roundtrip mismatch"

/-- Kind: exact serialized input linkage.
Says: the ordered admitted entries re-encode to the supplied block list.
Does not say: the envelopes have valid signatures or the RLP grammar is complete. -/
theorem raw_transactions_exact (raw : Array UInt8) (fuels : List Nat) (out : RawTransactions raw)
    (_h : admitRawTransactions raw fuels = .ok out) :
    transactionsWire out.entries = .ok raw := out.exactWire

inductive RawTransactionsError where
  | transactions (reason : String)
  | body (reason : RawBodyError)

structure RawTransactionsChecked (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child anchor declared withdrawals raw : Array UInt8)
    (accounts : List WitnessAdmission.AccountInput) where
  transactions : RawTransactions raw
  body : RawBodyChecked a c parent child anchor declared withdrawals accounts transactions.entries

/-- Execute and commit the very same ordered signed bytes admitted from the
block transaction list. No decoded transaction fields are accepted here. -/
def runRawTransactions (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child anchor declared withdrawals raw : Array UInt8)
    (accounts : List WitnessAdmission.AccountInput) (fuels : List Nat) :
    Except RawTransactionsError
      (RawTransactionsChecked a c parent child anchor declared withdrawals raw accounts) := do
  let txs ← (admitRawTransactions raw fuels).mapError RawTransactionsError.transactions
  let body ← (runRawBody a c parent child anchor declared withdrawals accounts txs.entries).mapError RawTransactionsError.body
  return ⟨txs, body⟩

/-- Kind: executable linkage.
Says: the same admitted entries feed actual signed execution and ordered
commitments, including equality to the child's transaction root.
Does not say: full Ethereum refinement or consensus authentication. -/
theorem raw_transactions_source (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child anchor declared withdrawals raw : Array UInt8)
    (accounts : List WitnessAdmission.AccountInput) (fuels : List Nat)
    (out : RawTransactionsChecked a c parent child anchor declared withdrawals raw accounts)
    (_h : runRawTransactions a c parent child anchor declared withdrawals raw accounts fuels = .ok out) :
    transactionsWire out.transactions.entries = .ok raw ∧
    runSigned a c out.body.block.parentHeader.fields out.body.block.childHeader.fields
      accounts out.transactions.entries = .accepted out.body.block.checked.execution ∧
    OrderedCommitments.compute a out.transactions.entries out.body.block.checked.execution =
      .ok out.body.block.checked.roots ∧
    out.body.block.checked.roots.transactions = HeaderRLP.field out.body.block.childHeader.fields 4 :=
  ⟨out.transactions.exactWire, out.body.block.checked.ran, out.body.block.checked.computed,
    out.body.block.checked.txMatches⟩

#print axioms raw_transactions_exact
#print axioms raw_transactions_source

/-- The post-Shanghai execution block wire, with the canonical empty
ommer list required after the Merge. This is not an execution payload SSZ encoding. -/
def cancunBlockWire (header transactions withdrawals : Array UInt8) : Array UInt8 :=
  OrderedCommitments.listRLP #[header, transactions, #[0xc0], withdrawals]

structure RawCancunWire (raw : Array UInt8) where
  header : Array UInt8
  transactions : Array UInt8
  withdrawals : Array UInt8
  exactWire : cancunBlockWire header transactions withdrawals = raw

private def blockWireError : CanonicalRLP.Error → String
  | .resourceLimit => "block-wire-resource-limit"
  | .malformed why => "block-wire-rlp:" ++ why

/-- Local input bound, canonical outer list, exactly four list items and
empty ommers. The existing component admissions check their own semantics. -/
def admitCancunBlock (raw : Array UInt8) : Except String (RawCancunWire raw) := do
  if raw.size > TransactionList.maxInputBytes then throw "block-wire-resource-limit"
  let h ← (CanonicalRLP.readHeader raw 0 raw.size).mapError blockWireError
  if h.stop != raw.size then throw "block-wire-rlp:trailing bytes"
  if !h.isList then throw "block-wire-rlp:expected list"
  let item : CanonicalRLP.Item := ⟨true, raw.extract h.payloadStart h.stop, raw⟩
  let members ← (SignedTransaction.members item 5).mapError
    (fun e => match e with
      | .resourceLimit => "block-wire-rlp:arity"
      | _ => "block-wire-rlp:member")
  match members.toList with
  | [header, txs, ommers, ws] =>
    if !header.isList || !txs.isList || !ommers.isList || !ws.isList then
      throw "block-wire-rlp:expected list members"
    if ommers.encoded != #[0xc0] then throw "block-wire-rlp:nonempty ommers"
    (CanonicalRLP.validateSegments raw (raw.size + 1) [⟨0, raw.size, 0⟩]).mapError blockWireError
    if he : cancunBlockWire header.encoded txs.encoded ws.encoded = raw then
      return ⟨header.encoded, txs.encoded, ws.encoded, he⟩
    else throw "block-wire-rlp:roundtrip mismatch"
  | _ => throw "block-wire-rlp:arity"

/-- Kind: exact block wire linkage.
Says: the exact component bytes and canonical empty ommers reconstruct the input.
Does not say: the components have valid protocol semantics. -/
theorem cancun_block_wire_exact (raw : Array UInt8) (out : RawCancunWire raw)
    (_h : admitCancunBlock raw = .ok out) :
    cancunBlockWire out.header out.transactions out.withdrawals = raw := out.exactWire

inductive RawCancunBlockError where
  | wire (reason : String)
  | execution (reason : RawTransactionsError)

structure RawCancunChecked (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent anchor declared raw : Array UInt8)
    (accounts : List WitnessAdmission.AccountInput) where
  wire : RawCancunWire raw
  executed : RawTransactionsChecked a c parent wire.header anchor declared
    wire.withdrawals wire.transactions accounts

/-- The one serialized block supplies all child fields, signed bytes and
withdrawals. The parent anchor is still external, not consensus-authenticated. -/
def runCancunBlock (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent anchor declared raw : Array UInt8)
    (accounts : List WitnessAdmission.AccountInput) (fuels : List Nat) :
    Except RawCancunBlockError (RawCancunChecked a c parent anchor declared raw accounts) := do
  let wire ← (admitCancunBlock raw).mapError RawCancunBlockError.wire
  let executed ← (runRawTransactions a c parent wire.header anchor declared wire.withdrawals
    wire.transactions accounts fuels).mapError RawCancunBlockError.execution
  return ⟨wire, executed⟩

/-- Kind: executable composition.
Says: the exact block and component encodings link to actual signed execution
and all five commitment equalities.
Does not say: normative refinement, network admission or canonical-chain membership. -/
theorem cancun_block_source (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent anchor declared raw : Array UInt8) (accounts : List WitnessAdmission.AccountInput)
    (fuels : List Nat) (out : RawCancunChecked a c parent anchor declared raw accounts)
    (_h : runCancunBlock a c parent anchor declared raw accounts fuels = .ok out) :
    cancunBlockWire out.wire.header out.wire.transactions out.wire.withdrawals = raw ∧
    HeaderRLP.wire out.executed.body.block.childHeader.fields = .ok out.wire.header ∧
    transactionsWire out.executed.transactions.entries = .ok out.wire.transactions ∧
    withdrawalsWire out.executed.body.withdrawals.records = .ok out.wire.withdrawals ∧
    runSigned a c out.executed.body.block.parentHeader.fields
      out.executed.body.block.childHeader.fields accounts out.executed.transactions.entries =
      .accepted out.executed.body.block.checked.execution ∧
    out.executed.body.block.checked.stateRoot =
      HeaderRLP.field out.executed.body.block.childHeader.fields 3 ∧
    out.executed.body.block.checked.roots.transactions =
      HeaderRLP.field out.executed.body.block.childHeader.fields 4 ∧
    out.executed.body.block.checked.roots.receipts =
      HeaderRLP.field out.executed.body.block.childHeader.fields 5 ∧
    out.executed.body.block.checked.roots.logsBloom =
      HeaderRLP.field out.executed.body.block.childHeader.fields 6 ∧
    out.executed.body.block.checked.withdrawal =
      HeaderRLP.field out.executed.body.block.childHeader.fields 16 :=
  ⟨out.wire.exactWire, out.executed.body.block.childHeader.exactWire,
    out.executed.transactions.exactWire, out.executed.body.withdrawals.exactWire,
    out.executed.body.block.checked.ran, out.executed.body.block.checked.stateMatches,
    out.executed.body.block.checked.txMatches, out.executed.body.block.checked.receiptMatches,
    out.executed.body.block.checked.bloomMatches, out.executed.body.block.checked.withdrawalMatches⟩

#print axioms cancun_block_wire_exact
#print axioms cancun_block_source

/-- Both blocks use actual serialized admission. The second parent is the
first admitted header, with the digest already checked by the first run. -/
structure TwoBlockChecked (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent anchor firstHash firstRaw secondHash secondRaw : Array UInt8)
    (firstAccounts secondAccounts : List WitnessAdmission.AccountInput)
    (firstFuels secondFuels : List Nat) where
  first : RawCancunChecked a c parent anchor firstHash firstRaw firstAccounts
  firstRun : runCancunBlock a c parent anchor firstHash firstRaw firstAccounts firstFuels = .ok first
  second : RawCancunChecked a c first.wire.header firstHash secondHash secondRaw secondAccounts
  secondRun : runCancunBlock a c first.wire.header firstHash secondHash secondRaw secondAccounts secondFuels = .ok second
  continuity : HeaderRLP.field second.executed.body.block.parentHeader.fields 3 =
    first.executed.body.block.checked.stateRoot

inductive TwoBlockError where
  | first (reason : RawCancunBlockError)
  | second (reason : RawCancunBlockError)
  | continuity

/-- Bounded two-block replay. No second external parent or parent digest
is accepted. A failed second execution returns no successful prefix. -/
def runTwoBlocks (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent anchor firstHash firstRaw secondHash secondRaw : Array UInt8)
    (firstAccounts secondAccounts : List WitnessAdmission.AccountInput)
    (firstFuels secondFuels : List Nat) :
    Except TwoBlockError
      (TwoBlockChecked a c parent anchor firstHash firstRaw secondHash secondRaw
        firstAccounts secondAccounts firstFuels secondFuels) := do
  match hfirst : runCancunBlock a c parent anchor firstHash firstRaw firstAccounts firstFuels with
  | .error e => throw (.first e)
  | .ok first =>
    match hsecond : runCancunBlock a c first.wire.header firstHash secondHash secondRaw
        secondAccounts secondFuels with
    | .error e => throw (.second e)
    | .ok second =>
      if h : HeaderRLP.field second.executed.body.block.parentHeader.fields 3 =
          first.executed.body.block.checked.stateRoot then
        return ⟨first, hfirst, second, hsecond, h⟩
      else throw .continuity

/-- Kind: executable state continuity.
Says: both exact blocks execute, the second uses the first checked header
and digest input, and its admitted parent state root equals the first
computed post-state root.
Does not say: the initial anchor is canonical, or that the fork is fully implemented. -/
theorem two_block_source (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent anchor firstHash firstRaw secondHash secondRaw : Array UInt8)
    (firstAccounts secondAccounts : List WitnessAdmission.AccountInput)
    (firstFuels secondFuels : List Nat)
    (out : TwoBlockChecked a c parent anchor firstHash firstRaw secondHash secondRaw
      firstAccounts secondAccounts firstFuels secondFuels)
    (_h : runTwoBlocks a c parent anchor firstHash firstRaw secondHash secondRaw
      firstAccounts secondAccounts firstFuels secondFuels = .ok out) :
    runCancunBlock a c parent anchor firstHash firstRaw firstAccounts firstFuels = .ok out.first ∧
    runCancunBlock a c out.first.wire.header firstHash secondHash secondRaw
      secondAccounts secondFuels = .ok out.second ∧
    HeaderRLP.field out.second.executed.body.block.parentHeader.fields 3 =
      out.first.executed.body.block.checked.stateRoot :=
  ⟨out.firstRun, out.secondRun, out.continuity⟩

#print axioms two_block_source

/-- A replay item contains no caller-supplied parent authority. -/
structure ReplayInput where
  declared : Array UInt8
  raw : Array UInt8
  accounts : List WitnessAdmission.AccountInput
  fuels : List Nat

structure ReplayCursor where
  header : Array UInt8
  digest : Array UInt8
  stateRoot : Option (Array UInt8)

def nextReplayCursor (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (start : ReplayCursor) (input : ReplayInput)
    (out : RawCancunChecked a c start.header start.digest input.declared input.raw input.accounts) :
    ReplayCursor :=
  ⟨out.wire.header, input.declared, some out.executed.body.block.checked.stateRoot⟩

/-- Proof-only trace over the entire ordered input list. Intermediate checked
results and their equations are erased by the native compiler. -/
inductive ReplayTrace (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance) :
    ReplayCursor → List ReplayInput → ReplayCursor → Prop where
  | done (start : ReplayCursor) : ReplayTrace a c start [] start
  | step {start finish : ReplayCursor} {rest : List ReplayInput}
      (input : ReplayInput)
      (out : RawCancunChecked a c start.header start.digest input.declared input.raw input.accounts)
      (ran : runCancunBlock a c start.header start.digest input.declared input.raw
        input.accounts input.fuels = .ok out)
      (continuity : start.stateRoot = none ∨ start.stateRoot =
        some (HeaderRLP.field out.executed.body.block.parentHeader.fields 3))
      (tail : ReplayTrace a c (nextReplayCursor a c start input out) rest finish) :
      ReplayTrace a c start (input :: rest) finish

structure ReplayChecked (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (start : ReplayCursor) (inputs : List ReplayInput) where
  final : ReplayCursor
  trace : ReplayTrace a c start inputs final

inductive ReplayError where
  | empty
  | resourceLimit
  | execution (index : Nat) (reason : RawCancunBlockError)
  | continuity (index : Nat)

def maxReplayBlocks : Nat := 16

/-- At most fuel block calls and stack frames, with a fixed public bound of
16. Every successful result covers the complete remaining list. -/
private def runReplayAux (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance) :
    (fuel index : Nat) → (start : ReplayCursor) → (inputs : List ReplayInput) →
      Except ReplayError (ReplayChecked a c start inputs)
  | _, _, start, [] => .ok ⟨start, .done start⟩
  | 0, _, _, _ :: _ => .error .resourceLimit
  | n + 1, index, start, input :: rest =>
    match h : runCancunBlock a c start.header start.digest input.declared input.raw
        input.accounts input.fuels with
    | .error e => .error (.execution index e)
    | .ok out =>
      if hc : start.stateRoot = none ∨ start.stateRoot =
          some (HeaderRLP.field out.executed.body.block.parentHeader.fields 3) then
        match runReplayAux a c n (index + 1) (nextReplayCursor a c start input out) rest with
        | .error e => .error e
        | .ok tail => .ok ⟨tail.final, .step input out h hc tail.trace⟩
      else .error (.continuity index)

/-- Kind: bounded admission predicate equivalence.
Says: the bounded prefix inspection admits exactly the lists within the bound.
Does not say: an admitted block is valid, or give a native time measurement. -/
theorem replay_count_fits (n : Nat) (xs : List ReplayInput) :
    TransactionList.countFits n xs = true ↔ xs.length ≤ n := by
  induction n generalizing xs with
  | zero =>
    cases xs <;> simp [TransactionList.countFits]
  | succ n ih =>
    cases xs with
    | nil => simp [TransactionList.countFits]
    | cons x rest =>
      simpa [TransactionList.countFits, List.length_cons, Nat.succ_le_succ_iff] using ih rest

def runReplay (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent anchor : Array UInt8) (inputs : List ReplayInput) :
    Except ReplayError (ReplayChecked a c ⟨parent, anchor, none⟩ inputs) :=
  if !TransactionList.countFits maxReplayBlocks inputs then .error .resourceLimit
  else if inputs.isEmpty then .error .empty
  else runReplayAux a c maxReplayBlocks 0 ⟨parent, anchor, none⟩ inputs

/-- Kind: whole-entry executable equivalence.
Says: bounded-prefix admission preserves the previous length-based entry,
including refusal precedence and the complete dependent result.
Does not say: normative Ethereum refinement or a native cost theorem. -/
theorem replay_entry_equiv (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent anchor : Array UInt8) (inputs : List ReplayInput) :
    runReplay a c parent anchor inputs =
      (if inputs.length > maxReplayBlocks then .error .resourceLimit
       else if inputs.isEmpty then .error .empty
       else runReplayAux a c maxReplayBlocks 0 ⟨parent, anchor, none⟩ inputs) := by
  by_cases h : inputs.length > maxReplayBlocks
  · have hf : TransactionList.countFits maxReplayBlocks inputs = false := by
      cases he : TransactionList.countFits maxReplayBlocks inputs with
      | false => rfl
      | true =>
        exact False.elim (Nat.not_le_of_gt h ((replay_count_fits maxReplayBlocks inputs).mp he))
    simp [runReplay, hf, h]
  · have hf : TransactionList.countFits maxReplayBlocks inputs = true :=
      (replay_count_fits maxReplayBlocks inputs).mpr (Nat.le_of_not_gt h)
    simp [runReplay, hf, h]

/-- Kind: executable replay linkage.
Says: every input in order has an actual successful runCancunBlock equation;
the next cursor is derived from its checked output, and every later parent
state root matches the prior computed root.
Does not say: the external initial anchor is canonical or the fork complete. -/
theorem replay_source (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent anchor : Array UInt8) (inputs : List ReplayInput)
    (out : ReplayChecked a c ⟨parent, anchor, none⟩ inputs)
    (_h : runReplay a c parent anchor inputs = .ok out) :
    ReplayTrace a c ⟨parent, anchor, none⟩ inputs out.final := out.trace

/-- Kind: local resource policy.
Says: the public replay entry refuses a list above its fixed block bound.
Does not say: such a chain is invalid under Ethereum consensus. -/
theorem replay_limit (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent anchor : Array UInt8) (inputs : List ReplayInput)
    (h : inputs.length > maxReplayBlocks) :
    runReplay a c parent anchor inputs = .error .resourceLimit := by
  rw [replay_entry_equiv]
  simp only [if_pos h]

#print axioms replay_count_fits
#print axioms replay_entry_equiv
#print axioms replay_source
#print axioms replay_limit

/-- Kind: executable prefix failure composition.
Says: every checked prefix fixes the cursor for the next actual block call;
a failure there returns its original reason at the prefix-adjusted index.
Does not say: the failing block is necessarily consensus-invalid. -/
private theorem replay_aux_prefix_execution_failure
    (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    {start finish : ReplayCursor} {prior : List ReplayInput}
    (tr : ReplayTrace a c start prior finish) :
    ∀ (fuel index : Nat) (bad : ReplayInput) (rest : List ReplayInput)
      (reason : RawCancunBlockError),
      prior.length < fuel →
      runCancunBlock a c finish.header finish.digest bad.declared bad.raw
        bad.accounts bad.fuels = .error reason →
      runReplayAux a c fuel index start (prior ++ bad :: rest) =
        .error (.execution (index + prior.length) reason) := by
  induction tr with
  | done start =>
    intro fuel index bad rest reason hf hb
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ hf)
    | succ fuel =>
      simp only [List.nil_append, List.length_nil, Nat.add_zero, runReplayAux]
      split
      · rename_i e he
        have hEq : e = reason := Except.error.inj (he.symm.trans hb)
        subst e
        rfl
      · rename_i out he
        simp [hb] at he
  | step input out ran continuity tail ih =>
    intro fuel index bad rest reason hf hb
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ hf)
    | succ fuel =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hf
      have ht := ih fuel (index + 1) bad rest reason hf hb
      simp only [List.cons_append, runReplayAux, List.length_cons]
      split
      · rename_i e he
        simp [ran] at he
      · rename_i result hr
        have hEq : result = out := Except.ok.inj (hr.symm.trans ran)
        subst result
        rw [dif_pos continuity, ht]
        simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- Kind: public executable failure linkage.
Says: under the public replay size bound, a checked prefix followed by a
failing actual block call returns its exact zero-based index and reason,
regardless of subsequent decoded rows; no successful prefix is returned.
Does not say: transport parsing is complete or the failure is consensus-invalid. -/
theorem replay_prefix_execution_refused
    (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent anchor : Array UInt8) (prior : List ReplayInput) (finish : ReplayCursor)
    (bad : ReplayInput) (rest : List ReplayInput) (reason : RawCancunBlockError)
    (tr : ReplayTrace a c ⟨parent, anchor, none⟩ prior finish)
    (bounded : (prior ++ bad :: rest).length ≤ maxReplayBlocks)
    (hb : runCancunBlock a c finish.header finish.digest bad.declared bad.raw
      bad.accounts bad.fuels = .error reason) :
    runReplay a c parent anchor (prior ++ bad :: rest) =
      .error (.execution prior.length reason) := by
  have hn : (prior ++ bad :: rest).isEmpty = false := by
    cases prior <;> rfl
  have hf : prior.length < maxReplayBlocks := by
    simp only [List.length_append, List.length_cons] at bounded
    omega
  have hnot : ¬ (prior ++ bad :: rest).length > maxReplayBlocks :=
    Nat.not_lt.mpr bounded
  rw [replay_entry_equiv, if_neg hnot]
  simpa [hn] using
    (replay_aux_prefix_execution_failure a c tr maxReplayBlocks 0 bad rest reason hf hb)

/-- Kind: raw wire refusal linkage.
Says: a failing raw block admission after a checked prefix returns the
wire reason and exact replay index, before any later decoded row.
Does not say: every malformed Ethereum encoding is detected or transport errors
are modelled by the decoded replay entry. -/
theorem replay_prefix_wire_refused
    (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent anchor : Array UInt8) (prior : List ReplayInput) (finish : ReplayCursor)
    (bad : ReplayInput) (rest : List ReplayInput) (why : String)
    (tr : ReplayTrace a c ⟨parent, anchor, none⟩ prior finish)
    (bounded : (prior ++ bad :: rest).length ≤ maxReplayBlocks)
    (hw : admitCancunBlock bad.raw = .error why) :
    runReplay a c parent anchor (prior ++ bad :: rest) =
      .error (.execution prior.length (.wire why)) := by
  apply replay_prefix_execution_refused a c parent anchor prior finish bad rest
    (.wire why) tr bounded
  simp [runCancunBlock, hw, Except.mapError] <;> rfl

#print axioms replay_prefix_execution_refused
#print axioms replay_prefix_wire_refused

/-- Kind: executable trace sufficiency.
Says: enough fuel for a checked trace returns its exact final cursor,
including the empty internal suffix.
Does not say: the trace covers all valid Ethereum blocks. -/
private theorem replay_aux_trace_complete
    (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    {start finish : ReplayCursor} {inputs : List ReplayInput}
    (tr : ReplayTrace a c start inputs finish) :
    ∀ (fuel index : Nat), inputs.length ≤ fuel →
      runReplayAux a c fuel index start inputs = .ok ⟨finish, tr⟩ := by
  induction tr with
  | done start =>
    intro fuel index hf
    cases fuel <;> rfl
  | step input out ran continuity tail ih =>
    intro fuel index hf
    cases fuel with
    | zero =>
      simp only [List.length_cons] at hf
      omega
    | succ fuel =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at hf
      have ht := ih fuel (index + 1) hf
      simp only [runReplayAux]
      split
      · rename_i e he
        simp [ran] at he
      · rename_i result hr
        have hEq : result = out := Except.ok.inj (hr.symm.trans ran)
        subst result
        rw [dif_pos continuity, ht] <;> rfl

/-- Kind: public executable trace sufficiency.
Says: a complete checked trace of a nonempty bounded list is sufficient
for the actual replay entry to return exactly its final cursor.
Together with replay_source this connects both directions of the trace relation.
Does not say: normative Ethereum completeness, or that the initial anchor is canonical. -/
theorem replay_trace_complete
    (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent anchor : Array UInt8) (inputs : List ReplayInput) (finish : ReplayCursor)
    (tr : ReplayTrace a c ⟨parent, anchor, none⟩ inputs finish)
    (nonempty : inputs.isEmpty = false)
    (bounded : inputs.length ≤ maxReplayBlocks) :
    runReplay a c parent anchor inputs = .ok ⟨finish, tr⟩ := by
  have hnot : ¬ inputs.length > maxReplayBlocks := Nat.not_lt.mpr bounded
  rw [replay_entry_equiv, if_neg hnot]
  simpa [nonempty] using
    (replay_aux_trace_complete a c tr maxReplayBlocks 0 bounded)

#print axioms replay_trace_complete

/-- Kind: checked trace composition.
Says: two adjacent checked traces sharing the exact intermediate cursor
compose over the concatenated serialized input list.
Does not say: either trace establishes a canonical chain anchor. -/
theorem replay_trace_append
    (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    {start middle finish : ReplayCursor} {xs ys : List ReplayInput}
    (left : ReplayTrace a c start xs middle)
    (right : ReplayTrace a c middle ys finish) :
    ReplayTrace a c start (xs ++ ys) finish := by
  revert right
  induction left with
  | done start =>
    intro right
    simpa only [List.nil_append] using right
  | step input out ran continuity tail ih =>
    intro right
    exact .step input out ran continuity (ih right)

/-- Kind: executable replay composition.
Says: adjacent checked traces imply the actual public replay returns the
same final cursor on their concatenation, within its existing admission bound.
Does not say: independent chunk anchors are safe, arbitrary-length replay
is admitted, or Ethereum's normative transition is complete. -/
theorem replay_append_complete
    (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent anchor : Array UInt8) (xs ys : List ReplayInput)
    (middle finish : ReplayCursor)
    (left : ReplayTrace a c ⟨parent, anchor, none⟩ xs middle)
    (right : ReplayTrace a c middle ys finish)
    (nonempty : (xs ++ ys).isEmpty = false)
    (bounded : (xs ++ ys).length ≤ maxReplayBlocks) :
    runReplay a c parent anchor (xs ++ ys) =
      .ok ⟨finish, replay_trace_append a c left right⟩ :=
  replay_trace_complete a c parent anchor (xs ++ ys) finish
    (replay_trace_append a c left right) nonempty bounded

#print axioms replay_trace_append
#print axioms replay_append_complete

end EVMCleanroom.BeaconRootsPrelude

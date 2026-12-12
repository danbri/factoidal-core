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
/-- EIP-3675 constant, independently checked as Keccak256(RLP([])).
    This is the ommers hash, not the empty trie root. -/
def emptyOmmersHash : Array UInt8 :=
  #[0x1d, 0xcc, 0x4d, 0xe8, 0xde, 0xc7, 0x5d, 0x7a,
    0xab, 0x85, 0xb5, 0x67, 0xb6, 0xcc, 0xd4, 0x1a,
    0xd3, 0x12, 0x45, 0x1b, 0x94, 0x8a, 0x74, 0x13,
    0xf0, 0xa1, 0x42, 0xfd, 0x40, 0xd4, 0x93, 0x47]

/-- Explicit post-Merge context only. EIP-4399 permits nonzero mixHash/PREVRANDAO.
    The underlying wire checker retains its width and canonical encoding checks. -/
abbrev PostMergeConstants (h : HeaderRLP.Fields) : Prop :=
  HeaderRLP.field h 1 = emptyOmmersHash ∧
  HeaderRLP.field h 7 = #[] ∧
  HeaderRLP.field h 14 = Array.replicate 8 0

structure PostMergeChecked (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (accounts : List WitnessAdmission.AccountInput)
    (entries : List SignedTransaction.RawEntry) where
  joint : Checked a c parent child accounts entries
  parentConstants : PostMergeConstants parent
  childConstants : PostMergeConstants child

inductive PostMergeRefusal where
  | parentConstants
  | childConstants
  | joint (error : Refusal)

/-- A separate restricted entry, not a complete post-Merge block or CL verdict.
    Both headers must satisfy the EIP-3675 constants before signed execution.
    The original joint entry remains available for synthetic transaction fixtures. -/
def runPostMerge (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (accounts : List WitnessAdmission.AccountInput)
    (entries : List SignedTransaction.RawEntry) :
    Except PostMergeRefusal (PostMergeChecked a c parent child accounts entries) :=
  if hp : PostMergeConstants parent then
    if hc : PostMergeConstants child then
      match run a c parent child accounts entries with
      | .error e => .error (.joint e)
      | .ok out => .ok ⟨out, hp, hc⟩
    else .error .childConstants
  else .error .parentConstants

/-- Kind: checked executable linkage.
Says: the restricted output binds both constant predicates to the same signed
execution and four child commitments.
Does not say: slot, RANDAO, canonical parent or complete block execution is authenticated. -/
theorem postMerge_checked_source (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (accounts : List WitnessAdmission.AccountInput)
    (entries : List SignedTransaction.RawEntry)
    (out : PostMergeChecked a c parent child accounts entries) :
    PostMergeConstants parent ∧ PostMergeConstants child ∧
    SignedTransaction.run a c parent child accounts entries = .accepted out.joint.execution ∧
    out.joint.stateRoot = HeaderRLP.field child 3 ∧
    out.joint.roots.transactions = HeaderRLP.field child 4 ∧
    out.joint.roots.receipts = HeaderRLP.field child 5 ∧
    out.joint.roots.logsBloom = HeaderRLP.field child 6 :=
  ⟨out.parentConstants, out.childConstants, out.joint.ran, out.joint.stateMatches,
    out.joint.txMatches, out.joint.receiptMatches, out.joint.bloomMatches⟩

/-- Kind: executable refusal.
Says: a failed parent constant predicate returns the parent refusal.
Does not say: a pre-Merge header is invalid under its own rules. -/
theorem postMerge_parent_refused (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (accounts : List WitnessAdmission.AccountInput)
    (entries : List SignedTransaction.RawEntry) (hp : ¬ PostMergeConstants parent) :
    runPostMerge a c parent child accounts entries = .error .parentConstants := by
  simp [runPostMerge, hp]

/-- Kind: executable refusal.
Says: after the parent constant check, a failed child predicate returns the child refusal.
Does not say: the other block rules have been implemented. -/
theorem postMerge_child_refused (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (accounts : List WitnessAdmission.AccountInput)
    (entries : List SignedTransaction.RawEntry)
    (hp : PostMergeConstants parent) (hc : ¬ PostMergeConstants child) :
    runPostMerge a c parent child accounts entries = .error .childConstants := by
  simp [runPostMerge, hp, hc]

#print axioms postMerge_checked_source
#print axioms postMerge_parent_refused
#print axioms postMerge_child_refused

/-- Restricted Engine API blockHash binding; the declared bytes are an input,
    not an authenticated consensus payload. -/
structure BlockHashChecked (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (declared : Array UInt8)
    (accounts : List WitnessAdmission.AccountInput)
    (entries : List SignedTransaction.RawEntry) where
  postMerge : PostMergeChecked a c parent child accounts entries
  wireBytes : Array UInt8
  digest : Nat
  computed : HeaderRLP.hash a child = .ok (wireBytes, digest)
  width : declared.size = 32
  digestMatches : digest = HeaderRLP.readNat #[declared] 0

inductive BlockHashRefusal where
  | hashWidth
  | header (error : HeaderRLP.Error)
  | hashMismatch
  | postMerge (error : PostMergeRefusal)
  | parentHashWidth
  | parentHeader (error : HeaderRLP.Error)
  | parentHashMismatch
  | withdrawalShape
  | withdrawalRoot (error : OrderedCommitments.Error)
  | withdrawalRootMismatch
  | withdrawalStateUnavailable

/-- Check the actual child RLP digest, then execute the same restricted
    post-Merge joint runner. This does not reconstruct the header from SSZ. -/
def runBlockHash (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (declared : Array UInt8)
    (accounts : List WitnessAdmission.AccountInput)
    (entries : List SignedTransaction.RawEntry) :
    Except BlockHashRefusal (BlockHashChecked a c parent child declared accounts entries) :=
  if hw : declared.size = 32 then
    match hh : HeaderRLP.hash a child with
    | .error e => .error (.header e)
    | .ok (wireBytes, digest) =>
      if hm : digest = HeaderRLP.readNat #[declared] 0 then
        match runPostMerge a c parent child accounts entries with
        | .error e => .error (.postMerge e)
        | .ok out => .ok ⟨out, wireBytes, digest, hh, hw, hm⟩
      else .error .hashMismatch
  else .error .hashWidth

/-- Kind: executable linkage.
Says: the output binds the exact encoded child digest and its declared
32-byte value to the same actual signed execution and checked commitments.
Does not say: cryptographic refinement, SSZ projection or full block validity. -/
theorem blockHash_checked_source (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (declared : Array UInt8)
    (accounts : List WitnessAdmission.AccountInput)
    (entries : List SignedTransaction.RawEntry)
    (out : BlockHashChecked a c parent child declared accounts entries) :
    HeaderRLP.hash a child = .ok (out.wireBytes, out.digest) ∧
    declared.size = 32 ∧ out.digest = HeaderRLP.readNat #[declared] 0 ∧
    SignedTransaction.run a c parent child accounts entries = .accepted out.postMerge.joint.execution ∧
    out.postMerge.joint.stateRoot = HeaderRLP.field child 3 ∧
    out.postMerge.joint.roots.transactions = HeaderRLP.field child 4 ∧
    out.postMerge.joint.roots.receipts = HeaderRLP.field child 5 ∧
    out.postMerge.joint.roots.logsBloom = HeaderRLP.field child 6 :=
  ⟨out.computed, out.width, out.digestMatches, out.postMerge.joint.ran,
    out.postMerge.joint.stateMatches, out.postMerge.joint.txMatches,
    out.postMerge.joint.receiptMatches, out.postMerge.joint.bloomMatches⟩

/-- Kind: executable refusal.
Says: wrong declared width returns no checked execution.
Does not say: other payload fields are valid. -/
theorem blockHash_width_refused (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (declared : Array UInt8)
    (accounts : List WitnessAdmission.AccountInput)
    (entries : List SignedTransaction.RawEntry) (hw : declared.size ≠ 32) :
    runBlockHash a c parent child declared accounts entries = .error .hashWidth := by
  simp [runBlockHash, hw]

/-- Kind: executable refusal.
Says: a canonical child digest unequal to the declared digest refuses.
Does not say: matching digests authenticate a consensus payload. -/
theorem blockHash_mismatch_refused (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (declared bytes : Array UInt8) (digest : Nat)
    (accounts : List WitnessAdmission.AccountInput)
    (entries : List SignedTransaction.RawEntry) (hw : declared.size = 32)
    (hh : HeaderRLP.hash a child = .ok (bytes, digest))
    (hm : digest ≠ HeaderRLP.readNat #[declared] 0) :
    runBlockHash a c parent child declared accounts entries = .error .hashMismatch := by
  simp only [runBlockHash, dif_pos hw]
  split <;> simp_all

#print axioms blockHash_checked_source
#print axioms blockHash_width_refused
#print axioms blockHash_mismatch_refused

/-- The expected parent hash is an explicit external anchor. This type
    does not establish where that anchor came from. -/
structure ParentBoundChecked (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (anchor declared : Array UInt8)
    (accounts : List WitnessAdmission.AccountInput)
    (entries : List SignedTransaction.RawEntry) where
  childChecked : BlockHashChecked a c parent child declared accounts entries
  parentWire : Array UInt8
  parentDigest : Nat
  computedParent : HeaderRLP.hash a parent = .ok (parentWire, parentDigest)
  anchorWidth : anchor.size = 32
  anchorMatches : parentDigest = HeaderRLP.readNat #[anchor] 0

/-- Check the exact parent against the supplied anchor before executing.
    The existing child checker still performs its own parent-link and
    witness checks. This is not a consensus-authenticated anchor or a
    full block transition. -/
def runParentBound (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (anchor declared : Array UInt8)
    (accounts : List WitnessAdmission.AccountInput)
    (entries : List SignedTransaction.RawEntry) :
    Except BlockHashRefusal (ParentBoundChecked a c parent child anchor declared accounts entries) :=
  if hw : anchor.size = 32 then
    match hh : HeaderRLP.hash a parent with
    | .error e => .error (.parentHeader e)
    | .ok (parentWire, parentDigest) =>
      if hm : parentDigest = HeaderRLP.readNat #[anchor] 0 then
        match runBlockHash a c parent child declared accounts entries with
        | .error e => .error e
        | .ok out => .ok ⟨out, parentWire, parentDigest, hh, hw, hm⟩
      else .error .parentHashMismatch
  else .error .parentHashWidth

/-- Kind: executable linkage. The same parent header checked against the
    supplied anchor is used by the actual signed execution and state-root
    projection. Does not authenticate the external anchor or prove full
    block execution or cryptographic refinement. -/
theorem parentBound_checked_source (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (anchor declared : Array UInt8)
    (accounts : List WitnessAdmission.AccountInput)
    (entries : List SignedTransaction.RawEntry)
    (out : ParentBoundChecked a c parent child anchor declared accounts entries) :
    HeaderRLP.hash a parent = .ok (out.parentWire, out.parentDigest) ∧
    anchor.size = 32 ∧ out.parentDigest = HeaderRLP.readNat #[anchor] 0 ∧
    SignedTransaction.run a c parent child accounts entries =
      .accepted out.childChecked.postMerge.joint.execution ∧
    SparseSettlement.project a (HeaderRLP.field parent 3) accounts
      out.childChecked.postMerge.joint.execution.finalWitnesses
      out.childChecked.postMerge.joint.execution.storageResets =
        .ok out.childChecked.postMerge.joint.stateRoot ∧
    out.childChecked.postMerge.joint.stateRoot = HeaderRLP.field child 3 :=
  ⟨out.computedParent, out.anchorWidth, out.anchorMatches,
    out.childChecked.postMerge.joint.ran, out.childChecked.postMerge.joint.projected,
    out.childChecked.postMerge.joint.stateMatches⟩

theorem parentBound_width_refused (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (anchor declared : Array UInt8)
    (accounts : List WitnessAdmission.AccountInput)
    (entries : List SignedTransaction.RawEntry) (hw : anchor.size ≠ 32) :
    runParentBound a c parent child anchor declared accounts entries = .error .parentHashWidth := by
  simp [runParentBound, hw]

theorem parentBound_mismatch_refused (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (anchor declared bytes : Array UInt8) (digest : Nat)
    (accounts : List WitnessAdmission.AccountInput)
    (entries : List SignedTransaction.RawEntry) (hw : anchor.size = 32)
    (hh : HeaderRLP.hash a parent = .ok (bytes, digest))
    (hm : digest ≠ HeaderRLP.readNat #[anchor] 0) :
    runParentBound a c parent child anchor declared accounts entries = .error .parentHashMismatch := by
  simp only [runParentBound, dif_pos hw]
  split <;> simp_all

#print axioms parentBound_checked_source
#print axioms parentBound_width_refused
#print axioms parentBound_mismatch_refused

/-! EIP-4895 body commitment, not yet the post-transaction balance credits. -/
structure Withdrawal where
  index : Nat
  validatorIndex : Nat
  address : Array UInt8
  amount : Nat

def withdrawalBytes (w : Withdrawal) : Except BlockHashRefusal (Array UInt8) := do
  if w.index ≥ 2^64 || w.validatorIndex ≥ 2^64 || w.address.size != 20 ||
      w.amount = 0 || w.amount ≥ 2^64 then throw .withdrawalShape
  return OrderedCommitments.listRLP #[
    SignedTransaction.encodeScalar w.index, SignedTransaction.encodeScalar w.validatorIndex,
    OrderedCommitments.bytesRLP w.address, SignedTransaction.encodeScalar w.amount]

/-- Trie keys are positions in the payload, not the global withdrawal index. -/
def withdrawalRoot (a : Keccak.Acceptance) (ws : List Withdrawal) :
    Except BlockHashRefusal (Array UInt8) := do
  if !TransactionList.countFits 16 ws then throw .withdrawalShape
  let values ← ws.mapM withdrawalBytes
  match OrderedCommitments.root a values with
  | .error e => throw (.withdrawalRoot e)
  | .ok root => return root

structure WithdrawalsBoundChecked (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (anchor declared : Array UInt8)
    (accounts : List WitnessAdmission.AccountInput) (entries : List SignedTransaction.RawEntry)
    (ws : List Withdrawal) where
  parentChecked : ParentBoundChecked a c parent child anchor declared accounts entries
  root : Array UInt8
  computed : withdrawalRoot a ws = .ok root
  rootMatches : root = HeaderRLP.field child 16
  empty : ws.isEmpty = true

/-- Only empty withdrawals can currently reach the transaction-only state
    checker. Nonempty lists with a matching root are unavailable, not invalid.
    EIP-4788 and consensus authentication remain outside this entry. -/
def runWithdrawalsBound (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (anchor declared : Array UInt8)
    (accounts : List WitnessAdmission.AccountInput) (entries : List SignedTransaction.RawEntry)
    (ws : List Withdrawal) :
    Except BlockHashRefusal (WithdrawalsBoundChecked a c parent child anchor declared accounts entries ws) :=
  match hr : withdrawalRoot a ws with
  | .error e => .error e
  | .ok root =>
    if hm : root = HeaderRLP.field child 16 then
      if he : ws.isEmpty = true then
        match runParentBound a c parent child anchor declared accounts entries with
        | .error e => .error e
        | .ok out => .ok ⟨out, root, hr, hm, he⟩
      else .error .withdrawalStateUnavailable
    else .error .withdrawalRootMismatch

/-- Kind: executable linkage.
Says: checked output binds the supplied withdrawal list root and empty list
to the actual signed execution.
Does not say: nonempty withdrawals settle or the consensus list is authentic. -/
theorem withdrawalsBound_checked_source (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (anchor declared : Array UInt8)
    (accounts : List WitnessAdmission.AccountInput) (entries : List SignedTransaction.RawEntry)
    (ws : List Withdrawal)
    (out : WithdrawalsBoundChecked a c parent child anchor declared accounts entries ws) :
    withdrawalRoot a ws = .ok out.root ∧ out.root = HeaderRLP.field child 16 ∧
    ws.isEmpty = true ∧ SignedTransaction.run a c parent child accounts entries =
      .accepted out.parentChecked.childChecked.postMerge.joint.execution :=
  ⟨out.computed, out.rootMatches, out.empty, out.parentChecked.childChecked.postMerge.joint.ran⟩

/-- Kind: executable refusal.
Says: a correctly committed nonempty list returns unavailable before the signed runner.
Does not say: the withdrawal list is protocol-valid. -/
theorem withdrawalsBound_nonempty_refused (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (anchor declared root : Array UInt8)
    (accounts : List WitnessAdmission.AccountInput) (entries : List SignedTransaction.RawEntry)
    (ws : List Withdrawal) (hr : withdrawalRoot a ws = .ok root)
    (hm : root = HeaderRLP.field child 16) (he : ws.isEmpty ≠ true) :
    runWithdrawalsBound a c parent child anchor declared accounts entries ws =
      .error .withdrawalStateUnavailable := by
  unfold runWithdrawalsBound
  split <;> simp_all

/-- Kind: executable refusal.
Says: mismatch between the computed root and header field 16 refuses.
Does not say: matching roots establish full block validity. -/
theorem withdrawalsBound_mismatch_refused (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (anchor declared root : Array UInt8)
    (accounts : List WitnessAdmission.AccountInput) (entries : List SignedTransaction.RawEntry)
    (ws : List Withdrawal) (hr : withdrawalRoot a ws = .ok root)
    (hm : root ≠ HeaderRLP.field child 16) :
    runWithdrawalsBound a c parent child anchor declared accounts entries ws =
      .error .withdrawalRootMismatch := by
  unfold runWithdrawalsBound
  split <;> simp_all

#print axioms withdrawalsBound_checked_source
#print axioms withdrawalsBound_nonempty_refused
#print axioms withdrawalsBound_mismatch_refused


/-! Restricted post-transaction withdrawal settlement. The input inventory
is the actual signed execution result; no caller-supplied settled values.
The old empty-only entry remains as a retained baseline. -/
structure WithdrawalState where
  witnesses : List CallTransaction.WitnessAccount
  resets : List Nat

def creditRecord (w : CallTransaction.WitnessAccount) (amount : Nat) :
    CallTransaction.WitnessAccount :=
  { w with present := true, balance := w.balance + amount * 1000000000 }

/-- Kind: executable record equation.
Says: a credit changes presence and adds Gwei converted to Wei, preserving
the address, nonce, code, slot inventory and residual storage metadata.
Does not say: the record was authenticated or the amount fits the balance. -/
theorem credit_record_fields (w : CallTransaction.WitnessAccount) (amount : Nat) :
    (creditRecord w amount).present = true ∧
    (creditRecord w amount).balance = w.balance + amount * 1000000000 ∧
    (creditRecord w amount).address = w.address ∧
    (creditRecord w amount).nonce = w.nonce ∧
    (creditRecord w amount).code = w.code ∧
    (creditRecord w amount).storage = w.storage ∧
    (creditRecord w amount).residualStorage = w.residualStorage :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A missing recipient is not evidence of account absence. Only an admitted
record may be credited. Recreation of an absent settled account discards
the old storage trie, including any unopened branches. -/
def creditOne (state : WithdrawalState) (w : Withdrawal) :
    Except BlockHashRefusal WithdrawalState := do
  let _ ← withdrawalBytes w
  let address := HeaderRLP.readNat #[w.address] 0
  match state.witnesses.find? (fun account => account.address == address) with
  | none => throw .withdrawalStateUnavailable
  | some old =>
    if !old.validAuthenticated then throw .withdrawalStateUnavailable
    let next := creditRecord old w.amount
    if !next.validAuthenticated then throw .withdrawalStateUnavailable
    let resets := if !old.present && !state.resets.contains address then
      address :: state.resets else state.resets
    let witnesses := state.witnesses.map (fun account =>
      if account.address == address then creditRecord account w.amount else account)
    return { witnesses := witnesses, resets := resets }

/-- The signed runner admits unique addresses and bounds the final inventory.
Retain explicit bounds here as well; a local resource refusal is unavailable. -/
def settleWithdrawals (execution : TransactionList.Result) (ws : List Withdrawal) :
    Except BlockHashRefusal WithdrawalState := do
  if !TransactionList.countFits 16 ws ||
      !TransactionList.countFits CallTransaction.maxAccounts execution.finalWitnesses ||
      !TransactionList.countFits TransactionList.maxTransactions execution.storageResets then
    throw .withdrawalStateUnavailable
  if !(decide ((execution.finalWitnesses.map (·.address)).Nodup)) then
    throw .withdrawalStateUnavailable
  ws.foldlM creditOne { witnesses := execution.finalWitnesses, resets := execution.storageResets }

structure DigestBound (a : Keccak.Acceptance) (header : HeaderRLP.Fields)
    (declared : Array UInt8) where
  wire : Array UInt8
  digest : Nat
  computed : HeaderRLP.hash a header = .ok (wire, digest)
  width : declared.size = 32
  digestMatches : digest = HeaderRLP.readNat #[declared] 0

def bindDigest (a : Keccak.Acceptance) (header : HeaderRLP.Fields)
    (declared : Array UInt8) (widthError mismatch : BlockHashRefusal)
    (headerError : HeaderRLP.Error → BlockHashRefusal) :
    Except BlockHashRefusal (DigestBound a header declared) :=
  if hw : declared.size = 32 then
    match hh : HeaderRLP.hash a header with
    | .error e => .error (headerError e)
    | .ok (wire, digest) =>
      if hm : digest = HeaderRLP.readNat #[declared] 0 then
        .ok ⟨wire, digest, hh, hw, hm⟩
      else .error mismatch
  else .error widthError

structure SettledWithdrawalsChecked (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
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
  ran : SignedTransaction.run a c parent child accounts entries = .accepted execution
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
parent anchor is external and EIP-4788 is not processed here. The final
state comparison occurs only after executing the signed bytes and settling
the ordered withdrawals. No partial commitment is returned on refusal. -/
def runSettledWithdrawalsBound (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (anchor declared : Array UInt8)
    (accounts : List WitnessAdmission.AccountInput) (entries : List SignedTransaction.RawEntry)
    (ws : List Withdrawal) :
    Except BlockHashRefusal (SettledWithdrawalsChecked a c parent child anchor declared accounts entries ws) := do
  match hw : withdrawalRoot a ws with
  | .error e => throw e
  | .ok withdrawal =>
    if hwm : withdrawal = HeaderRLP.field child 16 then
      let parentBound ← bindDigest a parent anchor .parentHashWidth .parentHashMismatch .parentHeader
      let childBound ← bindDigest a child declared .hashWidth .hashMismatch .header
      if hpc : PostMergeConstants parent then
        if hcc : PostMergeConstants child then
          match hr : SignedTransaction.run a c parent child accounts entries with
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
Does not say: full Ethereum refinement, canonical anchor, or complete system
operations. -/
theorem settled_withdrawals_source (a : Keccak.Acceptance) (c : SecpRecovery.Acceptance)
    (parent child : HeaderRLP.Fields) (anchor declared : Array UInt8)
    (accounts : List WitnessAdmission.AccountInput) (entries : List SignedTransaction.RawEntry)
    (ws : List Withdrawal)
    (out : SettledWithdrawalsChecked a c parent child anchor declared accounts entries ws) :
    HeaderRLP.hash a parent = .ok (out.parentBound.wire, out.parentBound.digest) ∧
    out.parentBound.digest = HeaderRLP.readNat #[anchor] 0 ∧
    HeaderRLP.hash a child = .ok (out.childBound.wire, out.childBound.digest) ∧
    out.childBound.digest = HeaderRLP.readNat #[declared] 0 ∧
    withdrawalRoot a ws = .ok out.withdrawal ∧
    out.withdrawal = HeaderRLP.field child 16 ∧
    SignedTransaction.run a c parent child accounts entries = .accepted out.execution ∧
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

#print axioms credit_record_fields
#print axioms settled_withdrawals_source

end EVMCleanroom.JointCommitments

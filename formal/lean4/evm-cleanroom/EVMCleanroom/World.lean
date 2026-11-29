import EVMCleanroom.Frame

/-!
# Transaction-scoped multi-account state and per-account frame isolation

Each account has independent storage, code, balance and nonce. A transaction
records the original values of all storage slots before any frame is run.
Account and slot warmth and the refund counter are transaction-scoped.
`frameInput` projects the current account's journal into an interpreter
frame, while `commitFrame` writes its current storage, warmth and refund
back. The world-aware CALL dispatcher uses these operations at suspension
and resumption boundaries. The standalone `runAt` runs one frame and
commits only on success. The world is a functional journal without trie
authentication.
-/

namespace EVMCleanroom.World

structure Account where
  balance : Nat := 0
  nonce : Nat := 0
  code : Array UInt8 := #[]
  storage : Nat → Nat := fun _ => 0
  /-- The host's statement that the account's pre-transaction storage is
      nonempty (a nonempty storage root). The functional `storage` map cannot
      decide this. Only the EIP-7610 creation-collision check reads it. -/
  hasStorage : Bool := false

/-- Account presence or absence and storage membership proved by the host. -/
structure WitnessCoverage where
  account : Nat → Bool
  slot : Nat → Nat → Bool

/-- Original storage is captured once at the transaction boundary, not at
    the beginning of each subsequent execution frame. -/
structure TxWorld where
  accounts : Nat → Account
  original : Nat → Nat → Nat
  warmSlots : Nat → Nat → Bool := fun _ _ => false
  warmAddresses : Nat → Bool := fun _ => false
  refund : Int := 0
  logsRev : List LogEntry := []
  /-- The standalone fixtures use total maps. Authenticated replay supplies an explicit domain. -/
  witnessed : Option WitnessCoverage := none
  keccakAcceptance : Option Keccak.Acceptance := none
  /-- The chain identifier supplied by a selected chain environment. Not a
      signed-transaction or consensus-authenticated datum in this model. -/
  chainId : Nat := 0
  /-- Effective price derived upstream from the actual signed transaction;
      still an unverified input in the current restricted runner. -/
  effectiveGasPrice : Nat := 0
  /-- Supplied block header context, not yet authenticated by Lean state replay. -/
  blockCoinbase : Nat := 0
  blockTimestamp : Nat := 0
  blockNumber : Nat := 0
  blockPrevRandao : Nat := 0
  blockGasLimit : Nat := 0
  blockBaseFee : Nat := 0
  /-- Unauthenticated externally selected blob base fee for a selected Cancun+ fork. -/
  blockBlobBaseFee : Nat := 0
  /-- Immutable, ordered transaction context installed by the transaction
      adapter. Neither the signed envelope nor sidecars are authenticated here. -/
  txBlobHashes : Array Word := #[]
  /-- EIP-1153 transient storage, per account. Journalled with the frame and
      every CALL/CREATE checkpoint, and empty at every transaction boundary. -/
  transient : Nat → Nat → Nat := fun _ _ => 0
  /-- Host-supplied recent block hashes for BLOCKHASH, oldest first. -/
  blockHashes : Array Nat := #[]
  /-- Accounts created by CREATE/CREATE2 in this transaction (EIP-6780). -/
  created : Nat → Bool := fun _ => false
  /-- Accounts registered by SELFDESTRUCT for deletion at transaction end,
      most recent first (EIP-6780: only accounts created in this transaction). -/
  toDelete : List Nat := []
  /-- Distinct persistent storage keys written after creation in witness mode.
      The selected world carries this finite journal through CALL checkpoints. -/
  createdSlotWrites : List (Nat × Nat) := []

/-- The active precompile addresses of a fork: 1 through `limit`, plus
    P256VERIFY at 0x100 when `p256` (EIP-7951, Osaka). Berlin through Shanghai
    use limit 9, Cancun 0x0a (EIP-4844), Prague 0x11 (EIP-2537). This is the
    single definition of the precompile part of the EIP-2929 initial access set. -/
structure PrecompileSet where
  limit : Nat
  p256 : Bool := false
  deriving DecidableEq, Repr

def PrecompileSet.active (set : PrecompileSet) (address : Nat) : Bool :=
  decide (1 ≤ address ∧ address ≤ set.limit) || (set.p256 && address == 0x100)

def PrecompileSet.berlin : PrecompileSet := ⟨9, false⟩
def PrecompileSet.cancun : PrecompileSet := ⟨0x0a, false⟩
def PrecompileSet.prague : PrecompileSet := ⟨0x11, false⟩
def PrecompileSet.osaka : PrecompileSet := ⟨0x11, true⟩

/-- A transaction world whose initial access set is exactly the given
    fork's active precompiles (the transaction entry adds sender, recipient,
    coinbase and the access list). -/
def beginTransactionWith (precompiles : PrecompileSet) (accounts : Nat → Account) : TxWorld :=
  { accounts := accounts
    original := fun address slot => (accounts address).storage slot
    warmAddresses := precompiles.active }

/-- Fixture worlds without a selected fork use the Berlin-to-Shanghai set. -/
def beginTransaction (accounts : Nat → Account) : TxWorld :=
  beginTransactionWith .berlin accounts

/-- Kind: transaction boundary (EIP-2929).
    Says: every active precompile of the selected set is warm when a
    transaction world is created, and no other address is.
    Does not say: which set a given fork selects (see `CallTransaction.Fork.precompiles`). -/
theorem beginTransactionWith_warm (set : PrecompileSet) (accounts : Nat → Account) (address : Nat) :
    (beginTransactionWith set accounts).warmAddresses address = set.active address := rfl

/-- Kind: specification check.
    Says: the Osaka set contains P256VERIFY (0x100) and the BLS12-381 range
    through 0x11, and the Cancun set ends at point evaluation (0x0a).
    Does not say: that each precompile is implemented. -/
theorem precompileSet_members :
    PrecompileSet.osaka.active 0x100 = true ∧ PrecompileSet.osaka.active 0x11 = true ∧
    PrecompileSet.osaka.active 0x12 = false ∧ PrecompileSet.cancun.active 0x0a = true ∧
    PrecompileSet.cancun.active 0x0b = false ∧ PrecompileSet.cancun.active 0x100 = false ∧
    PrecompileSet.berlin.active 0x0a = false := by decide

#print axioms beginTransactionWith_warm
#print axioms precompileSet_members

/-- The identity precompile is initially warm on EIP-2929-era transactions,
    independent of whether any CALL has yet executed. -/
theorem beginTransaction_identity_warm (accounts : Nat → Account) :
    (beginTransaction accounts).warmAddresses 4 = true := rfl

/-- Ordinary fixture contract addresses are not implicitly warmed. -/
theorem beginTransaction_ordinary_cold (accounts : Nat → Account) :
    (beginTransaction accounts).warmAddresses 0xc3 = false := rfl

#print axioms beginTransaction_identity_warm
#print axioms beginTransaction_ordinary_cold

def TxWorld.hasAccount (w : TxWorld) (address : Nat) : Bool :=
  match w.witnessed with
  | none => true
  | some coverage => coverage.account address

/-- A transaction-local inventory cap, not an Ethereum validity rule. -/
def maxCreatedSlotWrites : Nat := 16384

def rememberCreatedSlot (w : TxWorld) (address key : Nat) : Except Error TxWorld :=
  if (address, key) ∈ w.createdSlotWrites then .ok w
  else if w.createdSlotWrites.length ≥ maxCreatedSlotWrites then .error .resourceLimit
  else .ok { w with createdSlotWrites := (address, key) :: w.createdSlotWrites }

/-- Kind: executable journal boundary.
    Says: any successful recording contains the requested address and key.
    Does not say: the caller actually executed an SSTORE or the trie is canonical. -/
theorem rememberCreatedSlot_recorded (w next : TxWorld) (address key : Nat)
    (h : rememberCreatedSlot w address key = .ok next) :
    (address, key) ∈ next.createdSlotWrites := by
  unfold rememberCreatedSlot at h
  split at h
  · rename_i present
    cases h
    exact present
  · split at h
    · cases h
    · cases h
      simp

/-- Kind: resource boundary.
    Says: a new key beyond the transaction-local journal cap is refused.
    Does not say: this cap is an Ethereum consensus limit. -/
theorem rememberCreatedSlot_full (w : TxWorld) (address key : Nat)
    (hFresh : (address, key) ∉ w.createdSlotWrites)
    (hFull : maxCreatedSlotWrites ≤ w.createdSlotWrites.length) :
    rememberCreatedSlot w address key = .error .resourceLimit := by
  simp [rememberCreatedSlot, hFresh, hFull]

#print axioms rememberCreatedSlot_recorded
#print axioms rememberCreatedSlot_full

/-- Replace one account while keeping transaction-original storage and context. -/
def putAccount (w : TxWorld) (address : Nat) (account : Account) : TxWorld :=
  { w with accounts := fun other => if other = address then account else w.accounts other }

/-- Project one account's transaction-scoped storage into Frame.run. -/
def frameInput (w : TxWorld) (address gas : Nat)
    (readOnly : Bool := false) (profile : Profile := .shanghaiPlus)
    (originAddress : Nat := 0) (callerAddress : Nat := 0) : State :=
  { code := (w.accounts address).code
    gas := gas
    currentAddress := address
    txOrigin := originAddress
    chainId := w.chainId
    effectiveGasPrice := w.effectiveGasPrice
    blockCoinbase := w.blockCoinbase
    blockTimestamp := w.blockTimestamp
    blockNumber := w.blockNumber
    blockPrevRandao := w.blockPrevRandao
    blockGasLimit := w.blockGasLimit
    blockBaseFee := w.blockBaseFee
    blockBlobBaseFee := w.blockBlobBaseFee
    txBlobHashes := w.txBlobHashes
    blockHashes := w.blockHashes
    logsRev := w.logsRev
    keccakAcceptance := w.keccakAcceptance
    callerAddress := callerAddress
    callValue := 0
    selfBalance := (w.accounts address).balance
    readOnly := readOnly
    profile := profile
    storage := {
      original := w.original address
      current := (w.accounts address).storage
      warm := w.warmSlots address
      refund := w.refund
      transient := w.transient address
    } }

/-- The executing address and its pre-instruction balance come from the
    supplied transaction world. This is the actual executable projection
    consumed by the CALL context opcodes, not a detached specification. -/
theorem frameInput_address (w : TxWorld) (address gas : Nat) :
    (frameInput w address gas).currentAddress = address := rfl

theorem frameInput_balance (w : TxWorld) (address gas : Nat) :
    (frameInput w address gas).selfBalance =
      (w.accounts address).balance := rfl

/-- Actual frame entry reads the transaction world's chain selection.
    Nested CALL creates its child through this same projection. -/
theorem frameInput_chainId (w : TxWorld) (address gas : Nat)
    (readOnly : Bool) (profile : Profile) (originAddress callerAddress : Nat) :
    (frameInput w address gas readOnly profile originAddress callerAddress).chainId = w.chainId := rfl

/-- The real world/frame adapter preserves the supplied effective tx price and
    post-Merge header mix, including on nested CALL entry. No signature or
    beacon-head authentication is implied. -/
theorem frameInput_feeAndRandao (w : TxWorld) (address gas : Nat)
    (readOnly : Bool) (profile : Profile) (originAddress callerAddress : Nat) :
    (frameInput w address gas readOnly profile originAddress callerAddress).effectiveGasPrice =
      w.effectiveGasPrice ∧
    (frameInput w address gas readOnly profile originAddress callerAddress).blockPrevRandao =
      w.blockPrevRandao := ⟨rfl, rfl⟩

/-- Actual nested-CALL frame projection preserves the supplied blob gas price. -/
theorem frameInput_blobBaseFee (w : TxWorld) (address gas : Nat)
    (readOnly : Bool) (profile : Profile) (originAddress callerAddress : Nat) :
    (frameInput w address gas readOnly profile originAddress callerAddress).blockBlobBaseFee =
      w.blockBlobBaseFee := rfl

/-- Kind: executable projection.
    Says: real account frame entry receives the world's ordered transaction
    hash list for every caller, address, static flag and opcode profile.
    Does not say: the list was authenticated or admitted by a transaction. -/
theorem frameInput_txBlobHashes (w : TxWorld) (address gas : Nat)
    (readOnly : Bool) (profile : Profile) (originAddress callerAddress : Nat) :
    (frameInput w address gas readOnly profile originAddress callerAddress).txBlobHashes =
      w.txBlobHashes := rfl

/-- Each world-to-frame projection supplies the same block fields, including for nested CALL. -/
theorem frameInput_blockEnvironment (w : TxWorld) (address gas : Nat)
    (readOnly : Bool) (profile : Profile) (originAddress callerAddress : Nat) :
    (frameInput w address gas readOnly profile originAddress callerAddress).blockCoinbase = w.blockCoinbase ∧
    (frameInput w address gas readOnly profile originAddress callerAddress).blockTimestamp = w.blockTimestamp ∧
    (frameInput w address gas readOnly profile originAddress callerAddress).blockNumber = w.blockNumber ∧
    (frameInput w address gas readOnly profile originAddress callerAddress).blockGasLimit = w.blockGasLimit ∧
    (frameInput w address gas readOnly profile originAddress callerAddress).blockBaseFee = w.blockBaseFee :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem frameInput_value_zero (w : TxWorld) (address gas : Nat) :
    (frameInput w address gas).callValue = 0 := rfl

/-- Projection.
    Says: the executable frame receives the supplied static flag and opcode profile.
    Does not say: which opcode or fork rules the frame interpreter implements. -/
theorem frameInput_context (w : TxWorld) (address gas : Nat)
    (readOnly : Bool) (profile : Profile) :
    (frameInput w address gas readOnly profile).readOnly = readOnly ∧
    (frameInput w address gas readOnly profile).profile = profile :=
  ⟨rfl, rfl⟩

/-- World frame entry preserves explicitly supplied caller and transaction origin. -/
theorem frameInput_participants (w : TxWorld) (address gas : Nat)
    (readOnly : Bool) (profile : Profile) (originAddress callerAddress : Nat) :
    (frameInput w address gas readOnly profile originAddress callerAddress).txOrigin = originAddress ∧
    (frameInput w address gas readOnly profile originAddress callerAddress).callerAddress = callerAddress :=
  ⟨rfl, rfl⟩

#print axioms frameInput_address
#print axioms frameInput_chainId
#print axioms frameInput_blobBaseFee
#print axioms frameInput_txBlobHashes
#print axioms frameInput_blockEnvironment
#print axioms frameInput_feeAndRandao
#print axioms frameInput_participants
#print axioms frameInput_balance
#print axioms frameInput_value_zero
#print axioms frameInput_context

/-- Write a frame's storage journal to its account before child entry or
    after successful completion. The other accounts retain their records. -/
def commitFrame (w : TxWorld) (address : Nat) (out : State) : TxWorld :=
  let updated := { w.accounts address with storage := out.storage.current }
  { w with
    accounts := fun other => if other = address then updated else w.accounts other
    warmSlots := fun other key =>
      if other = address then out.storage.warm key else w.warmSlots other key
    refund := out.storage.refund
    transient := fun other => if other = address then out.storage.transient else w.transient other
    logsRev := out.logsRev }

/-- Kind: transaction-context preservation.
    Says: committing any frame journal retains the world's hash context,
    even if the supplied frame itself contains a different list.
    Does not say: arbitrary caller-created frames have consistent context. -/
theorem commitFrame_txBlobHashes (w : TxWorld) (address : Nat) (out : State) :
    (commitFrame w address out).txBlobHashes = w.txBlobHashes := rfl

#print axioms commitFrame_txBlobHashes

/-- A result is not a transaction receipt or a block-state root. REVERT
    and exceptional halts deliberately return the unmodified pre-frame
    world and the interpreter's remaining gas. -/
inductive Outcome where
  | stopped (world : TxWorld) (gasRemaining : Nat)
  | returned (world : TxWorld) (gasRemaining offset length : Nat)
  | reverted (world : TxWorld) (gasRemaining offset length : Nat)
  | exceptional (world : TxWorld) (gasRemaining : Nat) (reason : Error)
  | unsupported (reason : Error)

def runAt (fuel : Nat) (world : TxWorld) (address gas : Nat)
    (readOnly : Bool := false) (profile : Profile := .shanghaiPlus) : Outcome :=
  match Frame.run fuel (frameInput world address gas readOnly profile) with
  | .stopped out => .stopped (commitFrame world address out) out.gas
  | .returned out offset length =>
      .returned (commitFrame world address out) out.gas offset length
  | .reverted out offset length =>
      .reverted world out.gas offset length
  | .exceptional out reason =>
      .exceptional world out.gas reason
  | .unsupported reason => .unsupported reason

/-- No account other than the executing account can be changed by
    committing a frame, regardless of its bytecode or storage updates. -/
theorem commitFrame_other_account (w : TxWorld) (address other : Nat)
    (out : State) (h : other ≠ address) :
    (commitFrame w address out).accounts other = w.accounts other := by
  simp [commitFrame, h]

/-- The current executing account cannot change its balance or nonce
    merely by running this storage-only frame. Value transfer is a
    distinct, not-yet-implemented operation. -/
theorem commitFrame_own_balance (w : TxWorld) (address : Nat)
    (out : State) :
    ((commitFrame w address out).accounts address).balance =
      (w.accounts address).balance := by
  simp [commitFrame]

theorem commitFrame_own_nonce (w : TxWorld) (address : Nat)
    (out : State) :
    ((commitFrame w address out).accounts address).nonce =
      (w.accounts address).nonce := by
  simp [commitFrame]

theorem commitFrame_own_code (w : TxWorld) (address : Nat)
    (out : State) :
    ((commitFrame w address out).accounts address).code =
      (w.accounts address).code := by
  simp [commitFrame]

/-- No number of intra-transaction writes can rewrite the original
    pre-transaction snapshot, even across different accounts. -/
theorem commitFrame_original (w : TxWorld) (address other key : Nat)
    (out : State) :
    (commitFrame w address out).original other key =
      w.original other key := rfl

theorem commitFrame_other_warmth (w : TxWorld) (address other key : Nat)
    (out : State) (h : other ≠ address) :
    (commitFrame w address out).warmSlots other key =
      w.warmSlots other key := by
  simp [commitFrame, h]

/-- Real Frame.run REVERT restores the *whole* world, not just the
    executing account; consequently the parent's already-committed
    account changes survive a failed child-like sequential frame. -/
theorem runAt_revert_world_unchanged (fuel : Nat) (w result : TxWorld)
    (address gas remaining offset length : Nat)
    (h : runAt fuel w address gas =
      .reverted result remaining offset length) :
    result = w := by
  cases hr : Frame.run fuel (frameInput w address gas) with
  | stopped s => simp [runAt, hr] at h
  | returned s off len => simp [runAt, hr] at h
  | reverted s off len =>
    have hc : Outcome.reverted w s.gas off len =
        Outcome.reverted result remaining offset length := by
      simpa [runAt, hr] using h
    injection hc with hw _ _ _
    exact hw.symm
  | exceptional s e => simp [runAt, hr] at h
  | unsupported e => simp [runAt, hr] at h

/-- Exceptional frame execution likewise preserves the entry world. -/
theorem runAt_exception_world_unchanged (fuel : Nat) (w result : TxWorld)
    (address gas remaining : Nat) (reason : Error)
    (h : runAt fuel w address gas =
      .exceptional result remaining reason) :
    result = w := by
  cases hr : Frame.run fuel (frameInput w address gas) with
  | stopped s => simp [runAt, hr] at h
  | returned s off len => simp [runAt, hr] at h
  | reverted s off len => simp [runAt, hr] at h
  | exceptional s e =>
    have hc : Outcome.exceptional w s.gas e =
        Outcome.exceptional result remaining reason := by
      simpa [runAt, hr] using h
    injection hc with hw _ _
    exact hw.symm
  | unsupported e => simp [runAt, hr] at h

#print axioms commitFrame_other_account
#print axioms commitFrame_own_balance
#print axioms commitFrame_own_nonce
#print axioms commitFrame_own_code
#print axioms commitFrame_original
#print axioms commitFrame_other_warmth
#print axioms runAt_revert_world_unchanged
#print axioms runAt_exception_world_unchanged

end EVMCleanroom.World

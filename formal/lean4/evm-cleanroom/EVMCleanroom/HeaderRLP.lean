import EVMCleanroom.HeaderChain
import EVMCleanroom.Keccak
import EVMCleanroom.Core

/-! Bounded canonical RLP encoding of mainnet legacy and London-family
headers through Prague (before Osaka). The header fields are untrusted byte strings,
not an authenticated block. The same checked fields supply the link,
gas and fee data. No external hashing implementation is used. -/
namespace EVMCleanroom.HeaderRLP

abbrev Fields := Array (Array UInt8)
def shanghaiTime : Nat := 1681338455
def cancunTime : Nat := 1710338135
def pragueTime : Nat := 1746612311
def osakaTime : Nat := 1764798551

inductive Error where
  | unsupportedLayout
  | invalidShape
  | laterFork
  | wrongForkShape
  | parentBlobGasUsed
  | childBlobGasUsed
  | excessBlobGasMismatch
  | blobFeeUnavailable
  | blobFeeResourceLimit
  | chain (e : HeaderChain.Error)
  deriving Repr

def field (h : Fields) (i : Nat) : Array UInt8 := (h[i]?).getD #[]

def readNat (h : Fields) (i : Nat) : Nat :=
  (field h i).foldl (fun acc b => acc * 256 + b.toNat) 0

def minimal (b : Array UInt8) (maxBytes : Nat) : Bool :=
  b.size <= maxBytes && (b.isEmpty || (b[0]?).getD 0 != 0)

def layout (h : Fields) : Bool :=
  h.size == 15 || h.size == 16 || h.size == 17 ||
  h.size == 20 || h.size == 21

/-- The execution header field count follows mainnet activation, not the
caller-supplied count. Osaka and later are refused separately. -/
def expectedFieldCount (number timestamp : Nat) : Nat :=
  if timestamp >= pragueTime then 21
  else if timestamp >= cancunTime then 20
  else if timestamp >= shanghaiTime then 17
  else if number >= HeaderChain.londonHeight then 16
  else 15

def forkShape (h : Fields) : Bool :=
  h.size == expectedFieldCount (readNat h 8) (readNat h 11) &&
    (readNat h 11 < shanghaiTime || readNat h 8 >= HeaderChain.londonHeight)

def validShape (h : Fields) : Bool :=
  (field h 0).size == 32 && (field h 1).size == 32 &&
  (field h 2).size == 20 && (field h 3).size == 32 &&
  (field h 4).size == 32 && (field h 5).size == 32 &&
  (field h 6).size == 256 && minimal (field h 7) 32 &&
  minimal (field h 8) 8 && minimal (field h 9) 8 &&
  minimal (field h 10) 8 && minimal (field h 11) 8 &&
  (field h 12).size <= 32 && (field h 13).size == 32 &&
  (field h 14).size == 8 &&
  (h.size < 16 || minimal (field h 15) 32) &&
  (h.size < 17 || (field h 16).size == 32) &&
  (h.size < 20 || (minimal (field h 17) 8 &&
    minimal (field h 18) 8 && (field h 19).size == 32)) &&
  (h.size < 21 || (field h 20).size == 32)

/-- Only used after the fixed header layout and widths are checked:
every string and the complete payload fit in two length bytes. -/
private def lengthPrefix (shortBase longBase n : Nat) : Array UInt8 :=
  if n <= 55 then #[UInt8.ofNat (shortBase + n)]
  else if n < 256 then #[UInt8.ofNat (longBase + 1), UInt8.ofNat n]
  else #[UInt8.ofNat (longBase + 2), UInt8.ofNat (n / 256), UInt8.ofNat (n % 256)]

private def encodeString (b : Array UInt8) : Array UInt8 :=
  if b.size == 1 && (b[0]?).getD 0 < 128 then b
  else lengthPrefix 128 183 b.size ++ b

private def encodeFlat (h : Fields) : Array UInt8 :=
  let payload := h.foldl (fun acc b => acc ++ encodeString b) #[]
  lengthPrefix 192 247 payload.size ++ payload

def wire (h : Fields) : Except Error (Array UInt8) :=
  if !layout h then .error .unsupportedLayout
  else if !validShape h then .error .invalidShape
  else if readNat h 11 >= osakaTime then .error .laterFork
  else if !forkShape h then
    .error .wrongForkShape
  else .ok (encodeFlat h)

private def hashWire (acceptance : Keccak.Acceptance) (bytes : Array UInt8) : Nat :=
  Keccak.experimentalDigestWord acceptance (ByteView.ofArray bytes)

def hash (acceptance : Keccak.Acceptance) (h : Fields) :
    Except Error (Array UInt8 × Nat) :=
  match wire h with
  | .error e => .error e
  | .ok bytes => .ok (bytes, hashWire acceptance bytes)

def pairInput (parent child : Fields) (digest : Nat) : HeaderChain.Pair :=
  { parentNumber := readNat parent 8
    parentTimestamp := readNat parent 11
    parentHash := digest
    parentGasLimit := readNat parent 9
    parentGasUsed := readNat parent 10
    parentBaseFee := if parent.size >= 16 then some (readNat parent 15) else none
    childNumber := readNat child 8
    childTimestamp := readNat child 11
    childParentHash := readNat child 0
    childGasLimit := readNat child 9
    childGasUsed := readNat child 10
    childBaseFee := readNat child 15 }

/-- The modern header-pair profile enforces the absolute child gas
ceiling evidenced by the Cancun and Prague blockchain fixtures. The
historical arithmetic profile is unchanged. Preserve prior link, width
and fee refusals; wire encoding alone is not header admission. -/
def pairResult (p : HeaderChain.Pair) : Except Error Nat :=
  match HeaderChain.check p with
  | .error e => .error (.chain e)
  | .ok fee =>
    if cancunTime ≤ p.childTimestamp ∧ p.childTimestamp < osakaTime ∧
        2 ^ 63 ≤ p.childGasLimit then
      .error (.chain (.fee .invalidGasLimit))
    else .ok fee

/-- Kind: executable admission. Says: successful Cancun/Prague pair
admission enforces the absolute child gas ceiling.
Does not say: all header or historical fork rules are complete. -/
theorem pair_result_modern_ceiling (p : HeaderChain.Pair) (fee : Nat)
    (hstart : cancunTime ≤ p.childTimestamp)
    (hend : p.childTimestamp < osakaTime)
    (h : pairResult p = .ok fee) : p.childGasLimit < 2 ^ 63 := by
  by_cases hcap : 2 ^ 63 ≤ p.childGasLimit
  · cases hcheck : HeaderChain.check p <;>
      simp [pairResult, hcheck, hstart, hend, hcap] at h
  · exact Nat.lt_of_not_ge hcap

/-- Kind: executable refusal. Says: an otherwise admitted modern pair
at or above the exclusive ceiling is refused with the existing gas-limit error.
Does not say: the supplied parent is authenticated. -/
theorem pair_result_ceiling_refused (p : HeaderChain.Pair) (fee : Nat)
    (hstart : cancunTime ≤ p.childTimestamp)
    (hend : p.childTimestamp < osakaTime)
    (hcap : 2 ^ 63 ≤ p.childGasLimit)
    (h : HeaderChain.check p = .ok fee) :
    pairResult p = .error (.chain (.fee .invalidGasLimit)) := by
  simp [pairResult, h, hstart, hend, hcap]

/-- Kind: compatibility. Says: prior admissions below the ceiling
retain their exact fee.
Does not say: all sub-ceiling inputs are valid. -/
theorem pair_result_below_ceiling (p : HeaderChain.Pair) (fee : Nat)
    (hcap : p.childGasLimit < 2 ^ 63)
    (h : HeaderChain.check p = .ok fee) : pairResult p = .ok fee := by
  simp [pairResult, h, Nat.not_le.mpr hcap]

/-- Kind: compatibility. Says: every prior chain refusal propagates
unchanged, including link, width and resource errors.
Does not say: the earlier checker detects every invalid header. -/
theorem pair_result_chain_refused (p : HeaderChain.Pair) (e : HeaderChain.Error)
    (h : HeaderChain.check p = .error e) :
    pairResult p = .error (.chain e) := by
  simp [pairResult, h]

#print axioms pair_result_modern_ceiling
#print axioms pair_result_ceiling_refused
#print axioms pair_result_below_ceiling
#print axioms pair_result_chain_refused

/-- EIP-4844 and EIP-7691, before Osaka. The child timestamp selects
the target, including on the first Prague block. -/
def gasPerBlob : Nat := 131072

def blobTarget (timestamp : Nat) : Nat :=
  (if timestamp >= pragueTime then 6 else 3) * gasPerBlob

def blobMaximum (timestamp : Nat) : Nat :=
  (if timestamp >= pragueTime then 9 else 6) * gasPerBlob

def nextExcess (parentExcess parentUsed target : Nat) : Nat :=
  parentExcess + parentUsed - target

/-- Missing pre-Cancun fields have the protocol-defined zero value.
Only used by the pair checker after canonical wire admission. -/
def blobValue (h : Fields) (i : Nat) : Nat :=
  if readNat h 11 < cancunTime then 0 else readNat h i

def blobUsageValid (h : Fields) : Bool :=
  let used := blobValue h 17
  used <= blobMaximum (readNat h 11) && used % gasPerBlob == 0

def expectedExcess (parent child : Fields) : Nat :=
  nextExcess (blobValue parent 18) (blobValue parent 17)
    (blobTarget (readNat child 11))

def checkBlobGas (parent child : Fields) : Except Error Unit :=
  if readNat child 11 < cancunTime then .ok ()
  else if !blobUsageValid parent then .error .parentBlobGasUsed
  else if !blobUsageValid child then .error .childBlobGasUsed
  else if readNat child 18 ≠ expectedExcess parent child then .error .excessBlobGasMismatch
  else .ok ()

def pairResultWithBlobs (parent child : Fields) (digest : Nat) : Except Error Nat :=
  match pairResult (pairInput parent child digest) with
  | .error e => .error e
  | .ok fee =>
    match checkBlobGas parent child with
    | .error e => .error e
    | .ok () => .ok fee

/-- Kind: arithmetic. Says: excess saturates at zero below target.
Does not say: parent fields are authentic. -/
theorem excess_below_target (e u t : Nat) (h : e + u ≤ t) :
    nextExcess e u t = 0 := by
  unfold nextExcess
  omega

/-- Kind: arithmetic. Says: at or above target the subtraction loses no gas.
Does not say: the target belongs to a supported fork. -/
theorem excess_above_target (e u t : Nat) (h : t ≤ e + u) :
    nextExcess e u t + t = e + u := by
  unfold nextExcess
  omega

/-- Kind: executable admission. Says: no blob checks before Cancun.
Does not say: all earlier header rules have been implemented. -/
theorem blob_before_cancun (p c : Fields) (h : readNat c 11 < cancunTime) :
    checkBlobGas p c = .ok () := by
  simp [checkBlobGas, h]

/-- Kind: executable soundness. Says: a successful modern blob check
requires both declared use constraints and exact child recurrence.
Does not say: declared use equals the number of blobs in transactions. -/
theorem blob_check_sound (p c : Fields) (ht : cancunTime ≤ readNat c 11)
    (h : checkBlobGas p c = .ok ()) :
    blobUsageValid p = true ∧ blobUsageValid c = true ∧
      readNat c 18 = expectedExcess p c := by
  cases hp : blobUsageValid p <;> cases hc : blobUsageValid c <;>
    simp [checkBlobGas, Nat.not_lt.mpr ht, hp, hc] at h ⊢
  exact h

/-- Kind: composition. Says: a blob failure propagates after the legacy
pair checks succeed. Does not say: the legacy checker is complete. -/
theorem blob_pair_refused (p c : Fields) (d fee : Nat) (e : Error)
    (h : pairResult (pairInput p c d) = .ok fee)
    (hb : checkBlobGas p c = .error e) :
    pairResultWithBlobs p c d = .error e := by
  simp [pairResultWithBlobs, h, hb]

def checkPair (acceptance : Keccak.Acceptance) (parent child : Fields) :
    Except Error Nat :=
  match wire parent with
  | .error e => .error e
  | .ok bytes =>
    match wire child with
    | .error e => .error e
    | .ok _ => pairResultWithBlobs parent child (hashWire acceptance bytes)

/-- Kind: admission. Says: unsupported field count cannot produce wire bytes.
Does not say: all later fork headers are invalid. -/
theorem layout_refused (h : Fields) (hl : layout h = false) :
    wire h = .error .unsupportedLayout := by
  simp [wire, hl]

/-- Kind: admission. Says: malformed widths or integers refuse encoding.
Does not say: the supplied fields are authenticated. -/
theorem shape_refused (h : Fields) (hl : layout h = true)
    (hs : validShape h = false) : wire h = .error .invalidShape := by
  simp [wire, hl, hs]

/-- Kind: executable connection. Says: accepted bytes are the actual
ordered flat encoding. Does not say: independent RLP refinement is proved. -/
theorem wire_exact {h : Fields} {bytes : Array UInt8}
    (hw : wire h = .ok bytes) : bytes = encodeFlat h := by
  unfold wire at hw
  split at hw
  · simp at hw
  · split at hw
    · simp at hw
    · split at hw
      · simp at hw
      · split at hw
        · simp at hw
        · exact (Except.ok.inj hw).symm

/-- Kind: executable connection. Says: the hash uses the actual encoded
wire. Does not say: cryptographic refinement or collision resistance. -/
theorem hash_exact (a : Keccak.Acceptance) (h : Fields) (bytes : Array UInt8)
    (hw : wire h = .ok bytes) :
    hash a h = .ok (bytes, hashWire a bytes) := by
  simp [hash, hw]

/-- Kind: admission. Says: parent encoding failure propagates.
Does not say: all valid historical headers are supported. -/
theorem parent_refused (a : Keccak.Acceptance) (parent child : Fields) (e : Error)
    (hp : wire parent = .error e) :
    checkPair a parent child = .error e := by
  simp [checkPair, hp]

/-- Kind: admission. Says: child encoding failure propagates.
Does not say: successful encoding implies consensus validity. -/
theorem child_refused (a : Keccak.Acceptance) (parent child : Fields)
    (pb : Array UInt8) (e : Error) (hp : wire parent = .ok pb)
    (hc : wire child = .error e) :
    checkPair a parent child = .error e := by
  simp [checkPair, hp, hc]

/-- Kind: executable composition. Says: admitted headers use the same
fields and computed parent digest in the existing chain checker and blob checks.
Does not say: the pair belongs to the canonical chain. -/
theorem pair_connected (a : Keccak.Acceptance) (parent child : Fields)
    (pb cb : Array UInt8) (hp : wire parent = .ok pb) (hc : wire child = .ok cb) :
    checkPair a parent child =
      pairResultWithBlobs parent child (hashWire a pb) := by
  simp [checkPair, hp, hc]

/-- Kind: admission. Says: a supported-width pre-Osaka header with
the wrong fork field count cannot produce wire bytes.
Does not say: its timestamp belongs to an authenticated chain. -/
theorem fork_shape_refused (h : Fields) (hl : layout h = true)
    (hs : validShape h = true) (ht : readNat h 11 < osakaTime)
    (hf : forkShape h = false) :
    wire h = .error .wrongForkShape := by
  simp [wire, hl, hs, Nat.not_le.mpr ht, hf]

/-- Kind: executable connection. Says: every London-family layout
passes the original fee field to the actual pair checker.
Does not say: the supplied base fee satisfies the recurrence. -/
theorem parent_fee_present (parent child : Fields) (digest : Nat)
    (h : 16 <= parent.size) :
    (pairInput parent child digest).parentBaseFee = some (readNat parent 15) := by
  simp [pairInput, h]

#guard expectedFieldCount 12965000 1681338454 == 16
#guard expectedFieldCount 17034870 1681338455 == 17
#guard expectedFieldCount 19426587 1710338134 == 17
#guard expectedFieldCount 19426589 1710338135 == 20
#guard expectedFieldCount 22431083 1746612310 == 20
#guard expectedFieldCount 22431084 1746612311 == 21

#guard blobTarget (pragueTime - 1) == 393216
#guard blobTarget pragueTime == 786432
#guard blobMaximum (pragueTime - 1) == 786432
#guard blobMaximum pragueTime == 1179648
#guard nextExcess 0 786432 (blobTarget pragueTime) == 0
#guard nextExcess 131072 786432 (blobTarget pragueTime) == 131072

#print axioms excess_below_target
#print axioms excess_above_target
#print axioms blob_before_cancun
#print axioms blob_check_sound
#print axioms blob_pair_refused
#print axioms fork_shape_refused
#print axioms parent_fee_present
#print axioms layout_refused
#print axioms shape_refused
#print axioms wire_exact
#print axioms hash_exact
#print axioms parent_refused
#print axioms child_refused
#print axioms pair_connected

/-- EIP-4844 integer series. Each recursive step consumes one unit of
fuel and includes exactly one nonzero term. No approximate result is returned
when the fuel runs out. The caller supplies a positive denominator and index. -/
def blobSeries (excess denominator : Nat) : Nat → Nat → Nat → Nat → Option Nat
  | 0, _, term, total =>
    if term = 0 then some (total / denominator) else none
  | fuel + 1, index, term, total =>
    if term = 0 then some (total / denominator)
    else blobSeries excess denominator fuel (index + 1)
      (term * excess / (denominator * index)) (total + term)

/-- Cancun and Prague update fractions (EIP-4844, EIP-7691). Only used
for admitted pre-Osaka blob headers. -/
def blobDenominator (timestamp : Nat) : Nat :=
  if timestamp >= pragueTime then 5007716 else 3338477

/-- The excess cap and iteration cap are implementation resource limits,
not consensus rules. The cap bounds intermediate integer sizes as well as
the iteration count. -/
def boundedBlobFee (excess denominator : Nat) : Option Nat :=
  if denominator = 0 ∨ excess > 64 * denominator then none
  else blobSeries excess denominator 512 1 denominator 0

def blobFeeAt (timestamp excess : Nat) : Option Nat :=
  boundedBlobFee excess (blobDenominator timestamp)

/-- Uses the SAME child fields admitted by the canonical header pair path.
Neither a supplied fee nor a guessed fork may override this calculation. -/
def checkedFeePair (a : Keccak.Acceptance) (p c : Fields) :
    Except Error (Nat × Nat) :=
  match checkPair a p c with
  | .error e => .error e
  | .ok fee =>
    if readNat c 11 < cancunTime then .error .blobFeeUnavailable
    else match blobFeeAt (readNat c 11) (readNat c 18) with
    | none => .error .blobFeeResourceLimit
    | some blobFee => .ok (fee, blobFee)

/-- Only projects the two fee fields and opcode profile, not a complete
transaction environment. The input frame's other fields are unchanged. -/
def projectBlobFees (s : EVMCleanroom.State) (fees : Nat × Nat) :
    EVMCleanroom.State :=
  { s with profile := .cancunPlus, blockBaseFee := fees.1, blockBlobBaseFee := fees.2 }

def withCheckedBlobFees (a : Keccak.Acceptance) (p c : Fields)
    (s : EVMCleanroom.State) : Except Error EVMCleanroom.State :=
  match checkedFeePair a p c with
  | .error e => .error e
  | .ok fees => .ok (projectBlobFees s fees)

/-- Kind: executable resource contract. Says: exhausted fuel with a
nonzero term returns no result. Does not say: all valid excess values fit. -/
theorem blob_series_exhausted (e d i t total : Nat) (ht : t ≠ 0) :
    blobSeries e d 0 i t total = none := by
  simp [blobSeries, ht]

/-- Kind: executable arithmetic. Says: a zero term finishes with the
integer quotient. Does not say: the entire series refines EIP-4844. -/
theorem blob_series_zero (e d fuel i total : Nat) :
    blobSeries e d fuel i 0 total = some (total / d) := by
  cases fuel <;> simp [blobSeries]

/-- Kind: resource contract. Says: excess above the cap is refused before
the recurrence. Does not say: the header violates consensus. -/
theorem blob_fee_cap (e d : Nat) (h : e > 64 * d) :
    boundedBlobFee e d = none := by
  simp [boundedBlobFee, h]

/-- Kind: composition. Says: existing header rejection propagates.
Does not say: all required header validations are implemented. -/
theorem fee_pair_refused (a : Keccak.Acceptance) (p c : Fields) (e : Error)
    (h : checkPair a p c = .error e) :
    checkedFeePair a p c = .error e := by
  simp [checkedFeePair, h]

/-- Kind: composition. Says: a successful checked pair and admitted series
return the exact two prices derived by the Lean paths.
Does not say: the parent is authenticated. -/
theorem fee_pair_exact (a : Keccak.Acceptance) (p c : Fields) (f b : Nat)
    (hp : checkPair a p c = .ok f) (ht : cancunTime ≤ readNat c 11)
    (hb : blobFeeAt (readNat c 11) (readNat c 18) = some b) :
    checkedFeePair a p c = .ok (f, b) := by
  simp [checkedFeePair, hp, Nat.not_lt.mpr ht, hb]

/-- Kind: composition. Says: the actual frame adapter installs the
checked pair's prices and Cancun opcode profile. Does not say: the rest
of the frame or chain is authenticated. -/
theorem fee_frame_exact (a : Keccak.Acceptance) (p c : Fields)
    (s : EVMCleanroom.State) (f b : Nat)
    (h : checkedFeePair a p c = .ok (f, b)) :
    withCheckedBlobFees a p c s =
      .ok { s with profile := .cancunPlus, blockBaseFee := f, blockBlobBaseFee := b } := by
  simp [withCheckedBlobFees, h, projectBlobFees]

/-- Kind: executable dispatcher connection. Says: the projected frame
uses the derived blob fee in the real BLOBBASEFEE two-gas commit.
Does not say: the supplied frame was a valid transaction. -/
theorem fee_frame_step (s : EVMCleanroom.State) (f b : Nat)
    (hRun : s.halted = false) (hOp : EVMCleanroom.byteAt s s.pc = 0x4a) :
    EVMCleanroom.step (projectBlobFees s (f,b)) =
      EVMCleanroom.commit (projectBlobFees s (f,b)) (s.pc + 1)
        (EVMCleanroom.word b :: s.stack.items) 2 := by
  exact EVMCleanroom.step_blobBaseFee_cancun
    (projectBlobFees s (f,b)) hRun hOp rfl

#guard blobFeeAt cancunTime 0 == some 1
#guard blobFeeAt pragueTime 0 == some 1
#guard blobFeeAt cancunTime 6676954 == some 7
#guard blobFeeAt pragueTime 10015432 == some 7
#guard blobFeeAt cancunTime 213662529 == none
#guard blobFeeAt pragueTime 320493825 == none
#guard blobSeries 1 1 0 1 1 0 == none

#print axioms blob_series_exhausted
#print axioms blob_series_zero
#print axioms blob_fee_cap
#print axioms fee_pair_refused
#print axioms fee_pair_exact
#print axioms fee_frame_exact
#print axioms fee_frame_step

end EVMCleanroom.HeaderRLP

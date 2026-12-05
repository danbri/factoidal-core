/-
L4Factoidal.Prim.Float16: IEEE 754 binary16 ("half", float16) as bit patterns, converted to
and from binary64 by integer arithmetic on the bit fields: decoding is exact, encoding rounds
to nearest with ties to even, straight from the binary64 value (never through binary32, which
would round twice).

Used by the Web Neural Network tensors (`WebNN/Tensor.lean`: float16 operands) and by
BubblePopJS (`Float16Array`, `Math.f16round`, `DataView.getFloat16`/`setFloat16`).

The engine's floating point is Lean's `Float` (the platform's binary64) and `Float32`; this
module adds no arithmetic of its own: it only moves between the two encodings. The functions on
`Nat` bit patterns are the specification and are what the theorems are about; `toFloat` and
`ofFloat` apply them to `Float.toBits` / `Float.ofBits`, which are trusted (the Lean runtime).
-/

namespace L4Factoidal.Prim.Float16

/-- `n / 2^s` rounded to the nearest integer, ties to the even one. -/
def roundShift (n s : Nat) : Nat :=
  if s = 0 then n else
  let q := n >>> s
  let r := n - (q <<< s)
  let half := 1 <<< (s - 1)
  if r > half || (r == half && q % 2 == 1) then q + 1 else q

/-- The binary16 bit pattern nearest to the binary64 value with bit pattern `b` (ties to even;
overflow gives an infinity, any NaN gives the quiet NaN `0x7E00` with the sign kept). -/
def ofDoubleBits (b : Nat) : Nat :=
  let sign := ((b >>> 63) % 2) <<< 15
  let e := (b >>> 52) % 2048
  let m := b % 4503599627370496
  if e = 2047 then (if m = 0 then sign + 0x7C00 else sign + 0x7E00)
  else if e = 0 then sign
  else
    let sig := 4503599627370496 + m
    if e ≥ 1009 then
      let h := ((e - 1008) <<< 10) + roundShift sig 42 - 1024
      if h ≥ 0x7C00 then sign + 0x7C00 else sign + h
    else
      let s := 42 + (1009 - e)
      sign + (if s > 54 then 0 else roundShift sig s)

/-- The binary64 bit pattern of the value of the binary16 bit pattern `h` (exact; a NaN stays
a NaN, with its payload moved to the top of the fraction). -/
def toDoubleBits (h : Nat) : Nat :=
  let sign := ((h >>> 15) % 2) <<< 63
  let e := (h >>> 10) % 32
  let m := h % 1024
  if e = 31 then sign + (2047 <<< 52) + (m <<< 42)
  else if e = 0 then
    if m = 0 then sign
    else
      let k := Nat.log2 m
      sign + ((999 + k) <<< 52) + ((m - (1 <<< k)) <<< (52 - k))
  else sign + ((e + 1008) <<< 52) + (m <<< 42)

/-- The value of a binary16 bit pattern. -/
def toFloat (h : UInt16) : Float := Float.ofBits (toDoubleBits h.toNat).toUInt64

/-- The binary16 bit pattern nearest to `x`. -/
def ofFloat (x : Float) : UInt16 := (ofDoubleBits x.toBits.toNat).toUInt16

/-- `x` rounded to the nearest binary16 value (`Math.f16round`). -/
def round (x : Float) : Float := toFloat (ofFloat x)

/-- A binary16 bit pattern is a NaN. -/
def isNaNBits (h : Nat) : Bool := (h >>> 10) % 32 == 31 && h % 1024 != 0

/-- Every bit pattern from `lo` up to `lo + n` (exclusive) that is not a NaN survives the trip
to binary64 and back. -/
def roundTripRange (lo n : Nat) : Bool :=
  (List.range n).all fun k => isNaNBits (lo + k) || ofDoubleBits (toDoubleBits (lo + k)) == lo + k

-- Separate declarations bound each kernel reduction to one block. A single
-- decision over all 65,536 patterns retains a much larger reduction cache.
-- Serialise their construction too, so a normal Lake build does not retain
-- several block reductions at once. This option ends before the other checks.
section
set_option Elab.async false

/-- Kind: finite check. Says: round-trip block 0 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block00 : roundTripRange (0 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 1 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block01 : roundTripRange (1 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 2 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block02 : roundTripRange (2 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 3 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block03 : roundTripRange (3 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 4 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block04 : roundTripRange (4 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 5 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block05 : roundTripRange (5 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 6 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block06 : roundTripRange (6 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 7 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block07 : roundTripRange (7 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 8 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block08 : roundTripRange (8 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 9 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block09 : roundTripRange (9 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 10 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block10 : roundTripRange (10 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 11 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block11 : roundTripRange (11 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 12 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block12 : roundTripRange (12 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 13 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block13 : roundTripRange (13 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 14 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block14 : roundTripRange (14 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 15 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block15 : roundTripRange (15 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 16 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block16 : roundTripRange (16 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 17 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block17 : roundTripRange (17 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 18 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block18 : roundTripRange (18 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 19 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block19 : roundTripRange (19 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 20 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block20 : roundTripRange (20 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 21 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block21 : roundTripRange (21 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 22 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block22 : roundTripRange (22 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 23 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block23 : roundTripRange (23 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 24 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block24 : roundTripRange (24 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 25 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block25 : roundTripRange (25 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 26 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block26 : roundTripRange (26 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 27 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block27 : roundTripRange (27 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 28 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block28 : roundTripRange (28 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 29 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block29 : roundTripRange (29 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 30 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block30 : roundTripRange (30 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 31 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block31 : roundTripRange (31 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 32 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block32 : roundTripRange (32 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 33 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block33 : roundTripRange (33 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 34 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block34 : roundTripRange (34 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 35 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block35 : roundTripRange (35 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 36 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block36 : roundTripRange (36 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 37 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block37 : roundTripRange (37 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 38 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block38 : roundTripRange (38 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 39 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block39 : roundTripRange (39 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 40 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block40 : roundTripRange (40 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 41 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block41 : roundTripRange (41 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 42 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block42 : roundTripRange (42 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 43 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block43 : roundTripRange (43 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 44 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block44 : roundTripRange (44 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 45 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block45 : roundTripRange (45 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 46 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block46 : roundTripRange (46 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 47 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block47 : roundTripRange (47 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 48 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block48 : roundTripRange (48 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 49 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block49 : roundTripRange (49 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 50 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block50 : roundTripRange (50 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 51 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block51 : roundTripRange (51 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 52 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block52 : roundTripRange (52 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 53 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block53 : roundTripRange (53 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 54 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block54 : roundTripRange (54 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 55 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block55 : roundTripRange (55 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 56 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block56 : roundTripRange (56 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 57 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block57 : roundTripRange (57 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 58 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block58 : roundTripRange (58 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 59 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block59 : roundTripRange (59 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 60 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block60 : roundTripRange (60 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 61 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block61 : roundTripRange (61 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 62 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block62 : roundTripRange (62 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: finite check. Says: round-trip block 63 covers its 1,024 bit patterns.
Does not say: anything about other patterns or the runtime Float conversions. -/
private theorem roundTrip_block63 : roundTripRange (63 * 1024) 1024 = true := by
  decide +kernel

/-- Kind: round trip, by exhaustive kernel evaluation (64 blocks of 1024 patterns). Says:
every one of the 65,536 binary16 bit patterns that is not a NaN (zeros, subnormals, normals
and infinities of both signs) is recovered exactly after decoding to a binary64 bit pattern
and encoding back, so encoding is a left inverse of decoding on numbers. Does not say:
anything about `Float.toBits` and `Float.ofBits` (the runtime), nor that encoding rounds
correctly for binary64 values that are not binary16 values (tested by `#guard`s below). -/
theorem roundTrip_all : (List.range 64).all (fun b => roundTripRange (b * 1024) 1024) = true := by
  change ([
    0, 1, 2, 3, 4, 5, 6, 7,
    8, 9, 10, 11, 12, 13, 14, 15,
    16, 17, 18, 19, 20, 21, 22, 23,
    24, 25, 26, 27, 28, 29, 30, 31,
    32, 33, 34, 35, 36, 37, 38, 39,
    40, 41, 42, 43, 44, 45, 46, 47,
    48, 49, 50, 51, 52, 53, 54, 55,
    56, 57, 58, 59, 60, 61, 62, 63] : List Nat).all
    (fun b => roundTripRange (b * 1024) 1024) = true
  rw [List.all_cons, roundTrip_block00, Bool.true_and,
      List.all_cons, roundTrip_block01, Bool.true_and,
      List.all_cons, roundTrip_block02, Bool.true_and,
      List.all_cons, roundTrip_block03, Bool.true_and,
      List.all_cons, roundTrip_block04, Bool.true_and,
      List.all_cons, roundTrip_block05, Bool.true_and,
      List.all_cons, roundTrip_block06, Bool.true_and,
      List.all_cons, roundTrip_block07, Bool.true_and,
      List.all_cons, roundTrip_block08, Bool.true_and,
      List.all_cons, roundTrip_block09, Bool.true_and,
      List.all_cons, roundTrip_block10, Bool.true_and,
      List.all_cons, roundTrip_block11, Bool.true_and,
      List.all_cons, roundTrip_block12, Bool.true_and,
      List.all_cons, roundTrip_block13, Bool.true_and,
      List.all_cons, roundTrip_block14, Bool.true_and,
      List.all_cons, roundTrip_block15, Bool.true_and,
      List.all_cons, roundTrip_block16, Bool.true_and,
      List.all_cons, roundTrip_block17, Bool.true_and,
      List.all_cons, roundTrip_block18, Bool.true_and,
      List.all_cons, roundTrip_block19, Bool.true_and,
      List.all_cons, roundTrip_block20, Bool.true_and,
      List.all_cons, roundTrip_block21, Bool.true_and,
      List.all_cons, roundTrip_block22, Bool.true_and,
      List.all_cons, roundTrip_block23, Bool.true_and,
      List.all_cons, roundTrip_block24, Bool.true_and,
      List.all_cons, roundTrip_block25, Bool.true_and,
      List.all_cons, roundTrip_block26, Bool.true_and,
      List.all_cons, roundTrip_block27, Bool.true_and,
      List.all_cons, roundTrip_block28, Bool.true_and,
      List.all_cons, roundTrip_block29, Bool.true_and,
      List.all_cons, roundTrip_block30, Bool.true_and,
      List.all_cons, roundTrip_block31, Bool.true_and,
      List.all_cons, roundTrip_block32, Bool.true_and,
      List.all_cons, roundTrip_block33, Bool.true_and,
      List.all_cons, roundTrip_block34, Bool.true_and,
      List.all_cons, roundTrip_block35, Bool.true_and,
      List.all_cons, roundTrip_block36, Bool.true_and,
      List.all_cons, roundTrip_block37, Bool.true_and,
      List.all_cons, roundTrip_block38, Bool.true_and,
      List.all_cons, roundTrip_block39, Bool.true_and,
      List.all_cons, roundTrip_block40, Bool.true_and,
      List.all_cons, roundTrip_block41, Bool.true_and,
      List.all_cons, roundTrip_block42, Bool.true_and,
      List.all_cons, roundTrip_block43, Bool.true_and,
      List.all_cons, roundTrip_block44, Bool.true_and,
      List.all_cons, roundTrip_block45, Bool.true_and,
      List.all_cons, roundTrip_block46, Bool.true_and,
      List.all_cons, roundTrip_block47, Bool.true_and,
      List.all_cons, roundTrip_block48, Bool.true_and,
      List.all_cons, roundTrip_block49, Bool.true_and,
      List.all_cons, roundTrip_block50, Bool.true_and,
      List.all_cons, roundTrip_block51, Bool.true_and,
      List.all_cons, roundTrip_block52, Bool.true_and,
      List.all_cons, roundTrip_block53, Bool.true_and,
      List.all_cons, roundTrip_block54, Bool.true_and,
      List.all_cons, roundTrip_block55, Bool.true_and,
      List.all_cons, roundTrip_block56, Bool.true_and,
      List.all_cons, roundTrip_block57, Bool.true_and,
      List.all_cons, roundTrip_block58, Bool.true_and,
      List.all_cons, roundTrip_block59, Bool.true_and,
      List.all_cons, roundTrip_block60, Bool.true_and,
      List.all_cons, roundTrip_block61, Bool.true_and,
      List.all_cons, roundTrip_block62, Bool.true_and,
      List.all_cons, roundTrip_block63, Bool.true_and]
  rfl

end

/-- Kind: totality of NaN handling. Says: every binary16 NaN bit pattern decodes to a binary64
NaN bit pattern and encodes back to a binary16 NaN. Does not say: that the payload is kept. -/
theorem nan_all : (List.range 2048).all (fun k =>
    let h := if k < 1024 then 0x7C00 + k else 0xFC00 + (k - 1024)
    !isNaNBits h || isNaNBits (ofDoubleBits (toDoubleBits h))) = true := by
  decide +kernel

#guard ofFloat 1.0 == 0x3C00 && ofFloat (-2.0) == 0xC000 && ofFloat 65504.0 == 0x7BFF
#guard ofFloat 65520.0 == 0x7C00 && ofFloat 65519.99 == 0x7BFF && ofFloat (-1e10) == 0xFC00
-- ties to even at the midpoint between 1 and the next value (1 + 2^-10), and just above it
#guard ofFloat 1.00048828125 == 0x3C00 && ofFloat 1.000488281250001 == 0x3C01
#guard ofFloat 1.00146484375 == 0x3C02
-- subnormals: the smallest (2^-24), half of it (a tie, to even: zero), just above half
#guard ofFloat 5.960464477539063e-8 == 0x0001 && ofFloat 2.9802322387695312e-8 == 0x0000
#guard ofFloat 2.98023223876954e-8 == 0x0001 && ofFloat 0.0 == 0 && ofFloat (-0.0) == 0x8000
#guard toFloat 0x3555 == 0.333251953125 && toFloat 0x0001 == 5.960464477539063e-8
#guard (toFloat 0x7E00).isNaN && toFloat 0xFC00 == -(1.0 / 0.0) && ofFloat (0.0 / 0.0) % 0x8000 == 0x7E00
-- a value that rounding through binary32 first gets wrong (double rounding):
-- 1 + 2^-11 + 2^-40 is above the midpoint, binary32 rounds it to the midpoint itself
#guard ofFloat 1.0004882812509095 == 0x3C01

end L4Factoidal.Prim.Float16

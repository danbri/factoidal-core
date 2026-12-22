/-
Finite certificates for binary relations on 64 points. The checks
operate on natural numbers. Their conclusions concern pairs of points,
independently of higher bits outside the represented square.
-/
import L4Factoidal.OWL.RdfBased.Model.BitRelation

namespace L4Factoidal.OWL.RdfBased.Model

private def rowBits (m x : Nat) : Nat := (m >>> (x * 64)) &&& (2^64 - 1)

private theorem rowBits_iff (m : Nat) (x y : Point) :
    (rowBits m x.val).testBit y.val = true ↔ Rel m x y := by
  unfold rowBits Rel
  rw [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
    decide_eq_true y.isLt,Bool.and_true]

/-- A nonempty row has at most one entry iff its mask is a power of two.
Subtracting one and intersecting with the row clears its lowest bit. -/
def functional (m : Nat) : Bool :=
  (List.range 64).all fun x =>
    let r := rowBits m x
    (r &&& (r - 1)) == 0

theorem functional_sound {m : Nat} (h : functional m = true) :
    ∀ x y z, Rel m x y → Rel m x z → y = z := by
  intro x y z xy xz
  have a := (rowBits_iff m x y).mpr xy
  have b := (rowBits_iff m x z).mpr xz
  have ne : rowBits m x.val ≠ 0 := fun eq => by rw [eq,Nat.zero_testBit] at a; contradiction
  have one := eq_of_beq (List.all_eq_true.mp h x.val (List.mem_range.mpr x.isLt))
  obtain ⟨k,pow⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo ne).mp one
  rw [pow,Nat.testBit_two_pow] at a b
  exact Fin.ext ((of_decide_eq_true a).symm.trans (of_decide_eq_true b))

/-- Double the number of copies at each stage. A stride of 1 spreads
a column across the square. A stride of 64 spreads a row downwards. -/
private def spread (stride : Nat) : Nat → Nat → Nat
  | 0, bits => bits
  | n+1, bits =>
    let half := spread stride n bits
    half ||| (half <<< (2^n * stride))

private theorem spread_hit (stride n : Nat) {bits i k : Nat}
    (hi : bits.testBit i = true) (hk : k < 2^n) :
    (spread stride n bits).testBit (i + k * stride) = true := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by simp at hk; omega
    simpa [this,spread] using hi
  | succ n ih =>
    rw [spread,Nat.testBit_or,Bool.or_eq_true]
    by_cases small : k < 2^n
    · exact .inl (ih small)
    right
    rw [Nat.pow_succ] at hk
    have eq : i + k * stride = i + (k - 2^n) * stride + 2^n * stride := by
      rw [Nat.add_assoc,← Nat.add_mul,Nat.sub_add_cancel (Nat.le_of_not_gt small)]
    rw [eq,Nat.testBit_shiftLeft,Bool.and_eq_true,Nat.add_sub_cancel]
    exact ⟨decide_eq_true (by omega),ih (by omega)⟩

private def columnMask := spread 64 6 1
private def diagonalMask := spread 65 6 1

private theorem column_hit (x : Point) : columnMask.testBit (x.val * 64) = true := by
  simpa only [columnMask,Nat.zero_add] using spread_hit 64 6 Nat.testBit_one_zero (k := x.val) x.isLt

private theorem diagonal_hit (x : Point) : diagonalMask.testBit (x.val * 64 + x.val) = true := by
  rw [show x.val * 64 + x.val = 0 + x.val * 65 by omega]
  exact spread_hit 65 6 Nat.testBit_one_zero x.isLt

private def across (m y : Nat) := spread 1 6 ((m >>> y) &&& columnMask)
private def down (m x : Nat) := spread 64 6 (rowBits m x)

private theorem across_hit {m : Nat} {x y : Point} (h : Rel m x y) (z : Point) :
    (across m y.val).testBit (x.val * 64 + z.val) = true := by
  have base : ((m >>> y.val) &&& columnMask).testBit (x.val * 64) = true := by
    rw [Nat.testBit_and,Nat.testBit_shiftRight,Nat.add_comm,column_hit,Bool.and_true]
    exact h
  simpa only [across,Nat.mul_one] using spread_hit 1 6 base (k := z.val) z.isLt

private theorem down_hit {m : Nat} {y z : Point} (h : Rel m y z) (x : Point) :
    (down m y.val).testBit (x.val * 64 + z.val) = true := by
  rw [Nat.add_comm]
  exact spread_hit 64 6 ((rowBits_iff m y z).mpr h) x.isLt

/-- For each intermediate point y, intersect the expanded incoming
column and outgoing row. Every resulting pair must be in the target n.
Using separate masks allows m to be an upper bound and n a lower bound. -/
def transitiveInto (m n : Nat) : Bool :=
  (List.range 64).all fun y => ((across m y &&& down m y) ||| n) == n

theorem transitiveInto_sound {m n : Nat} (h : transitiveInto m n = true) :
    ∀ x y z, Rel m x y → Rel m y z → Rel n x z := by
  intro x y z xy yz
  have sub : ((across m y.val &&& down m y.val) ||| n) = n :=
    eq_of_beq (List.all_eq_true.mp h y.val (List.mem_range.mpr y.isLt))
  have mem := congrArg (fun n => n.testBit (x.val * 64 + z.val)) sub
  rw [Nat.testBit_or,Nat.testBit_and,across_hit xy z,down_hit yz x,Bool.true_and,
    Bool.true_or] at mem
  exact mem.symm

def transitive (m : Nat) : Bool := transitiveInto m m

theorem transitive_sound {m : Nat} (h : transitive m = true) :
    ∀ x y z, Rel m x y → Rel m y z → Rel m x z :=
  transitiveInto_sound h

/-- Compare a row of m and a column of n at their common diagonal
positions. The mask on n selects the absent entries. -/
private def converseSubset (m n : Nat) : Bool :=
  (List.range 64).all fun x =>
    (down m x &&& across (n ^^^ ((1 <<< 4096) - 1)) x &&& diagonalMask) == 0

private theorem absent_hit {n k b : Nat} (off : n.testBit k = false) (lt : k < b) :
    (n ^^^ ((1 <<< b) - 1)).testBit k = true := by
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
    decide_eq_true lt,off]
  rfl

private theorem converseSubset_sound {m n : Nat} (h : converseSubset m n = true)
    {x y : Point} (xy : Rel m x y) : Rel n y x := by
  have sub : down m x.val &&& across (n ^^^ ((1 <<< 4096) - 1)) x.val &&& diagonalMask = 0 :=
    eq_of_beq (List.all_eq_true.mp h x.val (List.mem_range.mpr x.isLt))
  apply Classical.byContradiction
  intro miss
  have absent : Rel (n ^^^ ((1 <<< 4096) - 1)) y x := by
    have off : n.testBit (y.val * 64 + x.val) = false := by
      simpa only [Rel,Bool.not_eq_true] using miss
    exact absent_hit off (by omega)
  have mem := congrArg (fun n => n.testBit (y.val * 64 + y.val)) sub
  rw [Nat.testBit_and,Nat.testBit_and,down_hit xy y,across_hit absent y,diagonal_hit,
    Nat.zero_testBit] at mem
  contradiction

def isTranspose (m n : Nat) : Bool := converseSubset m n && converseSubset n m

theorem isTranspose_sound {m n : Nat} (h : isTranspose m n = true) :
    ∀ x y, Rel m x y ↔ Rel n y x :=
  fun _ _ => ⟨converseSubset_sound (Bool.and_eq_true_iff.mp h).1,
    converseSubset_sound (Bool.and_eq_true_iff.mp h).2⟩

#print axioms functional_sound
#print axioms transitiveInto_sound
#print axioms transitive_sound
#print axioms isTranspose_sound
end L4Factoidal.OWL.RdfBased.Model

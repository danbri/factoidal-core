/-
XML Schema 1.1 Part 2 §§3.3.4–5, Appendix E, floatingPointRound.
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/

Reference rounding in exact units of the smallest positive subnormal.
Before rounding, the exponent is clamped below at the smallest exponent.
Rounding can carry the significand into the next binade, including
overflow into an infinity. The sign of a zero result is preserved.
-/
import L4Factoidal.OWL.FloatingValues
import L4Factoidal.OWL.BinaryScale

namespace L4Factoidal.OWL.DS.Floating

def signed (ticks : Nat) (neg : Bool) : Value :=
  if neg then
    if ticks = 0 then .negativeZero else .finite (- (ticks : Int))
  else .finite ticks

def infinity (neg : Bool) : Value := if neg then .negInf else .posInf

/-- a / d is the absolute value in least-subnormal units. -/
def fromRatio (f : Format) (a d : Nat) (neg : Bool) : Value :=
  let k := shift f.precision a d
  if k ≤ f.steps then
    let m := nearest a (d * 2^k)
    if m < 2^f.precision ∨ k < f.steps then signed (m * 2^k) neg
    else infinity neg
  else infinity neg

def round (f : Format) (q : Rat) (negZero : Bool) : Value :=
  fromRatio f (q.num.natAbs * 2^f.scale) q.den
    (if q = 0 then negZero else decide (q < 0))

theorem precision_pos (f : Format) : 0 < f.precision := by cases f <;> decide

theorem fromRatio_congr (f : Format) {a b d e : Nat} (hd : 0 < d) (he : 0 < e)
    (eq : (a : Rat) / d = (b : Rat) / e) (neg : Bool) :
    fromRatio f a d neg = fromRatio f b e neg := by
  simp only [fromRatio, shift_congr (precision_pos f) hd he eq, nearest_scaled_congr hd he eq]

theorem signed_mem {f : Format} {m k : Nat} (hm : m < 2^f.precision)
    (hk : k ≤ f.steps) (neg : Bool) : space f (signed (m * 2^k) neg) := by
  unfold signed
  split
  · split
    · trivial
    · exact ⟨k, hk, -(m : Int), by simpa using hm, by simp [Int.neg_mul]⟩
  · exact ⟨k, hk, m, hm, by simp⟩

private theorem carry {f : Format} {k : Nat} (h : k < f.steps) (neg : Bool) :
    space f (signed (2^f.precision * 2^k) neg) := by
  have hp := precision_pos f
  have small : 2^(f.precision-1) < (2:Nat)^f.precision :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (by omega)
  have eq : 2^f.precision * 2^k = (2:Nat)^(f.precision-1) * 2^(k+1) := by
    rw [← Nat.pow_add, ← Nat.pow_add, show f.precision + k = f.precision - 1 + (k+1) by omega]
  rw [eq]
  exact signed_mem small h neg

theorem fromRatio_mem (f : Format) (a : Nat) {d : Nat} (hd : 0 < d) (neg : Bool) :
    space f (fromRatio f a d neg) := by
  have inf : space f (infinity neg) := by cases neg <;> trivial
  let k := shift f.precision a d
  let m := nearest a (d * 2^k)
  have slope : 0 < d * 2^k := Nat.mul_pos hd (Nat.pow_pos (by decide))
  have bound : m ≤ 2^f.precision :=
    nearest_le slope ((shift_le_iff (precision_pos f) hd).mp (Nat.le_refl k))
  change space f (if k ≤ f.steps then
    (if m < 2^f.precision ∨ k < f.steps then signed (m * 2^k) neg else infinity neg)
    else infinity neg)
  split
  · next le =>
    split
    · next ok =>
      rcases Nat.eq_or_lt_of_le bound with eq | lt
      · rw [eq]
        exact carry (ok.resolve_left (by omega)) neg
      · exact signed_mem lt le neg
    · exact inf
  · exact inf

theorem round_mem (f : Format) (q : Rat) (s : Bool) : space f (round f q s) :=
  fromRatio_mem f _ q.den_pos _

/-- Every representable magnitude is fixed. A presentation with a small
significand may have a larger shift than the one chosen by the rule. -/
theorem fromRatio_exact {f : Format} {m k a d : Nat}
    (hd : 0 < d) (hk : k ≤ f.steps) (hm : m < 2^f.precision)
    (eq : a = m * 2^k * d) (neg : Bool) :
    fromRatio f a d neg = signed (m * 2^k) neg := by
  let j := shift f.precision a d
  have hp := precision_pos f
  have le : j ≤ k := (shift_le_iff hp hd).mpr (by
    rw [eq, Nat.mul_assoc, Nat.mul_comm (2^k) d]
    exact Nat.mul_lt_mul_of_pos_right hm (Nat.mul_pos hd (Nat.pow_pos (by decide))))
  let u := m * 2^(k-j)
  have same : u * 2^j = m * 2^k := by
    unfold u
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel le]
  have mul : a = u * (d * 2^j) := by
    rw [Nat.mul_comm d (2^j), ← Nat.mul_assoc, same, eq]
  have pos : 0 < d * 2^j := Nat.mul_pos hd (Nat.pow_pos (by decide))
  have fit : u < 2^f.precision := by
    apply (Nat.mul_lt_mul_right pos).mp
    rw [← mul]
    exact (shift_le_iff hp hd).mp (Nat.le_refl j)
  have rounded := nearest_exact pos mul
  simp only [fromRatio]
  rw [if_pos (Nat.le_trans le hk), rounded, if_pos (Or.inl fit), same]

theorem round_zero (f : Format) (s : Bool) : round f 0 s = signed 0 s := by
  have eq := fromRatio_exact (f := f) (m := 0) (a := 0) (d := 1) (k := 0)
    (by decide) (Nat.zero_le _) (Nat.pow_pos (by decide)) (by simp) s
  simpa [round] using eq

#print axioms fromRatio_congr
#print axioms fromRatio_mem
#print axioms fromRatio_exact
#print axioms round_zero

end L4Factoidal.OWL.DS.Floating

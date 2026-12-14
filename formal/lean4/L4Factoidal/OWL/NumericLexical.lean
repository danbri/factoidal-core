/-
OWL 2 Structural Specification §4.1, 11 December 2012
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Real_Numbers.2C_Decimal_Numbers.2C_and_Integers
XML Schema Datatypes 1.1 §§2.3, 3.3.3.1, 3.4.13.1, 5 April 2012
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/

The relations below specify raw lexical forms and their exact values.
XML Schema's whiteSpace transformation precedes lexical mapping during
XML validation (§2.3). OWL §4.1 adopts the lexical spaces themselves.
None of the three grammars admits whitespace. The domain here includes
all lexical forms, even beyond the mandatory implementation minima.
owl:real has no direct lexical forms.

Uniqueness in each relation determines a partial function by choice.
The executable reader and its agreement proofs live in NumericReader.
-/
import Init.Data.Rat
import Init.Data.Nat.ToString

namespace L4Factoidal.OWL.DS.Numeric

/-! ## Lexical representations -/

/-- XSD digits are U+0030 through U+0039. An empty sequence is
permitted on either side of a decimal point, never on both sides. -/
def digits (xs : List Char) : Prop := ∀ c ∈ xs, c.isDigit

/-- Base-ten positional value. The empty sequence has weight zero. -/
def magnitude (xs : List Char) : Nat :=
  xs.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0

/-- Each digit has the place value determined by its distance
from the end of the numeral. -/
theorem magnitude_cons (c : Char) (ds : List Char) :
    magnitude (c :: ds) =
      10^ds.length * (c.toNat - '0'.toNat) + magnitude ds := by
  change Nat.ofDigitChars 10 (c :: ds) 0 = _
  rw [Nat.ofDigitChars_cons, Nat.mul_zero, Nat.zero_add, Nat.ofDigitChars_eq_ofDigitChars_zero]
  rfl

inductive Sign where
  | omitted | plus | minus

def Sign.chars : Sign → List Char
  | .omitted => []
  | .plus => ['+']
  | .minus => ['-']

def Sign.apply (sign : Sign) (n : Nat) : Int :=
  match sign with
  | .omitted | .plus => n
  | .minus => -(n : Int)

/-- XSD §3.4.13.1. -/
inductive IntegerForm : List Char → Int → Prop where
  | numeral (sign : Sign) (ds : List Char) : digits ds → ds ≠ [] →
      IntegerForm (sign.chars ++ ds) (sign.apply (magnitude ds))

/-- XSD §3.3.3.1. A decimal point shifts the scale by the exact
length of the fractional sequence, including any leading zeroes. -/
inductive DecimalForm : List Char → Rat → Prop where
  | whole {xs z} : IntegerForm xs z → DecimalForm xs (z : Rat)
  | point (sign : Sign) (w f : List Char) :
      digits w → digits f → w ++ f ≠ [] →
      DecimalForm (sign.chars ++ w ++ '.' :: f)
        ((sign.apply (magnitude (w ++ f)) : Rat) / ((10 ^ f.length : Nat) : Rat))

/-- OWL §4.1. The numerator uses the complete integer grammar.
The denominator contains only digits and denotes a positive integer. -/
inductive RationalForm : List Char → Rat → Prop where
  | fraction {n z} (d : List Char) :
      IntegerForm n z → digits d → 0 < magnitude d →
      RationalForm (n ++ '/' :: d) ((z : Rat) / (magnitude d : Rat))

/-! ## Uniqueness in the grammar

A digit cannot stand for a sign, a decimal point or a fraction
separator. No choice of sign or separator position can therefore
give two meanings to a single form. -/

private theorem sign_unique {s t : Sign} {a b : List Char}
    (ha : digits a) (hb : digits b) (e : s.chars ++ a = t.chars ++ b) :
    s = t ∧ a = b := by
  cases s <;> cases t <;> simp [Sign.chars] at e ⊢ <;> simp_all [digits]
  all_goals subst b; simp at hb

private theorem separator_absent {c : Char} (hc : ¬ c.isDigit)
    (hp : c ≠ '+') (hm : c ≠ '-') (s : Sign) {a : List Char} (ha : digits a) :
    c ∉ s.chars ++ a := by
  have absent : c ∉ a := fun mem => hc (ha c mem)
  cases s <;> simp [Sign.chars, hp, hm, absent]

private theorem separator_unique {c : Char} {a b u v : List Char}
    (ha : c ∉ a) (hu : c ∉ u) (e : a ++ c :: b = u ++ c :: v) :
    a = u ∧ b = v := by
  induction a generalizing u with
  | nil =>
    cases u with
    | nil => simpa using e
    | cons x xs =>
      have eq : c = x := (List.cons.inj e).1
      exact False.elim (hu (by simp [eq]))
  | cons x xs ih =>
    cases u with
    | nil =>
      have eq : x = c := (List.cons.inj e).1
      exact False.elim (ha (by simp [eq]))
    | cons y ys =>
      obtain ⟨rfl, tails⟩ := List.cons.inj e
      obtain ⟨rfl, rfl⟩ := ih (fun h => ha (.tail _ h)) (fun h => hu (.tail _ h)) tails
      exact ⟨rfl, rfl⟩

private theorem integer_no_point {xs : List Char} {z : Int} (h : IntegerForm xs z) :
    '.' ∉ xs := by
  obtain ⟨s, _, ha, _⟩ := h
  exact separator_absent (by decide) (by decide) (by decide) s ha

private theorem integer_no_slash {xs : List Char} {z : Int} (h : IntegerForm xs z) :
    '/' ∉ xs := by
  obtain ⟨s, _, ha, _⟩ := h
  exact separator_absent (by decide) (by decide) (by decide) s ha

theorem IntegerForm.functional {xs : List Char} {z w : Int}
    (h : IntegerForm xs z) (k : IntegerForm xs w) : z = w := by
  generalize e : xs = ys at k
  obtain ⟨s, a, ha, _⟩ := h
  obtain ⟨t, b, hb, _⟩ := k
  obtain ⟨rfl, rfl⟩ := sign_unique ha hb e
  rfl

theorem DecimalForm.functional {xs : List Char} {q r : Rat}
    (h : DecimalForm xs q) (k : DecimalForm xs r) : q = r := by
  generalize e : xs = ys at k
  cases h with
  | whole a =>
    cases k with
    | whole b => exact congrArg (fun z : Int => (z : Rat)) (a.functional (e.symm ▸ b))
    | point => exact False.elim (integer_no_point a (by rw [e]; simp))
  | point s a b ha _ _ =>
    cases k with
    | whole i => exact False.elim (integer_no_point i (by rw [← e]; simp))
    | point t u v hu _ _ =>
      obtain ⟨eq, rfl⟩ := separator_unique
        (separator_absent (by decide) (by decide) (by decide) s ha)
        (separator_absent (by decide) (by decide) (by decide) t hu) e
      obtain ⟨rfl, rfl⟩ := sign_unique ha hu eq
      rfl

theorem RationalForm.functional {xs : List Char} {q r : Rat}
    (h : RationalForm xs q) (k : RationalForm xs r) : q = r := by
  generalize e : xs = ys at k
  obtain ⟨a, n, _, _⟩ := h
  obtain ⟨b, m, _, _⟩ := k
  obtain ⟨rfl, rfl⟩ := separator_unique (integer_no_slash n) (integer_no_slash m) e
  rw [n.functional m]

/-! ## Lexical mappings -/

section
open scoped Classical

private noncomputable def denotation {α : Type} (p : α → Prop) : Option α :=
  if h : ∃ x, p x then some h.choose else none

private theorem denotation_iff {α : Type} {p : α → Prop} {x : α}
    (unique : ∀ {a b}, p a → p b → a = b) :
    denotation p = some x ↔ p x := by
  unfold denotation
  split
  next h =>
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec, fun hx => unique h.choose_spec hx⟩
  next h => exact ⟨(fun e => nomatch e), fun hx => False.elim (h ⟨x, hx⟩)⟩

noncomputable def integer (s : String) : Option Int := denotation (IntegerForm s.toList)
noncomputable def decimal (s : String) : Option Rat := denotation (DecimalForm s.toList)
noncomputable def rational (s : String) : Option Rat := denotation (RationalForm s.toList)

theorem integer_iff {s : String} {z : Int} :
    integer s = some z ↔ IntegerForm s.toList z := denotation_iff IntegerForm.functional

theorem decimal_iff {s : String} {q : Rat} :
    decimal s = some q ↔ DecimalForm s.toList q := denotation_iff DecimalForm.functional

theorem rational_iff {s : String} {q : Rat} :
    rational s = some q ↔ RationalForm s.toList q := denotation_iff RationalForm.functional

end

theorem integer_decimal {s : String} {z : Int} (h : integer s = some z) :
    decimal s = some (z : Rat) := decimal_iff.mpr (.whole (integer_iff.mp h))

theorem decimal_exact {s : String} {q : Rat} (h : decimal s = some q) :
    ∃ z : Int, ∃ k : Nat, q = (z : Rat) / ((10 ^ k : Nat) : Rat) := by
  have form := decimal_iff.mp h
  generalize s.toList = xs at form
  cases form with
  | @whole _ z _ =>
    refine ⟨z, 0, ?_⟩
    change (z : Rat) = (z : Rat) / 1
    rw [Rat.div_def, Rat.inv_eq_of_mul_eq_one (Rat.mul_one 1), Rat.mul_one]
  | point sign w f _ _ _ => exact ⟨_, f.length, rfl⟩

/-! ## Images of the lexical mappings -/

private theorem valid_digits (n : Nat) : digits (Nat.toDigits 10 n) :=
  fun _ h => Nat.isDigit_of_mem_toDigits (by decide) (by decide) h

/-- Sufficiently many leading zeroes allow a decimal point to be
placed any prescribed number of digits from the right. -/
private theorem padded (z : Int) (k : Nat) :
    ∃ sign : Sign, ∃ ds : List Char, digits ds ∧ ds ≠ [] ∧ k ≤ ds.length ∧
      sign.apply (magnitude ds) = z := by
  let ds := List.replicate k '0' ++ Nat.toDigits 10 z.natAbs
  have valid : digits ds := by
    have paddedDigits : digits (List.replicate k '0') := by
      intro c hc
      have eq := (List.mem_replicate.mp hc).2
      subst c
      decide
    intro c hc
    exact (List.mem_append.mp hc).elim (paddedDigits c) (valid_digits _ c)
  have mag : magnitude ds = z.natAbs := by
    change Nat.ofDigitChars 10 ds 0 = _
    simp [ds, Nat.ofDigitChars_append]
  refine ⟨if z < 0 then .minus else .omitted, ds, valid,
    by simp [ds], by simp [ds], ?_⟩
  rw [mag]
  split <;> simp only [Sign.apply] <;> omega

private theorem integer_witness (z : Int) : ∃ ds, IntegerForm ds z := by
  obtain ⟨sign, ds, hd, ne, _, hz⟩ := padded z 0
  exact ⟨_, hz ▸ IntegerForm.numeral sign ds hd ne⟩

theorem integer_surjective (z : Int) : ∃ s, integer s = some z := by
  obtain ⟨ds, h⟩ := integer_witness z
  exact ⟨String.ofList ds, integer_iff.mpr (by simpa using h)⟩

theorem rational_surjective (q : Rat) : ∃ s, rational s = some q := by
  obtain ⟨ds, h⟩ := integer_witness q.num
  have mag : magnitude (Nat.toDigits 10 q.den) = q.den := Nat.ofDigitChars_ten_toDigits
  have witness := RationalForm.fraction _ h (valid_digits q.den) (by rw [mag]; exact q.den_pos)
  rw [mag, ← Rat.mkRat_eq_div, Rat.mkRat_self] at witness
  exact ⟨String.ofList (ds ++ '/' :: Nat.toDigits 10 q.den),
    rational_iff.mpr (by simpa using witness)⟩

theorem decimal_surjective (z : Int) (k : Nat) :
    ∃ s, decimal s = some ((z : Rat) / ((10 ^ k : Nat) : Rat)) := by
  obtain ⟨sign, ds, hd, ne, bound, hz⟩ := padded z k
  let cut := ds.length - k
  have valid : digits (ds.take cut) ∧ digits (ds.drop cut) := by
    exact ⟨fun c h => hd c (List.mem_of_mem_take h), fun c h => hd c (List.mem_of_mem_drop h)⟩
  have witness := DecimalForm.point sign _ _ valid.1 valid.2
    (by rw [List.take_append_drop]; exact ne)
  rw [List.take_append_drop, hz, List.length_drop, Nat.sub_sub_self bound] at witness
  exact ⟨String.ofList (sign.chars ++ ds.take cut ++ '.' :: ds.drop cut),
    decimal_iff.mpr (by simpa using witness)⟩

#print axioms magnitude_cons
#print axioms IntegerForm.functional
#print axioms DecimalForm.functional
#print axioms RationalForm.functional
#print axioms integer_surjective
#print axioms rational_surjective
#print axioms decimal_surjective
#print axioms integer_iff
#print axioms decimal_iff
#print axioms rational_iff
#print axioms integer_decimal
#print axioms decimal_exact

end L4Factoidal.OWL.DS.Numeric

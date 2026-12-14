/-
OWL 2 Structural Specification §4.2, second edition, 11 December 2012.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Floating-Point_Numbers
XSD 1.1 Part 2 §§3.3.4.2 and 3.3.5.2, 5 April 2012.
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#float

Both floating-point datatypes use this grammar. A numeral denotes
an exact rational *input* to rounding. Its leading sign is retained,
including in the case of zero and underflow. Rounding policy and
the distinct OWL value spaces for float and double are separate.

The exponent in productions [52]–[53], the two regular expressions
and the argument description of scientificMap is a noDecimalPtNumeral.
The return formula in the dated text applies unsignedDecimalPtMap
to this exponent, outside that function's domain. We use the signed
integer exponent specified by the grammar, so 1e-2 denotes 1/100.
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#f-sciVal
-/
import L4Factoidal.OWL.NumericLexical
import L4Factoidal.OWL.NumericSpaces

namespace L4Factoidal.OWL.DS.Floating
open Numeric

inductive Input where
  | number (q : Rat) (negative : Bool)
  | posInf | negInf | nan
  deriving DecidableEq, Repr

def negative (xs : List Char) : Bool := xs.head? == some '-'

/-- XSD productions floatRep and doubleRep, before rounding. -/
inductive Form : List Char → Input → Prop where
  | finite {ds : List Char} {q : Rat} :
      DecimalForm ds q → Form ds (.number q (negative ds))
  | scientific {ds es : List Char} {q : Rat} {z : Int} {c : Char} :
      DecimalForm ds q → (c = 'E' ∨ c = 'e') → IntegerForm es z →
      Form (ds ++ c :: es) (.number (q * (10 : Rat) ^ z) (negative (ds ++ c :: es)))
  | inf : Form ['I', 'N', 'F'] .posInf
  | plusInf : Form ['+', 'I', 'N', 'F'] .posInf
  | negInf : Form ['-', 'I', 'N', 'F'] .negInf
  | nan : Form ['N', 'a', 'N'] .nan

/-! ## The grammar determines a unique input -/

private theorem absent {c : Char} (hc : ¬ c.isDigit)
    (plus : c ≠ '+') (minus : c ≠ '-') (s : Sign) {ds : List Char} (hd : digits ds) :
    c ∉ s.chars ++ ds := by
  have h : c ∉ ds := fun mem => hc (hd c mem)
  cases s <;> simp [Sign.chars, plus, minus, h]

private theorem integer_absent {c : Char} (hc : ¬ c.isDigit)
    (plus : c ≠ '+') (minus : c ≠ '-') {ds : List Char} {z : Int} (f : IntegerForm ds z) :
    c ∉ ds := by
  obtain ⟨s, _, hd, _⟩ := f
  exact absent hc plus minus s hd

private theorem decimal_absent {c : Char} (hc : ¬ c.isDigit)
    (plus : c ≠ '+') (minus : c ≠ '-') (pt : c ≠ '.')
    {ds : List Char} {q : Rat} (f : DecimalForm ds q) : c ∉ ds := by
  cases f with
  | whole h => exact integer_absent hc plus minus h
  | point s a b ha hb _ =>
    have h : c ∉ b := fun mem => hc (hb c mem)
    intro mem
    rcases List.mem_append.mp mem with left | right
    · exact absent hc plus minus s ha left
    · simp [pt, h] at right

theorem marker_absent {c : Char} (hc : c = 'E' ∨ c = 'e')
    {ds : List Char} {q : Rat} (f : DecimalForm ds q) : c ∉ ds := by
  rcases hc with rfl | rfl <;>
    exact decimal_absent (by decide) (by decide) (by decide) (by decide) f

private theorem unique_marker {a b u v : List Char} {c d : Char}
    (ha : d ∉ a) (hu : c ∉ u) (e : a ++ c :: b = u ++ d :: v) :
    a = u ∧ c = d ∧ b = v := by
  induction a generalizing u with
  | nil =>
    cases u with
    | nil => exact ⟨rfl, List.cons.inj e⟩
    | cons x xs =>
      have eq : c = x := (List.cons.inj e).1
      exact False.elim (hu (by simp [eq]))
  | cons x xs ih =>
    cases u with
    | nil =>
      have eq : x = d := (List.cons.inj e).1
      exact False.elim (ha (by simp [eq]))
    | cons y ys =>
      obtain ⟨rfl, tails⟩ := List.cons.inj e
      obtain ⟨rfl, eq⟩ := ih (fun h => ha (.tail _ h)) (fun h => hu (.tail _ h)) tails
      exact ⟨rfl, eq⟩

theorem Form.special_cases {xs : List Char} {x : Input} (h : Form xs x) (mem : 'N' ∈ xs) :
    (xs = ['I', 'N', 'F'] ∧ x = .posInf) ∨
    (xs = ['+', 'I', 'N', 'F'] ∧ x = .posInf) ∨
    (xs = ['-', 'I', 'N', 'F'] ∧ x = .negInf) ∨
    (xs = ['N', 'a', 'N'] ∧ x = .nan) := by
  cases h with
  | finite f =>
    exact False.elim (decimal_absent (by decide) (by decide) (by decide) (by decide) f mem)
  | @scientific ds es _ _ c f mark exp =>
    have a : 'N' ∉ ds := decimal_absent (by decide) (by decide) (by decide) (by decide) f
    have b : 'N' ∉ es := integer_absent (by decide) (by decide) (by decide) exp
    rcases mark with rfl | rfl <;> simp [a, b] at mem
  | inf | plusInf | negInf | nan => decide

private theorem numeral {xs : List Char} {x : Input} (h : Form xs x) (hn : 'N' ∉ xs) :
    (∃ q, DecimalForm xs q ∧ x = .number q (negative xs)) ∨
    ∃ ds es c q z, xs = ds ++ c :: es ∧ DecimalForm ds q ∧
      (c = 'E' ∨ c = 'e') ∧ IntegerForm es z ∧
      x = .number (q * (10 : Rat)^z) (negative xs) := by
  cases h with
  | finite f => exact .inl ⟨_, f, rfl⟩
  | scientific f mark exp => exact .inr ⟨_, _, _, _, _, rfl, f, mark, exp, rfl⟩
  | inf | plusInf | negInf | nan => simp at hn

theorem Form.functional {xs : List Char} {x y : Input}
    (h : Form xs x) (k : Form xs y) : x = y := by
  by_cases hn : 'N' ∈ xs
  · have other := k.special_cases hn
    rcases h.special_cases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simpa [eq_comm] using other
  rcases numeral h hn with ⟨_, f, rfl⟩ | ⟨a, b, c, _, _, ea, f, mc, i, rfl⟩ <;>
    rcases numeral k hn with ⟨_, g, rfl⟩ | ⟨u, v, d, _, _, eu, g, md, j, rfl⟩
  · rw [f.functional g]
  · exact False.elim (marker_absent md f (by rw [eu]; simp))
  · exact False.elim (marker_absent mc g (by rw [ea]; simp))
  · obtain ⟨rfl, rfl, rfl⟩ := unique_marker
      (marker_absent md f) (marker_absent mc g) (ea.symm.trans eu)
    rw [f.functional g, i.functional j]

section
open scoped Classical

noncomputable def parse (s : String) : Option Input :=
  if h : ∃ x, Form s.toList x then some h.choose else none

theorem parse_iff {s : String} {x : Input} : parse s = some x ↔ Form s.toList x := by
  unfold parse
  split
  next h =>
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec, fun hx => h.choose_spec.functional hx⟩
  next h => exact ⟨(fun e => nomatch e), fun hx => False.elim (h ⟨x, hx⟩)⟩

end

theorem parse_inf : parse "INF" = some .posInf := parse_iff.mpr .inf
theorem parse_plus_inf : parse "+INF" = some .posInf := parse_iff.mpr .plusInf
theorem parse_neg_inf : parse "-INF" = some .negInf := parse_iff.mpr .negInf
theorem parse_nan : parse "NaN" = some .nan := parse_iff.mpr .nan

/-! ## The sign is part of the spelling, including at zero -/

theorem parse_leading {s : String} {q : Rat} {b : Bool}
    (h : parse s = some (.number q b)) : b = true ↔ s.toList.head? = some '-' := by
  have f := parse_iff.mp h
  generalize s.toList = ds at *
  cases f <;> exact beq_iff_eq

private theorem signed_integer {s : Sign} {ds : List Char} {n : Nat}
    (absent : '-' ∉ ds) (nz : s.apply n ≠ 0) :
    negative (s.chars ++ ds) = true ↔ s.apply n < 0 := by
  have no : ds.head? ≠ some '-' := by
    intro eq
    obtain ⟨tail, e⟩ := List.head?_eq_some_iff.mp eq
    exact absent (by simp [e])
  cases s <;> simp [negative, Sign.chars, Sign.apply, no] at * <;> omega

private theorem no_minus {ds : List Char} (h : digits ds) : '-' ∉ ds :=
  fun mem => (by decide : ¬ '-'.isDigit) (h _ mem)

private theorem decimal_sign {ds : List Char} {q : Rat}
    (f : DecimalForm ds q) (nz : q ≠ 0) : negative ds = true ↔ q < 0 := by
  cases f with
  | whole h =>
    obtain ⟨s, _, digits, _⟩ := h
    rw [Rat.intCast_neg_iff]
    exact signed_integer (no_minus digits) (mt Rat.intCast_eq_zero_iff.mpr nz)
  | point s w f hw hf _ =>
    have pos : (0 : Rat) < ((10 ^ f.length : Nat) : Rat) :=
      Rat.natCast_pos.mpr (Nat.pow_pos (by decide))
    rw [List.append_assoc, Rat.div_lt_iff pos, Rat.zero_mul, Rat.intCast_neg_iff]
    apply signed_integer
    · simp [no_minus hw, no_minus hf]
    · intro eq
      exact nz (by rw [eq, Rat.intCast_zero, Rat.div_def, Rat.zero_mul])

private theorem decimal_ne_nil {ds : List Char} {q : Rat}
    (f : DecimalForm ds q) : ds ≠ [] := by
  cases f with
  | whole h =>
    obtain ⟨_, _, _, ne⟩ := h
    simp [ne]
  | point => simp

theorem parse_sign {s : String} {q : Rat} {b : Bool}
    (h : parse s = some (.number q b)) (nonzero : q ≠ 0) : b = true ↔ q < 0 := by
  have f := parse_iff.mp h
  generalize s.toList = ds at f
  cases f with
  | finite form => exact decimal_sign form nonzero
  | @scientific ds es x z c form _ _ =>
    have nz : x ≠ 0 := fun eq => nonzero (by rw [eq, Rat.zero_mul])
    have head : negative (ds ++ c :: es) = negative ds := by
      cases ds with
      | nil => exact False.elim (decimal_ne_nil form rfl)
      | cons => rfl
    rw [head, Rat.mul_neg_iff_of_pos_right (Rat.zpow_pos (by decide : (0 : Rat) < 10))]
    exact decimal_sign form nz

/-! ## Lexical witnesses -/

theorem number_witness {q : Rat} (h : FiniteDecimal q) :
    ∃ sign s, parse s = some (.number q sign) := by
  obtain ⟨z, k, rfl⟩ := h
  obtain ⟨s, value⟩ := decimal_surjective z k
  exact ⟨_, s, parse_iff.mpr (.finite (decimal_iff.mp value))⟩

theorem zero_witness (sign : Bool) : ∃ s, parse s = some (.number 0 sign) := by
  cases sign with
  | false =>
    exact ⟨"0", parse_iff.mpr (.finite (.whole (.numeral .omitted ['0']
      (by simp [digits]) (by decide))))⟩
  | true =>
    exact ⟨"-0", parse_iff.mpr (.finite (.whole (.numeral .minus ['0']
      (by simp [digits]) (by decide))))⟩

theorem signed_witness {q : Rat} {b : Bool} (h : FiniteDecimal q)
    (sign : q ≠ 0 → (b = true ↔ q < 0)) : ∃ s, parse s = some (.number q b) := by
  by_cases zero : q = 0
  · subst q
    exact zero_witness b
  obtain ⟨d, s, form⟩ := number_witness h
  have same : b = d := by
    have eq := (sign zero).trans (parse_sign form zero).symm
    cases b <;> cases d <;> simp_all
  exact ⟨s, same.symm ▸ form⟩

private theorem scientific_decimal {q : Rat} (h : FiniteDecimal q) (z : Int) :
    FiniteDecimal (q * (10 : Rat)^z) := by
  obtain ⟨m, k, rfl⟩ := h
  cases z with
  | ofNat n =>
    refine ⟨m * ((10^n : Nat) : Int), k, ?_⟩
    rw [Rat.intCast_mul, Rat.intCast_natCast, Rat.natCast_pow 10 n, Rat.div_def, Rat.div_def,
      Rat.mul_assoc, Rat.mul_assoc, Rat.mul_comm _ ((10 : Rat) ^ Int.ofNat n)]
    rfl
  | negSucc n =>
    refine ⟨m, n + 1 + k, ?_⟩
    rw [Nat.pow_add, Rat.natCast_mul, Rat.natCast_pow 10 (n+1),
      Rat.div_def, Rat.div_def, Rat.inv_mul_rev, Rat.mul_assoc]
    rfl

private theorem raw_decimal {ds : List Char} {q : Rat} (f : DecimalForm ds q) :
    FiniteDecimal q :=
  decimal_exact (s := String.ofList ds) (decimal_iff.mpr (by simpa using f))

/-- Scientific notation changes the spelling options but leaves
the set of exact inputs unchanged. The two zero signs are independent. -/
theorem number_image (q : Rat) (b : Bool) :
    (∃ s, parse s = some (.number q b)) ↔
    FiniteDecimal q ∧ (q ≠ 0 → (b = true ↔ q < 0)) := by
  constructor
  · rintro ⟨s, h⟩
    refine ⟨?_, parse_sign h⟩
    have f := parse_iff.mp h
    generalize s.toList = ds at f
    cases f with
    | finite lex => exact raw_decimal lex
    | scientific lex _ _ => exact scientific_decimal (raw_decimal lex) _
  · rintro ⟨mem, sign⟩
    exact signed_witness mem sign

#print axioms number_image
#print axioms Form.functional
#print axioms parse_iff
#print axioms parse_leading
#print axioms parse_sign
#print axioms signed_witness
#print axioms number_witness
#print axioms zero_witness

end L4Factoidal.OWL.DS.Floating

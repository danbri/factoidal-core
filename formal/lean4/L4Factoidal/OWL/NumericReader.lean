/-
Executable reader for the exact numeric OWL 2 lexical spaces.
Its three results, including rejection, are proved equal to the
denotations specified in NumericLexical.
-/
import L4Factoidal.OWL.NumericLexical

namespace L4Factoidal.OWL.DS.Numeric.Reader

local instance (xs : List Char) : Decidable (digits xs) :=
  decidable_of_iff (xs.all Char.isDigit = true) List.all_eq_true

/-! ## Lexical mappings -/

private def splitSign : List Char → Sign × List Char
  | '+' :: xs => (.plus, xs)
  | '-' :: xs => (.minus, xs)
  | xs => (.omitted, xs)

private def integerChars (xs : List Char) : Option Int :=
  let sign := (splitSign xs).1
  let ds := (splitSign xs).2
  if digits ds ∧ ds ≠ [] then some (sign.apply (magnitude ds)) else none

def integer (s : String) : Option Int := integerChars s.toList

private def withPoint (left f : List Char) : Option Rat :=
  let sign := (splitSign left).1
  let w := (splitSign left).2
  if digits w ∧ digits f ∧ w ++ f ≠ [] then
    some (mkRat (sign.apply (magnitude (w ++ f))) (10 ^ f.length))
  else none

def decimal (s : String) : Option Rat :=
  match s.toList.splitOn '.' with
  | [xs] => (integerChars xs).map (fun z : Int => (z : Rat))
  | [left, f] => withPoint left f
  | _ => none

def rational (s : String) : Option Rat :=
  match s.toList.splitOn '/' with
  | [n, d] =>
    if digits d ∧ 0 < magnitude d then
      (integerChars n).map (fun z : Int => mkRat z (magnitude d))
    else none
  | _ => none

/-! ## Agreement with the grammatical relations -/

private theorem join_sign (xs : List Char) :
    (splitSign xs).1.chars ++ (splitSign xs).2 = xs := by
  unfold splitSign
  split <;> rfl

private theorem split_sign (sign : Sign) {ds : List Char} (h : digits ds) :
    splitSign (sign.chars ++ ds) = (sign, ds) := by
  cases sign with
  | plus | minus => rfl
  | omitted =>
    change splitSign ds = _
    unfold splitSign
    split
    · simp [digits] at h
    · simp [digits] at h
    · rfl

private theorem separator {c : Char} {ds : List Char} (hc : ¬ c.isDigit)
    (hd : digits ds) : c ∉ ds :=
  fun mem => hc (hd c mem)

private theorem no_separator {c : Char} {ds : List Char} (sign : Sign)
    (hc : ¬ c.isDigit) (hp : c ≠ '+') (hm : c ≠ '-') (hd : digits ds) :
    c ∉ sign.chars ++ ds := by
  cases sign <;> simp [Sign.chars, hp, hm, separator hc hd]

private theorem integerChars_iff {xs : List Char} {z : Int} :
    integerChars xs = some z ↔ IntegerForm xs z := by
  constructor
  · intro h
    simp only [integerChars] at h
    split at h
    next good =>
      rw [← join_sign xs, ← Option.some.inj h]
      exact .numeral _ _ good.1 good.2
    next => contradiction
  · rintro ⟨sign, ds, hd, ne⟩
    simp [integerChars, split_sign sign hd, hd, ne]

theorem integer_iff {s : String} {z : Int} :
    integer s = some z ↔ IntegerForm s.toList z := integerChars_iff

private theorem join_two {c : Char} {xs a b : List Char}
    (e : xs.splitOn c = [a, b]) : xs = a ++ c :: b := by
  have h := List.intercalate_splitOn (xs := xs) c
  rw [e] at h
  simpa using h.symm

theorem decimal_iff {s : String} {q : Rat} :
    decimal s = some q ↔ DecimalForm s.toList q := by
  unfold decimal
  constructor
  · intro h
    split at h
    next xs e =>
      have recovers := List.intercalate_splitOn (xs := s.toList) '.'
      rw [e] at recovers
      have eq : xs = s.toList := by simpa using recovers
      rw [Option.map_eq_some_iff] at h
      obtain ⟨z, hz, rfl⟩ := h
      rw [← eq]
      exact .whole (integerChars_iff.mp hz)
    next left f e =>
      simp only [withPoint] at h
      split at h
      next good =>
        rw [join_two e, ← join_sign left, ← Option.some.inj h, Rat.mkRat_eq_div]
        exact .point _ _ _ good.1 good.2.1 good.2.2
      next => contradiction
    next => contradiction
  · intro form
    generalize s.toList = xs at *
    cases form with
    | whole h =>
      obtain ⟨sign, ds, hd, ne⟩ := h
      rw [List.splitOn_eq_singleton
        (no_separator sign (by decide) (by decide) (by decide) hd)]
      simp [integerChars, split_sign sign hd, hd, ne]
    | point sign w f hw hf ne =>
      rw [List.splitOn_append_cons_self,
        List.splitOn_eq_singleton (no_separator sign (by decide) (by decide) (by decide) hw),
        List.splitOn_eq_singleton (separator (by decide) hf)]
      simp [withPoint, split_sign sign hw, hw, hf, ne, Rat.mkRat_eq_div]

theorem rational_iff {s : String} {q : Rat} :
    rational s = some q ↔ RationalForm s.toList q := by
  unfold rational
  constructor
  · intro h
    split at h
    next n d e =>
      split at h
      next good =>
        rw [Option.map_eq_some_iff] at h
        obtain ⟨z, hz, rfl⟩ := h
        rw [join_two e, Rat.mkRat_eq_div]
        exact .fraction _ (integerChars_iff.mp hz) good.1 good.2
      next => contradiction
    next => contradiction
  · intro form
    generalize s.toList = xs at *
    obtain ⟨d, ⟨sign, ds, hd, ne⟩, dd, pos⟩ := form
    rw [List.splitOn_append_cons_self,
      List.splitOn_eq_singleton (no_separator sign (by decide) (by decide) (by decide) hd),
      List.splitOn_eq_singleton (separator (by decide) dd)]
    simp [dd, pos, integerChars, split_sign sign hd, hd, ne, Rat.mkRat_eq_div]


theorem integer_eq (s : String) : integer s = Numeric.integer s :=
  Option.ext fun _ => integer_iff.trans Numeric.integer_iff.symm

theorem decimal_eq (s : String) : decimal s = Numeric.decimal s :=
  Option.ext fun _ => decimal_iff.trans Numeric.decimal_iff.symm

theorem rational_eq (s : String) : rational s = Numeric.rational s :=
  Option.ext fun _ => rational_iff.trans Numeric.rational_iff.symm

#print axioms integer_eq
#print axioms decimal_eq
#print axioms rational_eq

end L4Factoidal.OWL.DS.Numeric.Reader

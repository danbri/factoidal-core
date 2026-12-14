/-
Executable reader for the shared XSD 1.1 float and double grammar,
§§3.3.4.2 and 3.3.5.2.
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#float

The reader retains the exact rational and the lexical sign for later
rounding. The exponent limit belongs only to this implementation.
The specification in FloatingLexical contains no such bound.
-/
import L4Factoidal.OWL.FloatingLexical
import L4Factoidal.OWL.NumericReader

namespace L4Factoidal.OWL.DS.Floating.Reader

/-- Bound the magnitude of an explicitly supplied exponent before
raising ten to that power. Leading zeroes do not change the bound.
Unlimited operation is an explicit opt-in for trusted inputs. A short
numeral can otherwise require integers of impractical size. -/
inductive Budget where
  | limited (maxAbs : Nat)
  | unlimited
  deriving DecidableEq, Repr

def Budget.Allows : Budget → Int → Prop
  | .limited n, z => z.natAbs ≤ n
  | .unlimited, _ => True

instance (b : Budget) (z : Int) : Decidable (b.Allows z) := by
  cases b <;> unfold Budget.Allows <;> infer_instance

def limit : Nat := 4096
def defaultBudget : Budget := .limited limit

/-- A decimal without an exponent and every special value are in budget.
The condition refers only to the grammar and exponent, independently of
the procedure below. -/
def Within (b : Budget) (s : String) : Prop :=
  ∀ ds c es q z, s.toList = ds ++ c :: es → Numeric.DecimalForm ds q →
    (c = 'E' ∨ c = 'e') → Numeric.IntegerForm es z → b.Allows z

theorem within_unlimited (s : String) : Within .unlimited s :=
  fun _ _ _ _ _ _ _ _ _ => trivial

def WithinBudget : String → Prop := Within defaultBudget

inductive Result where
  | parsed (x : Input)
  | invalid
  | overBudget
  deriving DecidableEq, Repr

private def special : List Char → Result
  | ['I','N','F'] | ['+','I','N','F'] => .parsed .posInf
  | ['-','I','N','F'] => .parsed .negInf
  | ['N','a','N'] => .parsed .nan
  | _ => .invalid

private def before (c : Char) := c != 'E' && c != 'e'

private def readChars (b : Budget) (xs : List Char) : Result :=
  match xs.dropWhile before with
  | [] =>
    match Numeric.Reader.decimal (.ofList xs) with
    | some q => .parsed (.number q (negative xs))
    | none => special xs
  | _ :: es =>
    match Numeric.Reader.decimal (.ofList (xs.takeWhile before)),
        Numeric.Reader.integer (.ofList es) with
    | some q, some z =>
      if b.Allows z then .parsed (.number (q * (10 : Rat) ^ z) (negative xs))
      else .overBudget
    | _, _ => .invalid

/-- Use this interface to distinguish invalid input from a budget refusal. -/
def readWith (b : Budget) (s : String) : Result := readChars b s.toList

/-- A partial result for clients that need evidence only on success. -/
def parseWith (b : Budget) (s : String) : Option Input :=
  match readWith b s with
  | .parsed x => some x
  | .invalid | .overBudget => none

/-- Default entry points use the bounded policy. -/
def read (s : String) : Result := readWith defaultBudget s
def parse (s : String) : Option Input := parseWith defaultBudget s

private theorem decimal_iff {xs : List Char} {q : Rat} :
    Numeric.Reader.decimal (.ofList xs) = some q ↔ Numeric.DecimalForm xs q := by
  rw [Numeric.Reader.decimal_iff, String.toList_ofList]

private theorem integer_iff {xs : List Char} {z : Int} :
    Numeric.Reader.integer (.ofList xs) = some z ↔ Numeric.IntegerForm xs z := by
  rw [Numeric.Reader.integer_iff, String.toList_ofList]

private theorem decimal_before {ds : List Char} {q : Rat} (h : Numeric.DecimalForm ds q) :
    ∀ c ∈ ds, before c := by
  intro c mem
  simp only [before, Bool.and_eq_true, bne_iff_ne]
  exact ⟨fun eq => marker_absent (.inl eq) h mem, fun eq => marker_absent (.inr eq) h mem⟩

private theorem finite (b : Budget) {ds : List Char} {q : Rat} (h : Numeric.DecimalForm ds q) :
    readChars b ds = .parsed (.number q (negative ds)) := by
  have drop : ds.dropWhile before = [] := by
    simpa using List.dropWhile_append_of_pos (l₂ := []) (decimal_before h)
  simp [readChars, drop, decimal_iff.mpr h]

private theorem scientific (b : Budget) {ds es : List Char} {c : Char} {q : Rat} {z : Int}
    (hd : Numeric.DecimalForm ds q) (hc : c = 'E' ∨ c = 'e') (he : Numeric.IntegerForm es z) :
    readChars b (ds ++ c :: es) =
      if b.Allows z then
        .parsed (.number (q * (10 : Rat) ^ z) (negative (ds ++ c :: es)))
      else .overBudget := by
  have stop : ¬ before c := by rcases hc with rfl | rfl <;> decide
  simp [readChars, List.takeWhile_append_of_pos (decimal_before hd),
    List.dropWhile_append_of_pos (decimal_before hd), stop, decimal_iff.mpr hd, integer_iff.mpr he]

private theorem parts {xs es : List Char} {c : Char} (h : xs.dropWhile before = c :: es) :
    xs = xs.takeWhile before ++ c :: es ∧ (c = 'E' ∨ c = 'e') := by
  constructor
  · rw [← h, List.takeWhile_append_dropWhile]
  · have head := List.head?_dropWhile_not before xs
    simp [h, before] at head
    by_cases first : c = 'E'
    · exact .inl first
    · exact .inr (head first)

private theorem special_sound {xs : List Char} {x : Input} (h : special xs = .parsed x) :
    Form xs x := by
  unfold special at h
  split at h <;> cases h
  · exact .inf
  · exact .plusInf
  · exact .negInf
  · exact .nan

private theorem accepted {b : Budget} {xs : List Char} {x : Input} (h : readChars b xs = .parsed x) :
    Form xs x := by
  unfold readChars at h
  split at h
  · split at h
    · next q eq => cases h; exact .finite (decimal_iff.mp eq)
    · exact special_sound h
  · next c es suffix =>
    obtain ⟨splitAt, marker⟩ := parts suffix
    split at h <;> try contradiction
    next q z dec int =>
      split at h <;> try contradiction
      cases h
      have form := Form.scientific (decimal_iff.mp dec) marker (integer_iff.mp int)
      rwa [← splitAt] at form

/-- Only a genuine scientific numeral with an out-of-budget exponent
gives a resource refusal. The unbounded power is never computed here. -/
theorem overBudgetWith_iff (b : Budget) (s : String) :
    readWith b s = .overBudget ↔ ¬ Within b s := by
  constructor
  · intro h budget
    unfold readWith readChars at h
    split at h
    · split at h <;> try contradiction
      unfold special at h
      split at h <;> contradiction
    · next c es suffix =>
      obtain ⟨splitAt, marker⟩ := parts suffix
      split at h <;> try contradiction
      next q z dec int =>
        have le := budget _ _ _ _ _ splitAt (decimal_iff.mp dec) marker (integer_iff.mp int)
        simp [le] at h
  · intro bad
    apply Classical.byContradiction
    intro notOver
    apply bad
    intro ds c es q z eq hd hc he
    unfold readWith at notOver
    rw [eq, scientific b hd hc he] at notOver
    exact Classical.byContradiction fun h => notOver (if_neg h)

/-- Every accepted numeral denotes the specified exact input. -/
theorem parseWith_sound {b : Budget} {s : String} {x : Input} (h : parseWith b s = some x) :
    Floating.parse s = some x := by
  unfold parseWith at h
  split at h <;> cases h
  exact Floating.parse_iff.mpr (accepted (b := b) (by assumption))

private theorem parsed_of_form {b : Budget} {xs : List Char} {x : Input} (h : Form xs x)
    (ok : readChars b xs ≠ .overBudget) : readChars b xs = .parsed x := by
  cases h with
  | finite hd => exact finite b hd
  | scientific hd hc he =>
    rw [scientific b hd hc he] at ok ⊢
    split <;> simp_all
  | _ => rfl

theorem parseWith_iff {b : Budget} {s : String} {x : Input} :
    parseWith b s = some x ↔ Floating.parse s = some x ∧ Within b s := by
  constructor
  · intro h
    refine ⟨parseWith_sound h, Classical.byContradiction fun bad => ?_⟩
    simp [parseWith, (overBudgetWith_iff b s).mpr bad] at h
  · rintro ⟨h, ok⟩
    have allowed : readChars b s.toList ≠ .overBudget := fun over => (overBudgetWith_iff b s).mp over ok
    have hit := parsed_of_form (Floating.parse_iff.mp h) allowed
    simp [parseWith, readWith, hit]

theorem parseWith_eq {b : Budget} {s : String} (h : Within b s) :
    parseWith b s = Floating.parse s :=
  Option.ext fun _ => parseWith_iff.trans (and_iff_left h)

theorem parseWith_unlimited (s : String) : parseWith .unlimited s = Floating.parse s :=
  parseWith_eq (within_unlimited s)

/-- Increasing the limit preserves every successful result, including
the sign of a zero input. -/
theorem parseWith_of_le {n m : Nat} {s : String} {x : Input} (le : n ≤ m)
    (h : parseWith (.limited n) s = some x) : parseWith (.limited m) s = some x := by
  obtain ⟨denotes, ok⟩ := parseWith_iff.mp h
  refine parseWith_iff.mpr ⟨denotes, ?_⟩
  intro ds c es q z eq hd hc he
  exact Nat.le_trans (ok ds c es q z eq hd hc he) le

/-- An invalid result rules out a denotation even in the unbounded
specification. An out-of-budget numeral cannot prove invalidity. -/
theorem invalidWith_iff (b : Budget) (s : String) :
    readWith b s = .invalid ↔ Floating.parse s = none := by
  constructor
  · intro h
    have ok : Within b s := by
      apply Classical.byContradiction
      intro bad
      rw [(overBudgetWith_iff b s).mpr bad] at h
      contradiction
    rw [← parseWith_eq ok]
    simp [parseWith, h]
  · intro h
    cases result : readWith b s with
    | invalid => rfl
    | parsed x =>
      have hit : parseWith b s = some x := by simp [parseWith, result]
      rw [parseWith_sound hit] at h
      contradiction
    | overBudget =>
      apply False.elim
      apply (overBudgetWith_iff b s).mp result
      intro ds c es q z eq hd hc he
      have form := Form.scientific hd hc he
      rw [← eq] at form
      rw [Floating.parse_iff.mpr form] at h
      contradiction

/-! ## Default policy -/

theorem overBudget_iff (s : String) : read s = .overBudget ↔ ¬ WithinBudget s :=
  overBudgetWith_iff defaultBudget s

theorem invalid_iff (s : String) : read s = .invalid ↔ Floating.parse s = none :=
  invalidWith_iff defaultBudget s

theorem sound {s : String} {x : Input} (h : parse s = some x) :
    Floating.parse s = some x := parseWith_sound h

theorem parse_iff {s : String} {x : Input} :
    parse s = some x ↔ Floating.parse s = some x ∧ WithinBudget s :=
  parseWith_iff

theorem parse_eq {s : String} (h : WithinBudget s) : parse s = Floating.parse s :=
  parseWith_eq h

#print axioms invalidWith_iff
#print axioms overBudgetWith_iff
#print axioms parseWith_iff
#print axioms parseWith_unlimited
#print axioms parseWith_of_le
#print axioms invalid_iff
#print axioms sound
#print axioms overBudget_iff
#print axioms parse_iff
#print axioms parse_eq

end L4Factoidal.OWL.DS.Floating.Reader

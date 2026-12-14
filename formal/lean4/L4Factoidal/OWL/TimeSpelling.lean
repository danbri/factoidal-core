/-
OWL 2 Structural Specification §4.7. XML Schema 1.1 Part 2 §§3.3.7.2,
3.4.28.1 and D.2.2, dateTime and dateTimeStamp lexical fragments.
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#dateTime

Spelling retains the actual signs and fractional digits. The calendar
constraints, clock ranges, end-of-day rule and mandatory timezone for
dateTimeStamp are additional conditions on a spelling.
-/
import L4Factoidal.OWL.NumericLexical

namespace L4Factoidal.OWL.DS.Time

abbrev Pair := Char × Char

def Pair.val (p : Pair) : Nat := Numeric.magnitude [p.1, p.2]

def Pair.shape (p : Pair) : Prop := p.1.isDigit ∧ p.2.isDigit

instance (p : Pair) : Decidable p.shape := by unfold Pair.shape; infer_instance

inductive Suffix where
  | absent
  | zulu
  | offset (minus : Bool) (hour minute : Pair)
  deriving DecidableEq, Repr

def Suffix.render : Suffix → List Char
  | .absent => []
  | .zulu => ['Z']
  | .offset minus h m => [if minus then '-' else '+', h.1, h.2, ':', m.1, m.2]

def Suffix.shape : Suffix → Prop
  | .absent | .zulu => True
  | .offset _ h m => h.shape ∧ m.shape ∧ m.val < 60 ∧ 60 * h.val + m.val ≤ 840

instance (s : Suffix) : Decidable s.shape := by cases s <;> unfold Suffix.shape <;> infer_instance

/-- The last branch of production [63] allows 14:00 and no later time. -/
theorem Suffix.offset_iff {minus : Bool} {h m : Pair} :
    (Suffix.offset minus h m).shape ↔ h.shape ∧ m.shape ∧
      ((h.val < 14 ∧ m.val < 60) ∨ (h.val = 14 ∧ m.val = 0)) := by
  rw [Suffix.shape]
  exact and_congr Iff.rfl (and_congr Iff.rfl (by omega))

/-- Offset minutes east of UTC. The three written zero offsets all
denote zero, distinct from an absent offset. -/
def Suffix.value : Suffix → Option Int
  | .absent => none
  | .zulu => some 0
  | .offset minus h m =>
    let n := ((60 * h.val + m.val : Nat) : Int)
    some (if minus then -n else n)

structure Spelling where
  minus : Bool
  year : List Char
  month : Pair
  day : Pair
  hour : Pair
  minute : Pair
  second : Pair
  fraction : List Char
  zone : Suffix
  deriving DecidableEq, Repr

def Spelling.render (p : Spelling) : List Char :=
  (if p.minus then ['-'] else []) ++ p.year ++
  ['-', p.month.1, p.month.2, '-', p.day.1, p.day.2, 'T', p.hour.1, p.hour.2,
    ':', p.minute.1, p.minute.2, ':', p.second.1, p.second.2] ++
  (if p.fraction = [] then [] else '.' :: p.fraction) ++ p.zone.render

/-- Year digits allow a leading zero only for a four-digit year.
The empty fraction represents omission of both the point and digits. -/
def Spelling.shape (p : Spelling) : Prop :=
  Numeric.digits p.year ∧ 4 ≤ p.year.length ∧
  (p.year.length = 4 ∨ p.year.head? ≠ some '0') ∧
  p.month.shape ∧ p.day.shape ∧ p.hour.shape ∧ p.minute.shape ∧ p.second.shape ∧
  Numeric.digits p.fraction ∧ p.zone.shape

local instance (xs : List Char) : Decidable (Numeric.digits xs) :=
  decidable_of_iff (xs.all Char.isDigit = true) List.all_eq_true

instance (p : Spelling) : Decidable p.shape := by unfold Spelling.shape; infer_instance

theorem Spelling.fraction_digits {p : Spelling} (h : p.shape) :
    Numeric.digits p.fraction := h.2.2.2.2.2.2.2.2.1

theorem Spelling.zone_shape {p : Spelling} (h : p.shape) : p.zone.shape :=
  h.2.2.2.2.2.2.2.2.2

theorem Spelling.zone_bound {p : Spelling} (h : p.shape) (i : Int)
    (hi : p.zone.value = some i) : -840 ≤ i ∧ i ≤ 840 := by
  have hs := zone_shape h
  cases eq : p.zone with
  | absent => simp [eq, Suffix.value] at hi
  | zulu => simp [eq, Suffix.value] at hi; omega
  | offset minus h m =>
    rw [eq, Suffix.shape] at hs
    cases minus <;> simp [eq, Suffix.value] at hi <;> omega


/-! ## Uniqueness of the lexical decomposition -/

theorem Suffix.injective {a b : Suffix} (h : a.render = b.render) : a = b := by
  rcases a with _ | _ | ⟨(_ | _), ⟨_, _⟩, ⟨_, _⟩⟩ <;>
    rcases b with _ | _ | ⟨(_ | _), ⟨_, _⟩, ⟨_, _⟩⟩ <;>
      simp [Suffix.render, and_assoc] at h ⊢ <;> exact h

private theorem no_dot (z : Suffix) : z.render.head? ≠ some '.' := by
  rcases z with _ | _ | ⟨(_ | _), _, _⟩ <;> simp [Suffix.render]

private theorem no_digits (z : Suffix) : z.render.takeWhile Char.isDigit = [] := by
  rcases z with _ | _ | ⟨(_ | _), _, _⟩ <;> rfl

/-- The optional point separates the seconds from a nonempty fraction.
A timezone never begins with a point or a digit. -/
private theorem fraction_unique {a b : List Char} {s t : Suffix}
    (ha : Numeric.digits a) (hb : Numeric.digits b)
    (eq : (if a = [] then [] else '.' :: a) ++ s.render =
      (if b = [] then [] else '.' :: b) ++ t.render) :
    a = b ∧ s = t := by
  by_cases ea : a = [] <;> by_cases eb : b = []
  · simp only [ea, eb, if_true, List.nil_append] at eq
    exact ⟨ea.trans eb.symm, Suffix.injective eq⟩
  · have first := congrArg List.head? eq
    simp [ea, eb, no_dot] at first
  · have first := congrArg List.head? eq.symm
    simp [ea, eb, no_dot] at first
  · simp only [if_neg ea, if_neg eb, List.cons_append, List.cons.injEq, true_and] at eq
    have same := congrArg (List.takeWhile Char.isDigit) eq
    rw [List.takeWhile_append_of_pos ha, List.takeWhile_append_of_pos hb] at same
    simp only [no_digits, List.append_nil] at same
    subst b
    exact ⟨rfl, Suffix.injective (List.append_cancel_left eq)⟩

private theorem year_sign {p : Spelling} (hp : p.shape) :
    p.render.head? = some '-' ↔ p.minus = true := by
  cases e : p.year with
  | nil =>
    have := hp.2.1
    simp [e] at this
  | cons c ds =>
    have digit := hp.1 c (by simp [e])
    have ne : c ≠ '-' := by rintro rfl; contradiction
    cases m : p.minus <;> simp [Spelling.render, e, m, ne]

private theorem year_unique {a b u v : List Char}
    (ha : Numeric.digits a) (hb : Numeric.digits b)
    (eq : a ++ '-' :: u = b ++ '-' :: v) : a = b ∧ u = v := by
  have same := congrArg (List.takeWhile Char.isDigit) eq
  rw [List.takeWhile_append_of_pos ha, List.takeWhile_append_of_pos hb] at same
  simp [show ¬ '-'.isDigit by decide] at same
  subst b
  exact ⟨rfl, (List.cons.inj (List.append_cancel_left eq)).2⟩

/-- The same list of characters cannot admit two well-shaped
decompositions. The sign and year determine the start of the fixed
width fields. Only the fraction and timezone then remain variable. -/
theorem Spelling.injective {p q : Spelling} (hp : p.shape) (hq : q.shape)
    (h : p.render = q.render) : p = q := by
  have sign : p.minus = q.minus := by
    apply Bool.eq_iff_iff.mpr
    rw [← year_sign hp, ← year_sign hq, h]
  simp only [render, sign, List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨yearEq, rest⟩ := year_unique hp.1 hq.1 (List.append_cancel_left h)
  simp only [List.cons.injEq, true_and] at rest
  obtain ⟨m₁, m₂, d₁, d₂, h₁, h₂, i₁, i₂, s₁, s₂, tail⟩ := rest
  obtain ⟨frac, zone⟩ := fraction_unique (fraction_digits hp) (fraction_digits hq) tail
  cases p
  cases q
  rw [Spelling.mk.injEq]
  exact ⟨sign, yearEq, Prod.ext m₁ m₂, Prod.ext d₁ d₂, Prod.ext h₁ h₂, Prod.ext i₁ i₂,
    Prod.ext s₁ s₂, frac, zone⟩

#print axioms Suffix.offset_iff
#print axioms Suffix.injective
#print axioms Spelling.zone_bound
#print axioms Spelling.injective

end L4Factoidal.OWL.DS.Time

/-
OWL 2 Structural Specification §4.7, second edition, 11 December 2012.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Time_Instants
XSD 1.1 Part 2 §§3.3.7, 3.4.28, D.2.2 and E.3.5, 5 April 2012.
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#dateTime

A raw lexical form must be the rendering of a legal spelling.
This relation determines a partial map by uniqueness. The lexical
space has no year or precision budget. Support obligations for
processors are separate from the datatype.
-/
import L4Factoidal.OWL.TimeCalendar
import L4Factoidal.OWL.TimeSpelling
import L4Factoidal.OWL.DatatypeVocabulary

namespace L4Factoidal.OWL.DS.Time
open L4Factoidal.RDF Struct.DL.DatatypeVocabulary

def dateTime : WfIri := ⟨xsd "dateTime", rfl⟩
def dateTimeStamp : WfIri := ⟨xsd "dateTimeStamp", rfl⟩

/-- The two datatypes share values. An explicit offset is mandatory
for the derived type even when the instant would otherwise be unique. -/
abbrev accepts (t : WfIri) (z : Option Int) : Prop :=
  t = dateTime ∨ (t = dateTimeStamp ∧ z ≠ none)

def space (t : WfIri) (x : Value) : Prop := valid x ∧ accepts t x.zone

theorem space_name {t : WfIri} {x : Value} (h : space t x) : Instant t.val := by
  rcases h.2 with rfl | ⟨rfl, _⟩
  · exact .inl rfl
  · exact .inr rfl

@[simp] theorem space_dateTime (x : Value) : space dateTime x ↔ valid x :=
  and_iff_left (.inl rfl)

@[simp] theorem space_stamp (x : Value) :
    space dateTimeStamp x ↔ valid x ∧ x.zone ≠ none := by
  simp [space, accepts, show dateTimeStamp ≠ dateTime by decide]

theorem stamp_subset {x : Value} (h : space dateTimeStamp x) : space dateTime x :=
  (space_dateTime x).mpr h.1

namespace Spelling

def yearValue (p : Spelling) : Int :=
  let y : Int := Numeric.magnitude p.year
  if p.minus then -y else y

/-- Section E.3.5, secondFragValue. Precision and trailing zeroes
are reflected in the scale. The resulting rational is exact. -/
def secondValue (p : Spelling) : Rat :=
  let m : Int := Numeric.magnitude (p.second.1 :: p.second.2 :: p.fraction)
  (m : Rat) / ((10 ^ p.fraction.length : Nat) : Rat)

theorem finite_second (p : Spelling) : Numeric.FiniteDecimal p.secondValue :=
  ⟨_, p.fraction.length, rfl⟩

def clock (p : Spelling) : Prop :=
  (p.hour.val < 24 ∧ p.minute.val < 60 ∧ p.second.val < 60 ∧
    0 ≤ p.secondValue ∧ p.secondValue < 60) ∨
  (p.hour.val = 24 ∧ p.minute.val = 0 ∧ p.second.val = 0 ∧
    p.fraction.all (· == '0') = true)

instance (p : Spelling) : Decidable p.clock := by unfold clock; infer_instance

def legal (p : Spelling) (t : WfIri) : Prop :=
  p.shape ∧ calendar p.yearValue p.month.val p.day.val ∧ p.clock ∧ accepts t p.zone.value

instance (p : Spelling) (t : WfIri) : Decidable (p.legal t) := by unfold legal; infer_instance

def value (p : Spelling) : Value :=
  if p.hour.val = 24 then midnight p.yearValue p.month.val p.day.val p.zone.value
  else ⟨p.yearValue, p.month.val, p.day.val, p.hour.val, p.minute.val, p.secondValue, p.zone.value⟩

@[simp] theorem value_zone (p : Spelling) : p.value.zone = p.zone.value := by
  unfold value
  split <;> simp

theorem value_mem {p : Spelling} {t : WfIri} (h : p.legal t) : space t p.value := by
  obtain ⟨sh, day, time, zone⟩ := h
  refine ⟨?_, by rwa [value_zone]⟩
  rcases time with ⟨h, m, _, lo, hi⟩ | ⟨h, _⟩
  · rw [value, if_neg (Nat.ne_of_lt h)]
    exact ⟨day, h, m, lo, hi, p.finite_second, zone_bound sh⟩
  · rw [value, if_pos h]
    exact midnight_valid day (zone_bound sh)

end Spelling

def Form (t : WfIri) (s : String) (x : Value) : Prop :=
  ∃ p : Spelling, p.legal t ∧ p.render = s.toList ∧ p.value = x

variable {t : WfIri} {s : String} {x y : Value}

theorem Form.mem (h : Form t s x) : space t x := by
  obtain ⟨_, hp, _, rfl⟩ := h
  exact Spelling.value_mem hp

theorem Form.functional {u : WfIri} (a : Form t s x) (b : Form u s y) : x = y := by
  obtain ⟨p, hp, ep, rfl⟩ := a
  obtain ⟨q, hq, eq, rfl⟩ := b
  exact congrArg Spelling.value (Spelling.injective hp.1 hq.1 (ep.trans eq.symm))

noncomputable def lexical (t : WfIri) (s : String) : Option Value := by
  classical
  exact if h : ∃ x, Form t s x then some h.choose else none

theorem lexical_iff : lexical t s = some x ↔ Form t s x := by
  unfold lexical
  split
  next h =>
    rw [Option.some.injEq]
    exact ⟨fun eq => eq ▸ h.choose_spec, fun hx => Form.functional h.choose_spec hx⟩
  next h => exact ⟨(fun eq => nomatch eq), fun hx => False.elim (h ⟨_, hx⟩)⟩

theorem lexical_mem (h : lexical t s = some x) : space t x := (lexical_iff.mp h).mem

/-- §3.4.28 restricts both lexical and value spaces. The literal
retains exactly the same value in the base datatype. -/
theorem stamp_iff :
    lexical dateTimeStamp s = some x ↔ lexical dateTime s = some x ∧ x.zone ≠ none := by
  simp only [lexical_iff]
  constructor
  · rintro ⟨p, ⟨sh, day, time, z⟩, spell, rfl⟩
    refine ⟨⟨p, ⟨sh, day, time, .inl rfl⟩, spell, rfl⟩, ?_⟩
    rw [Spelling.value_zone]
    exact (z.resolve_left (by decide)).2
  · rintro ⟨⟨p, ⟨sh, day, time, _⟩, spell, rfl⟩, z⟩
    rw [Spelling.value_zone] at z
    exact ⟨p, ⟨sh, day, time, .inr ⟨rfl, z⟩⟩, spell, rfl⟩

noncomputable def code (l : WfLiteral) : Option Value :=
  if l.val.direction = none then lexical (literalTerm l).1 (literalTerm l).2 else none

theorem code_iff {l : WfLiteral} :
    code l = some x ↔ l.val.direction = none ∧ lexical (literalTerm l).1 (literalTerm l).2 = some x := by
  unfold code
  split <;> simp_all

theorem code_mem {l : WfLiteral} (h : code l = some x) : space (literalTerm l).1 x :=
  lexical_mem (code_iff.mp h).2

#print axioms Form.functional
#print axioms lexical_mem
#print axioms stamp_iff
#print axioms code_mem

end L4Factoidal.OWL.DS.Time

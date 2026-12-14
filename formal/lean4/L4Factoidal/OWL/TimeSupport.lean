/-
OWL 2 Structural Specification §4.7 (second edition) and XSD 1.1
Part 2 §§5.1, 5.4, D.2.1, E.3.5.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Time_Instants
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#partial-implementation

Support for dateTime and dateTimeStamp. These predicates concern
external processor capabilities. Limits on those capabilities leave
the lexical and value spaces unchanged.
-/
import L4Factoidal.OWL.TimeLexical
import L4Factoidal.OWL.TimeImage

namespace L4Factoidal.OWL.DS.Time.Support
open L4Factoidal.RDF Struct.DL.DatatypeVocabulary

/-- On a valid second field this is exact expressibility using three
fraction digits. A spelling can use more digits, including trailing
zeroes. The numerator counts milliseconds within one minute. -/
def Milliseconds (q : Rat) : Prop :=
  ∃ i : Nat, q = (i : Rat) / ((1000 : Nat) : Rat)

theorem milliseconds_iff {q : Rat} (nonneg : 0 ≤ q) :
    Milliseconds q ↔ q.den ∣ 1000 := by
  constructor
  · rintro ⟨i, hi⟩
    change q = ((i : Int) : Rat) / ((1000 : Nat) : Rat) at hi
    rw [← Rat.mkRat_eq_div] at hi
    obtain ⟨k, _, _, den⟩ := Rat.mkRat_num_den (by decide) hi.symm
    exact ⟨k, den⟩
  · rintro ⟨k, hk⟩
    have nz : k ≠ 0 := by
      intro z
      rw [z, Nat.mul_zero] at hk
      contradiction
    refine ⟨q.num.toNat * k, ?_⟩
    change q = (((q.num.toNat * k : Nat) : Int) : Rat) / ((1000 : Nat) : Rat)
    rw [← Rat.mkRat_eq_div, hk, Int.natCast_mul, Int.toNat_of_nonneg (Rat.num_nonneg.mpr nonneg),
      Rat.mkRat_mul_right nz, Rat.mkRat_self]

/-- XSD §5.4 specifies year and second *values*. Apply both bounds
to the resulting local fields, after end-of-day normalisation and
without adjusting to UTC. Thus 9999-12-31T24:00:00 has year 10000,
outside the required range even though four digits were written. -/
def ValueMinimum (x : Value) : Prop :=
  0 ≤ x.year ∧ x.year < 10000 ∧ Milliseconds x.second

theorem valueMinimum_iff {x : Value} (h : valid x) :
    ValueMinimum x ↔ 0 ≤ x.year ∧ x.year < 10000 ∧ x.second.den ∣ 1000 := by
  rw [ValueMinimum, milliseconds_iff h.2.2.2.1]

/-- Assured processing of a spelling with its exact seven-field value. -/
abbrev Capability := WfIri → String → Value → Prop

def Full (capable : Capability) : Prop :=
  ∀ t s x, lexical t s = some x → capable t s x

/-- OWL §4.7 refers to forms listed in XSD §5.4. The latter specifies
bounds on values and leaves the choice of spellings implicit. Here
Minimum takes every spelling of each qualifying value. MinimumFor
below makes other choices of representatives explicit. -/
def Minimum (capable : Capability) : Prop :=
  ∀ t s x, lexical t s = some x → ValueMinimum x → capable t s x

structure Forms where
  required : WfIri → String → Prop
  valid : ∀ {t s}, required t s → ∃ x, lexical t s = some x ∧ ValueMinimum x
  covers : ∀ {t x}, space t x → ValueMinimum x →
    ∃ u, required t u ∧ lexical t u = some x

def allSpellings : Forms where
  required t s := ∃ x, lexical t s = some x ∧ ValueMinimum x
  valid h := h
  covers h b := by
    obtain ⟨s, lex⟩ := (lexical_image _ _).mpr h
    exact ⟨s, ⟨_, lex, b⟩, lex⟩

def MinimumFor (forms : Forms) (capable : Capability) : Prop :=
  ∀ t s x, forms.required t s → lexical t s = some x → capable t s x

variable {forms : Forms} {capable : Capability} {t : WfIri} {x : Value}

theorem Full.minimum (h : Full capable) : Minimum capable :=
  fun t s x lex _ => h t s x lex

theorem Minimum.suffices (h : Minimum capable) (forms : Forms) : MinimumFor forms capable := by
  intro t s x req lex
  obtain ⟨y, val, bound⟩ := forms.valid req
  cases Option.some.inj (val.symm.trans lex)
  exact h _ _ _ lex bound

theorem minimum_iff : Minimum capable ↔ MinimumFor allSpellings capable :=
  ⟨fun h => h.suffices _, fun h t s x lex bound => h t s x ⟨_, lex, bound⟩ lex⟩

theorem MinimumFor.representative (h : MinimumFor forms capable)
    (mem : space t x) (bound : ValueMinimum x) :
    ∃ u, lexical t u = some x ∧ capable t u x := by
  obtain ⟨u, req, val⟩ := forms.covers mem bound
  exact ⟨u, val, h _ _ _ req val⟩

/-! ## Fractional spellings -/

/-- Pad the fractional part of a spelling, including an omitted
fractional part. The value and the zone must be preserved. -/
def pad (p : Spelling) (k : Nat) : Spelling :=
  { p with fraction := p.fraction ++ List.replicate k '0' }

private theorem mag_pad (xs : List Char) (k : Nat) :
    Numeric.magnitude (xs ++ List.replicate k '0') = Numeric.magnitude xs * 10^k := by
  change Nat.ofDigitChars 10 (xs ++ List.replicate k '0') 0 =
    Nat.ofDigitChars 10 xs 0 * 10^k
  rw [Nat.ofDigitChars_append, Nat.ofDigitChars_replicate_zero, Nat.mul_comm]

theorem pad_second (p : Spelling) (k : Nat) :
    (pad p k).secondValue = p.secondValue := by
  simp only [Spelling.secondValue, pad, List.length_append, List.length_replicate,
    Nat.pow_add, ← List.cons_append, mag_pad, Int.natCast_mul, ← Rat.mkRat_eq_div]
  rw [Rat.mkRat_mul_right (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 10)))]

theorem pad_value (p : Spelling) (k : Nat) : (pad p k).value = p.value := by
  rw [Spelling.value, Spelling.value, pad_second]
  rfl

theorem pad_legal {p : Spelling} (h : p.legal t) (k : Nat) : (pad p k).legal t := by
  obtain ⟨sh, day, clock, zone⟩ := h
  refine ⟨?_, day, ?_, zone⟩
  · obtain ⟨yr, len, nz, mo, da, hr, mi, se, frac, tz⟩ := sh
    refine ⟨yr, len, nz, mo, da, hr, mi, se, ?_, tz⟩
    intro c hc
    rcases List.mem_append.mp hc with mem | mem
    · exact frac c mem
    · obtain rfl := (List.mem_replicate.mp mem).2
      decide
  · rw [Spelling.clock, pad_second]
    rcases clock with standard | ⟨hr, mi, se, zs⟩
    · exact .inl standard
    · refine .inr ⟨hr, mi, se, ?_⟩
      apply List.all_eq_true.mpr
      intro c hc
      rcases List.mem_append.mp hc with mem | mem
      · exact List.all_eq_true.mp zs c mem
      · obtain rfl := (List.mem_replicate.mp mem).2
        rfl

/-- Every qualifying spelling can be padded, including midnight
written as 24:00:00 followed by a fractional part of zeroes. -/
theorem Minimum.padded (h : Minimum capable) {p : Spelling} (legal : p.legal t)
    (bound : ValueMinimum p.value) (k : Nat) :
    capable t (String.ofList (pad p k).render) p.value :=
  h _ _ _ (lexical_iff.mpr
    ⟨pad p k, pad_legal legal k, String.toList_ofList.symm, pad_value p k⟩) bound

/-- Arbitrarily many written fraction digits are possible for every
required value under the all-spellings reading. -/
theorem Minimum.unbounded_fraction (h : Minimum capable)
    (mem : space t x) (bound : ValueMinimum x) (k : Nat) :
    ∃ p : Spelling, k ≤ p.fraction.length ∧ p.legal t ∧ p.value = x ∧
      capable t (String.ofList p.render) x := by
  obtain ⟨p, hp, rfl⟩ := spelling_of_space mem
  exact ⟨pad p k, by simp [pad], pad_legal hp k, pad_value p k, h.padded hp bound k⟩

/-! ## XSD §5.4 partial processors

Application and implementation limits must be documented. The user or
downstream application must be told when a capacity overrun prevents
assured processing. OWL §4.7's minimum coverage and these XSD reporting
obligations are distinct predicates.
-/

inductive LimitSource where
  | application | implementation

inductive Input where
  | literal (s : String)
  | value (x : Value)

/-- Observations about a processor's actual limits and its behaviour
when handling a literal or value. No particular reporting API is assumed. -/
structure Capacity (Limit : Type) where
  setsLimit : WfIri → LimitSource → Limit → Prop
  documents : WfIri → LimitSource → Limit → Prop
  exceeded : WfIri → Input → Prop
  validityUncertain : WfIri → Input → Prop
  cannotRepresent : WfIri → Input → Prop
  reportsToUser : WfIri → Input → Prop
  reportsDownstream : WfIri → Input → Prop
  treatedAsInvalid : WfIri → Input → Prop
  silentlyChanged : WfIri → Input → Prop

/-- Both uncertainty and inability to represent the value require
notification. Uncertainty due to capacity also rules out rejecting
the input as invalid or silently changing its value. -/
structure Disclosures {Limit : Type} (c : Capacity Limit) : Prop where
  documents : ∀ t : WfIri, Instant t.val → ∀ source lim,
    c.setsLimit t source lim → c.documents t source lim
  reports : ∀ t : WfIri, Instant t.val → ∀ i, c.exceeded t i →
    c.validityUncertain t i ∨ c.cannotRepresent t i →
    c.reportsToUser t i ∨ c.reportsDownstream t i
  preserves : ∀ t : WfIri, Instant t.val → ∀ i, c.exceeded t i → c.validityUncertain t i →
    ¬ c.treatedAsInvalid t i ∧ ¬ c.silentlyChanged t i

#print axioms milliseconds_iff
#print axioms valueMinimum_iff
#print axioms Full.minimum
#print axioms Minimum.suffices
#print axioms minimum_iff
#print axioms MinimumFor.representative
#print axioms pad_value
#print axioms pad_legal
#print axioms Minimum.padded
#print axioms Minimum.unbounded_fraction

end L4Factoidal.OWL.DS.Time.Support

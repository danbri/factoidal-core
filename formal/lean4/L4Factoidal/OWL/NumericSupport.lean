/-
OWL 2 Structural Specification §4.1, second edition, 11 December 2012.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Real_Numbers.2C_Decimal_Numbers.2C_and_Integers
XML Schema Datatypes 1.1 §§5.1, 5.4, 5 April 2012.
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#partial-implementation

First establish the full image of the mathematical lexical mapping.
Requirements on an external processor's capabilities are separate
predicates. They never restrict the value space or change a denotation.
-/
import L4Factoidal.OWL.NumericSemantics

namespace L4Factoidal.OWL.DS.Numeric
open L4Factoidal.RDF Struct.DL.DatatypeVocabulary RealValue

/-- Every value in the §4.1 family admits a literal at its own datatype,
except at owl:real, whose lexical space is empty. -/
theorem lexical_image (dt : WfIri) (v : RealValue) :
    (∃ s q, lexical dt s = some q ∧ v = ofRat q) ↔ dt ≠ realIRI ∧ space dt v := by
  constructor
  · rintro ⟨s, q, h, rfl⟩
    refine ⟨?_, lexical_mem h⟩
    rintro rfl
    rw [real_no_lexical] at h
    contradiction
  · rintro ⟨ne, rfl | ⟨rfl, q, rfl⟩ | ⟨rfl, q, ⟨z, k, rfl⟩, rfl⟩ | ⟨z, hz, rfl⟩⟩
    · exact False.elim (ne rfl)
    · obtain ⟨s, h⟩ := rational_surjective q
      exact ⟨s, q, by simp [lexical, h], rfl⟩
    · obtain ⟨s, h⟩ := decimal_surjective z k
      exact ⟨s, _, by rw [lexical, if_neg (by decide), if_pos rfl, h], rfl⟩
    · obtain ⟨s, h⟩ := integer_surjective z
      have t := inBounds_type hz
      have nr : dt ≠ rationalIRI := by
        rintro rfl
        exact (by decide : ¬ integerType rationalIRI) t
      have nd : dt ≠ xsdDecimal := by
        rintro rfl
        exact (by decide : ¬ integerType xsdDecimal) t
      exact ⟨s, _, by simp [lexical, nr, nd, h, hz], rfl⟩

/-- Transfer the image result to any datatype map that includes
the §4.1 family and agrees on its interpretation. -/
theorem Agrees.image {V : Type} {D : DatatypeMap V} {e : RealValue → V}
    (laws : Agrees D e) {dt : WfIri} (t : RealFamily dt.val) (v : V) :
    (∃ s, D.lexical dt s = some v) ↔ dt ≠ realIRI ∧ D.space dt v := by
  rw [(laws.agreement _ (laws.name t) t).2.1, laws.space_iff t]
  constructor
  · rintro ⟨s, h⟩
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨ne, mem⟩ := (lexical_image dt _).mp ⟨s, q, hq, rfl⟩
    exact ⟨ne, _, mem, rfl⟩
  · rintro ⟨ne, x, mem, rfl⟩
    obtain ⟨s, q, hq, rfl⟩ := (lexical_image dt _).mpr ⟨ne, mem⟩
    exact ⟨s, by simp [fragment, hq]⟩

namespace Support

/-- A capability at (dt, s, q) means assured support for lexical
form s at datatype dt with its exact value q. Full and Minimum describe
coverage. They make no claims about a processor's output on other inputs. -/
abbrev Capability := WfIri → String → Rat → Prop

/-- OWL §4.1 permits support for every form in the lexical spaces. -/
def Full (capable : Capability) : Prop :=
  ∀ dt s q, lexical dt s = some q → capable dt s q

def longIRI : WfIri := ⟨xsd "long", rfl⟩

/-- OWL §4.1 tests the two written components against the xsd:long
value space before reducing the fraction. Arbitrary leading zeroes are
possible. The denominator has no sign and must be positive. -/
def RationalMinimum (s : String) : Prop :=
  ∃ n d z, s.toList = n ++ '/' :: d ∧ IntegerForm n z ∧
    digits d ∧ 0 < magnitude d ∧ inBounds longIRI z ∧ inBounds longIRI (magnitude d)

private theorem grammar_split {n d : List Char} {z : Int} (a : IntegerForm n z) (b : digits d) :
    (n ++ '/' :: d).splitOn '/' = [n, d] := by
  have absent {ds : List Char} (h : digits ds) : '/' ∉ ds :=
    fun mem => (by decide : ¬ '/'.isDigit) (h _ mem)
  have num : '/' ∉ n := by
    obtain ⟨sign, ds, hd, _⟩ := a
    cases sign <;> simp [Sign.chars, absent hd]
  rw [List.splitOn_append_cons_self, List.splitOn_eq_singleton num,
    List.splitOn_eq_singleton (absent b)]
  rfl

theorem rational_minimum_iff {s : String} {n d : List Char} {z : Int}
    (parts : s.toList.splitOn '/' = [n, d]) (num : integer (String.ofList n) = some z) :
    RationalMinimum s ↔ digits d ∧ 0 < magnitude d ∧
      inBounds longIRI z ∧ inBounds longIRI (magnitude d) := by
  have form : IntegerForm n z := by simpa using integer_iff.mp num
  constructor
  · rintro ⟨a, b, w, eq, en, h⟩
    rw [eq, grammar_split en h.1] at parts
    cases parts
    cases en.functional form
    exact h
  · have join := List.intercalate_splitOn (xs := s.toList) '/'
    rw [parts] at join
    exact fun h => ⟨n, d, z, by simpa using join.symm, form, h⟩

theorem RationalMinimum.valid {s : String} (h : RationalMinimum s) :
    ∃ q, lexical rationalIRI s = some q := by
  obtain ⟨n, d, z, parts, num, dd, pos, _⟩ := h
  refine ⟨(z : Rat) / (magnitude d : Rat), ?_⟩
  rw [lexical, if_pos rfl, rational_iff, parts]
  exact RationalForm.fraction d num dd pos

/-- XSD §5.4 gives an existential bound on the absolute value.
Extra leading or trailing zeroes in a literal cannot change it. -/
def DecimalMinimum (q : Rat) : Prop :=
  ∃ z : Int, ∃ k : Nat, z.natAbs < 10^16 ∧ k ≤ 16 ∧
    q = (z : Rat) / ((10^k : Nat) : Rat)

/-- Reduction may decrease both components. These are necessary
bounds on the reduced fraction, insufficient on their own to decide
whether a value is in the XSD minimum. -/
theorem DecimalMinimum.bounds {q : Rat} (h : DecimalMinimum q) :
    q.num.natAbs < 10^16 ∧ q.den ≤ 10^16 := by
  obtain ⟨z, k, hz, hk, eq⟩ := h
  rw [← Rat.mkRat_eq_div] at eq
  obtain ⟨m, hm, num, den⟩ :=
    Rat.mkRat_num_den (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 10) (n := k))) eq.symm
  have pos := Nat.pos_of_ne_zero hm
  rw [num, Int.natAbs_mul, Int.natAbs_natCast] at hz
  refine ⟨Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ pos) hz, ?_⟩
  have le : 10^k ≤ (10 : Nat)^16 := Nat.pow_le_pow_right (by decide) hk
  rw [den] at le
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ pos) le

theorem decimal_minimum_int (z : Int) : DecimalMinimum (z : Rat) ↔ z.natAbs < 10^16 := by
  constructor
  · exact fun h => h.bounds.1
  · intro hz
    refine ⟨z, 0, hz, by decide, ?_⟩
    change (z : Rat) = _ / 1
    rw [Rat.div_def, Rat.inv_eq_of_mul_eq_one (Rat.mul_one 1), Rat.mul_one]

def XsdType (dt : WfIri) : Prop := dt = xsdDecimal ∨ integerType dt

theorem XsdType.not_real {dt : WfIri} (h : XsdType dt) : dt ≠ realIRI := by
  rintro rfl
  exact (by decide : ¬ (realIRI = xsdDecimal ∨ integerType realIRI)) h

theorem XsdType.not_rational {dt : WfIri} (h : XsdType dt) : dt ≠ rationalIRI := by
  rintro rfl
  exact (by decide : ¬ (rationalIRI = xsdDecimal ∨ integerType rationalIRI)) h

/-- OWL §4.1 refers to lexical forms listed in XSD §5.4. The cited
clause lists decimal *values* without specifying any spellings. For each
XSD datatype in §4.1 we intersect that value requirement with its value
space. The choice of lexical representatives is an explicit parameter
to the formalisation, separate from an implementation's capabilities.
At least one form must represent each such value. Extra support is
always permitted. -/
structure XsdForms where
  required : WfIri → String → Prop
  valid : ∀ {dt s}, required dt s → XsdType dt ∧
    ∃ q, lexical dt s = some q ∧ DecimalMinimum q
  covers : ∀ {dt q}, XsdType dt → space dt (ofRat q) → DecimalMinimum q →
    ∃ s, required dt s ∧ lexical dt s = some q

/-- A value-based reading that requires every spelling of each value
in the XSD minimum. §5.4 does not itself select this convention. -/
def allSpellings : XsdForms where
  required dt s := XsdType dt ∧ ∃ q, lexical dt s = some q ∧ DecimalMinimum q
  valid := fun h => h
  covers := by
    intro dt q t mem bound
    obtain ⟨s, p, h, eq⟩ := (lexical_image dt _).mpr ⟨t.not_real, mem⟩
    have same := ofRat_eq.mp eq
    subst p
    exact ⟨s, ⟨t, q, h, bound⟩, h⟩

def Required (forms : XsdForms) (dt : WfIri) (s : String) : Prop :=
  (dt = rationalIRI ∧ RationalMinimum s) ∨ forms.required dt s

def Minimum (forms : XsdForms) (capable : Capability) : Prop :=
  ∀ dt s q, Required forms dt s → lexical dt s = some q → capable dt s q

variable {forms : XsdForms} {capable : Capability} {dt : WfIri} {s : String} {q : Rat}

theorem Required.valid (h : Required forms dt s) : ∃ q, lexical dt s = some q := by
  rcases h with ⟨rfl, h⟩ | h
  · exact h.valid
  · obtain ⟨_, q, h, _⟩ := forms.valid h
    exact ⟨q, h⟩

theorem required_rational (forms : XsdForms) (s : String) :
    Required forms rationalIRI s ↔ RationalMinimum s := by
  refine ⟨?_, fun h => .inl ⟨rfl, h⟩⟩
  rintro (⟨_, h⟩ | x)
  · exact h
  · exact False.elim ((forms.valid x).1.not_rational rfl)

theorem required_xsd (forms : XsdForms) (s : String) (t : XsdType dt) :
    Required forms dt s ↔ forms.required dt s :=
  ⟨fun h => h.elim (fun r => False.elim (t.not_rational r.1)) id, Or.inr⟩

theorem Full.minimum (h : Full capable) (forms : XsdForms) : Minimum forms capable :=
  fun dt s q _ => h dt s q

theorem Minimum.xsd (h : Minimum forms capable) (t : XsdType dt)
    (mem : space dt (ofRat q)) (bound : DecimalMinimum q) :
    ∃ s, lexical dt s = some q ∧ capable dt s q := by
  obtain ⟨s, hreq, hlex⟩ := forms.covers t mem bound
  exact ⟨s, hlex, h _ _ _ (.inr hreq) hlex⟩

theorem Minimum.rational (h : Minimum forms capable) (r : RationalMinimum s) :
    ∃ q, lexical rationalIRI s = some q ∧ capable rationalIRI s q := by
  obtain ⟨q, hq⟩ := r.valid
  exact ⟨q, hq, h _ _ _ (.inl ⟨rfl, r⟩) hq⟩

theorem allSpellings_suffices (h : Minimum allSpellings capable) (forms : XsdForms) :
    Minimum forms capable := by
  intro dt s q req lex
  rcases req with r | x
  · exact h dt s q (.inl r) lex
  · exact h dt s q (.inr (forms.valid x)) lex

/-! ## XSD §5.4 limits and disclosures

These are conditions on a partial XSD processor. §5.1 leaves host
language conformance to the host. In particular the OWL lexical
support predicate above is independent of the form of any diagnostic.
-/

/-- The application or the implementation may set a size limit. -/
inductive LimitSource where
  | application | implementation

inductive Input where
  | literal (s : String)
  | value (q : Rat)

/-- External observations. The parameter represents actual size
limits, without assuming a particular machine width or resource unit.
A report means an indication that correct processing is unassured. -/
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

/-- §5.4 imposes two different conditions. Both uncertainty and
inability to represent a value require notification. The prohibition
on declaring invalidity or silently substituting a value is stated
for uncertain validity due to capacity. -/
structure Disclosures {Limit : Type} (c : Capacity Limit) : Prop where
  documents : ∀ dt, XsdType dt → ∀ source lim,
    c.setsLimit dt source lim → c.documents dt source lim
  reports : ∀ dt, XsdType dt → ∀ x, c.exceeded dt x →
    c.validityUncertain dt x ∨ c.cannotRepresent dt x →
    c.reportsToUser dt x ∨ c.reportsDownstream dt x
  preserves : ∀ dt, XsdType dt → ∀ x, c.exceeded dt x → c.validityUncertain dt x →
    ¬ c.treatedAsInvalid dt x ∧ ¬ c.silentlyChanged dt x

end Support

#print axioms lexical_image
#print axioms Agrees.image
#print axioms Support.rational_minimum_iff
#print axioms Support.RationalMinimum.valid
#print axioms Support.DecimalMinimum.bounds
#print axioms Support.decimal_minimum_int
#print axioms Support.required_rational
#print axioms Support.required_xsd
#print axioms Support.Required.valid
#print axioms Support.Full.minimum
#print axioms Support.Minimum.xsd
#print axioms Support.Minimum.rational
#print axioms Support.allSpellings_suffices

end L4Factoidal.OWL.DS.Numeric

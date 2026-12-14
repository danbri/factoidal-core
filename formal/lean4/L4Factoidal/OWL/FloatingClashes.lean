/-
Sufficient floating-point clashes for OWL 2 Direct Semantics.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Floating-Point_Numbers
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Structural Specification §4.2 distinguishes identity of data values
from the comparisons used in facets. For every required finite choice
we look for a reason to exclude each alternative. Unrecognised literals
and exhausted reader budgets supply no evidence of identity or difference.
-/
import L4Factoidal.OWL.NumericClashes
import L4Factoidal.OWL.FloatingCode
import L4Factoidal.OWL.FloatingSemantics

namespace L4Factoidal.OWL.FloatingClashes
open L4Factoidal.RDF Struct Struct.DL.DatatypeVocabulary

/-- A rational belongs to the real family. A floating value carries
its own format and retains the distinction between the two zeros. -/
private inductive Key where
  | number (q : Rat)
  | floating (f : DS.Floating.Format) (x : DS.Floating.Value)
  deriving DecidableEq

private def key (l : WfLiteral) : Option Key :=
  match DS.Floating.readCode l with
  | some (f, x) => some (.floating f x)
  | none => (DS.Numeric.readCode l).map .number

private def compareValues (same : Bool) (l m : WfLiteral) : Bool :=
  (key l).any fun a => (key m).any fun b => decide (a = b) == same

private def rejects (l : WfLiteral) : DataRange → Bool
  | .oneOf ls => ls.all (compareValues false l)
  | .complement (.oneOf ls) => ls.any (compareValues true l)
  | .datatype t => decide (RealFamily t.val) && (DS.Floating.readCode l).isSome
  | _ => false

private def impossible (n : Nat) (rs : List DataRange) : Bool :=
  decide (0 < n) && rs.any fun
    | .oneOf ls => ls.all fun l => rs.any (rejects l)
    | _ => false

/-- An affirmative result proves inconsistency for maps with the
specified floating-point and real-family laws. -/
def check (xs : List Axiom) : Bool := NumericClashes.checkWhere impossible xs

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {e : DS.Floating.Format → DS.Floating.Value → V} {r : DS.Numeric.RealValue → V}
    {I : DS.Interpretation v Obj Data}

private def decodes (l : WfLiteral) : Key → Prop
  | .number q => DS.Numeric.code l = some q
  | .floating f x => DS.Floating.code l = some (f, x)

private theorem key_sound {l : WfLiteral} {k : Key} (h : key l = some k) : decodes l k := by
  unfold key at h
  split at h
  · cases h
    exact DS.Floating.readCode_sound (by assumption)
  · obtain ⟨_, code, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [DS.Numeric.readCode_eq] at code
    exact code

private theorem inReal (laws : DS.Floating.Agrees D e r) {l : WfLiteral} {q : Rat}
    (h : DS.Numeric.code l = some q) : I.datatype DS.Numeric.realIRI (I.literal l) := by
  rw [laws.real.literal I h]
  exact (laws.real.datatype_iff I (by decide) _).mpr (DS.Numeric.space_real _)

/-- The integer and decimal spaces are also contained in owl:real. -/
private theorem subsetReal (laws : DS.Floating.Agrees D e r) {dt : WfIri} {y : Data}
    (family : RealFamily dt.val) (hy : I.datatype dt y) :
    I.datatype DS.Numeric.realIRI y := by
  obtain ⟨v, hv, rfl⟩ := (I.agrees dt (laws.real.name family) _).mp hy
  obtain ⟨x, _, rfl⟩ := (laws.real.space_iff family v).mp hv
  exact (laws.real.datatype_iff I (by decide) x).mpr (DS.Numeric.space_real x)

private theorem identity_iff (laws : DS.Floating.Agrees D e r) {l m : WfLiteral}
    {a b : Key} (ha : decodes l a) (hb : decodes m b) :
    I.literal l = I.literal m ↔ a = b := by
  cases a <;> cases b <;> simp only [decodes] at ha hb
  · rw [Key.number.injEq]
    exact laws.real.same_value I ha hb
  · constructor
    · intro eq
      exact False.elim (laws.outside_real I hb (eq ▸ inReal laws ha))
    · intro bad
      contradiction
  · constructor
    · intro eq
      exact False.elim (laws.outside_real I ha (eq.symm ▸ inReal laws hb))
    · intro bad
      contradiction
  · rw [Key.floating.injEq]
    exact laws.same_value I ha hb

private theorem compare_sound (laws : DS.Floating.Agrees D e r) {l m : WfLiteral}
    {same : Bool} (h : compareValues same l m = true) :
    I.literal l = I.literal m ↔ same = true := by
  simp only [compareValues, Option.any_eq_true, beq_iff_eq] at h
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  rw [decide_eq_true_eq]
  exact identity_iff laws (key_sound ha) (key_sound hb)

private theorem rejects_sound (laws : DS.Floating.Agrees D e r) {l : WfLiteral}
    {dr : DataRange} (h : rejects l dr = true) : ¬ I.range dr (I.literal l) := by
  unfold rejects at h
  split at h
  · rw [DS.Interpretation.range]
    rintro ⟨m, hm, eq⟩
    have bad := (compare_sound (I := I) laws (List.all_eq_true.mp h m hm)).mp eq.symm
    contradiction
  · rw [DS.Interpretation.range, DS.Interpretation.range]
    obtain ⟨m, hm, same⟩ := List.any_eq_true.mp h
    exact fun neg => neg ⟨m, hm, ((compare_sound (I := I) laws same).mpr rfl).symm⟩
  · obtain ⟨family, ok⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨⟨f, x⟩, code⟩ := Option.isSome_iff_exists.mp ok
    rw [DS.Interpretation.range]
    exact fun hy => laws.outside_real I (DS.Floating.readCode_sound code)
      (subsetReal laws (of_decide_eq_true family) hy)
  · contradiction

private theorem impossible_sound (laws : DS.Floating.Agrees D e r)
    {n : Nat} {rs : List DataRange} {P : Data → Prop} (many : Direct.AtLeast n P)
    (valid : ∀ y, P y → ∀ dr ∈ rs, I.range dr y) (h : impossible n rs = true) : False := by
  obtain ⟨pos, step⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨dr, hdr, all⟩ := List.any_eq_true.mp step
  obtain ⟨f, _, witnesses⟩ := many
  have member := valid _ (witnesses ⟨0, of_decide_eq_true pos⟩)
  split at all
  · have choice := member _ hdr
    rw [DS.Interpretation.range] at choice
    obtain ⟨l, hl, eq⟩ := choice
    obtain ⟨other, ho, bad⟩ := List.any_eq_true.mp (List.all_eq_true.mp all l hl)
    exact rejects_sound (I := I) laws bad (eq.symm ▸ member other ho)
  · contradiction

theorem sound (v : DS.Vocabulary D)
    {e : DS.Floating.Format → DS.Floating.Value → V} {r : DS.Numeric.RealValue → V}
    (laws : DS.Floating.Agrees D e r) {xs : List Axiom} (h : check xs = true) :
    ¬ DS.Satisfiable v (fun a => a ∈ xs) :=
  NumericClashes.soundWhere v (reject := impossible) (impossible_sound laws) h

#print axioms sound

namespace Tests
private def p : WfIri := ⟨"urn:p", rfl⟩
private def q : WfIri := ⟨"urn:q", rfl⟩
private def a : Individual := .named ⟨"urn:a", rfl⟩
private def b : Individual := .named ⟨"urn:b", rfl⟩
private def c : ClassExpr := .cls ⟨"urn:C", rfl⟩
private def single (s : String) : WfLiteral :=
  ⟨⟨s, DS.Floating.Format.single.iri, none, none⟩, rfl⟩
private def double (s : String) : WfLiteral :=
  ⟨⟨s, DS.Floating.Format.double.iri, none, none⟩, rfl⟩
private def integer (s : String) : WfLiteral := ⟨⟨s, xsdInteger, none, none⟩, rfl⟩
private def zero : WfLiteral :=
  ⟨⟨"0", ⟨"http://www.w3.org/2001/XMLSchema#unsignedInt", rfl⟩, none, none⟩, rfl⟩
private def edge := Axiom.dataPropertyAssertion [] p a
private def negative := Axiom.negativeDataPropertyAssertion []
private def func := Axiom.functionalDataProperty [] p
private def sub := Axiom.subClassOf [] c
private def real := sub (.dataAllValuesFrom [p] (.datatype DS.Numeric.realIRI))
private def choice (ls : List WfLiteral) := sub (.dataSomeValuesFrom [p] (.oneOf ls))
private def member := Axiom.classAssertion [] c a

-- One alternative lies outside the required datatype. A negative
-- assertion rules out the other by its exact integer value.
private def two := choice [single "-INF", integer "-0"]
#guard check [real, two, member, negative p a zero]
#guard !check [real, two, member]
#guard !check [two, member, negative p a zero]
#guard !check [real, two, negative p a zero]
#guard !check [real, two, member, negative p b zero]
#guard !check [real, two, member, negative q a zero]
#guard !check [real, two, member, negative p a (integer "1")]
#guard check [real, choice [single "+0.0", double "INF"], member]
#guard !check [real, choice [single "INF", Literal.string "unknown"], member]
#guard !check [real, choice [single "invalid"], member]
#guard !check [real, choice [single "1E999999"], member]
#guard check [.dataPropertyRange [] p (.datatype xsdInteger), edge (single "17")]
#guard !check [.dataPropertyRange [] p (.datatype xsdInteger), edge (integer "17")]

-- Identity determines cardinality and functional-property clashes.
private def plus := edge (single "+0.0")
private def minus := edge (single "-0.0")
#guard check [func, plus, minus]
#guard !check [plus, minus]
#guard !check [func, plus, edge (single "0")]
#guard !check [func, minus, edge (single "-0")]
#guard !check [func, edge (single "NaN"), edge (single "NaN")]
#guard check [func, plus, edge (double "+0.0")]
#guard check [func, plus, edge (integer "0")]
#guard !check [func, plus, .dataPropertyAssertion [] p b (single "-0.0")]
#guard !check [plus, negative p a (single "-0.0")]
#guard check [plus, negative p a (single "0")]
#guard check [minus, negative p a (single "-0")]
end Tests

end L4Factoidal.OWL.FloatingClashes

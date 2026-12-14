/-
One-object consistency witness for OWL 2 Direct Semantics Tables 3, 7
and 10. Each ordinary data property has precisely its asserted values.
An integer range or its complement must hold of every such value.

This client consumes a standardised-apart axiom closure. It makes no
claim about structural validity, and failure is inconclusive.
-/
import L4Factoidal.OWL.NumericCode
import L4Factoidal.OWL.PrimitiveSpaces

namespace L4Factoidal.OWL.PrimitiveWitness
open L4Factoidal.RDF Struct DS DS.Numeric DS.Primitive

private def text (l : WfLiteral) : Bool :=
  decide ((literalTerm l).1 = xsdString ∧ l.val.direction = none ∧
    Strings.Text (literalTerm l).2)

private def boolean (l : WfLiteral) : Bool :=
  decide ((literalTerm l).1 = xsdBoolean ∧ l.val.direction = none) &&
    (BooleanSemantics.lexical (literalTerm l).2).isSome

/-- Unknown literals cannot witness non-membership. A rational with an
integral value has its numerator as that integer in reduced form. -/
private def classify (t : WfIri) (l : WfLiteral) : Option Bool :=
  if text l || boolean l then some false
  else (readCode l).map fun q => decide (q = (q.num : Rat) ∧ inBounds t q.num)

private def meets (l : WfLiteral) : DataRange → Bool
  | .datatype t => decide (integerType t) && classify t l == some true
  | .complement (.datatype t) => decide (integerType t) && classify t l == some false
  | _ => false

variable {V : Type} {D : DatatypeMap V} (v : Vocabulary D) (laws : Disjoint D)

section
variable {v : Vocabulary D} {Obj Data : Type} (I : Interpretation v Obj Data)

include laws

private theorem classify_ok {t : WfIri} {l : WfLiteral} {b : Bool}
    (ht : integerType t) (h : classify t l = some b) :
    I.datatype t (I.literal l) ↔ b = true := by
  unfold classify at h
  split at h
  · next other =>
    cases h
    have k : kind t = some .number := by
      have family := (realFamily_iff t).mpr (.inr (.inr (.inr ht)))
      simp [kind, family]
    simp only [Bool.false_eq_true, iff_false]
    rcases Bool.or_eq_true_iff.mp other with txt | bool
    · obtain ⟨dt, dir, chars⟩ := of_decide_eq_true txt
      exact laws.disjoint I (t := xsdString) (a := .text) (by decide) k (by decide) _
        (laws.string I dt dir chars)
    · obtain ⟨type, valid⟩ := Bool.and_eq_true_iff.mp bool
      obtain ⟨dt, dir⟩ := of_decide_eq_true type
      obtain ⟨_, val⟩ := Option.isSome_iff_exists.mp valid
      exact laws.disjoint I (t := xsdBoolean) (a := .boolean) (by decide) k (by decide) _
        (laws.boolean I dt dir val)
  · obtain ⟨q, val, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [readCode_eq] at val
    obtain ⟨e, num⟩ := laws.numbers
    have family := (realFamily_iff t).mpr (.inr (.inr (.inr ht)))
    rw [num.literal I val, num.datatype_iff I family, space_integer ht, decide_eq_true_eq]
    constructor
    · rintro ⟨z, hz, eq⟩
      rw [RealValue.ofRat_eq.mp eq, Rat.num_intCast]
      exact ⟨rfl, hz⟩
    · exact fun hq => ⟨_, hq.2, congrArg RealValue.ofRat hq.1⟩

private theorem meets_ok {l : WfLiteral} {r : DataRange} (h : meets l r = true) :
    I.range r (I.literal l) := by
  unfold meets at h
  split at h
  · obtain ⟨ht, yes⟩ := Bool.and_eq_true_iff.mp h
    rw [Interpretation.range]
    exact (classify_ok laws I (of_decide_eq_true ht) (eq_of_beq yes)).mpr rfl
  · obtain ⟨ht, no⟩ := Bool.and_eq_true_iff.mp h
    rw [Interpretation.range, Interpretation.range]
    exact fun mem => Bool.false_ne_true
      ((classify_ok laws I (of_decide_eq_true ht) (eq_of_beq no)).mp mem)
  · contradiction

end

private def ordinary (p : WfIri) : Bool := p != topData && p != bottomData

private def forProperty (p : WfIri) (r : DataRange) : Axiom → Bool
  | .dataPropertyAssertion _ q _ l => p != q || meets l r
  | _ => true

private def accepts (xs : List Axiom) : Axiom → Bool
  | .declaration .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => true
  | .dataPropertyAssertion _ p _ l =>
    ordinary p && (text l || boolean l || (readCode l).isSome)
  | .dataPropertyRange _ p r => ordinary p && xs.all (forProperty p r)
  | _ => false

def check (xs : List Axiom) : Bool := xs.all (accepts xs)

private def model (xs : List Axiom) : Interpretation v Unit (Option V) where
  objNonempty := ⟨()⟩
  defaultData := none
  embed := some
  injective _ _ := Option.some.inj
  cls c _ := c = thing
  obj p _ _ := p = topObject
  dp p _ y := p = topData ∨ (ordinary p = true ∧
    ∃ anns i l, Axiom.dataPropertyAssertion anns p i l ∈ xs ∧ D.value l = y)
  named _ := ()
  anonymous _ := ()
  datatype t w := t = rdfsLiteral ∨ ∃ a, D.space t a ∧ some a = w
  isNamed _ := True
  thing _ := rfl
  nothing _ := by decide
  topObject _ _ := rfl
  bottomObject _ _ := by decide
  topData _ _ := .inl rfl
  bottomData _ _ := by simp [ordinary]; decide
  literalTop _ := .inl rfl
  agrees t ht _ := or_iff_right (fun eq => D.excludesLiteral (eq ▸ ht))
  named_mem _ _ := trivial

private theorem literal (xs : List Axiom) (l : WfLiteral) :
    (model v xs).literal l = D.value l := by
  unfold Interpretation.literal
  cases D.value l <;> rfl

include laws

private theorem accepted {xs : List Axiom} {a : Axiom} (ha : a ∈ xs)
    (h : accepts xs a = true) : (model v xs).holds a := by
  cases a <;> simp only [accepts, Bool.and_eq_true] at h <;> try contradiction
  all_goals rw [Interpretation.holds]
  case dataPropertyAssertion => exact .inr ⟨h.1, _, _, _, ha, (literal v _ _).symm⟩
  case dataPropertyRange =>
    rintro _ _ (top | ⟨_, anns, i, l, mem, rfl⟩)
    · exact False.elim ((bne_iff_ne.mp (Bool.and_eq_true_iff.mp h.1).1) top)
    · rw [← literal v xs l]
      apply meets_ok laws
      simpa [forProperty] using List.all_eq_true.mp h.2 _ mem
  all_goals trivial

theorem sound {xs : List Axiom} (h : check xs = true) :
    DS.Satisfiable v (fun a => a ∈ xs) :=
  ⟨_, _, model v xs, (model v xs).satisfies_model
    (fun a ha => accepted v laws ha (List.all_eq_true.mp h a ha))⟩

#print axioms sound

section Controls
open Struct.DL.DatatypeVocabulary

private def prop : WfIri := ⟨"urn:prop", rfl⟩
private def other : WfIri := ⟨"urn:other", rfl⟩
private def pos : WfIri := ⟨xsd "positiveInteger", rfl⟩
private def neg : WfIri := ⟨xsd "negativeInteger", rfl⟩
private def a := Individual.named ⟨"urn:a", rfl⟩
private def b := Individual.anon "b"
private def excludes (t : WfIri) := Axiom.dataPropertyRange [] prop (.complement (.datatype t))
private def value (l : WfLiteral) := Axiom.dataPropertyAssertion [] prop a l
private def minus : WfLiteral := ⟨⟨"-5", neg, none, none⟩, rfl⟩
private def zero : WfLiteral := ⟨⟨"-0", xsdInteger, none, none⟩, rfl⟩
private def stringVal : WfLiteral := ⟨⟨"2", xsdString, none, none⟩, rfl⟩
private def boolVal : WfLiteral := ⟨⟨"1", xsdBoolean, none, none⟩, rfl⟩
private def two : WfLiteral := ⟨⟨"4/2", rationalIRI, none, none⟩, rfl⟩
private def half : WfLiteral := ⟨⟨"0.5", xsdDecimal, none, none⟩, rfl⟩
private def invalid : WfLiteral := ⟨⟨"-1", pos, none, none⟩, rfl⟩

#guard check [excludes pos, value minus, value stringVal, value zero, value boolVal]
#guard check [excludes xsdInteger, value half, value stringVal]
#guard !check [excludes pos, value stringVal, value two]
#guard !check [excludes neg, value minus]
#guard !check [excludes pos, value invalid]
#guard !check [excludes xsdInteger, value zero]
#guard check [.dataPropertyRange [] prop (.datatype pos), value two]
#guard !check [.dataPropertyRange [] prop (.datatype pos), value half]
#guard !check [.dataPropertyRange [] prop (.datatype pos), value stringVal]
#guard check [excludes pos, .dataPropertyAssertion [] other b two]
#guard !check [excludes pos, .dataPropertyAssertion [] prop b two]
#guard !check [.dataPropertyAssertion [] bottomData a two]
#guard !check [.dataPropertyRange [] topData (.complement (.datatype pos))]
#guard check [excludes pos, .dataPropertyRange [] prop (.datatype pos)]
#guard !check [excludes pos, .dataPropertyRange [] prop (.datatype pos), value two]

end Controls
end L4Factoidal.OWL.PrimitiveWitness

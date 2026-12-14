/-
Sufficient clashes by disjoint datatype families. OWL 2 Direct Semantics
Tables 3, 4, 5, 7 and 10 and XML Schema Datatypes 1.1 §2.2.3.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#order

The search consumes resolved axiom closures and requires an explicit
law about the datatype map. Equality of spellings across primitive
types is insufficient to infer equality of values.
-/
import L4Factoidal.OWL.NumericClashes
import L4Factoidal.OWL.NumericCode
import L4Factoidal.OWL.PrimitiveSpaces

namespace L4Factoidal.OWL.PrimitiveClashes
open L4Factoidal.RDF Struct DS.Primitive

/-- An untagged Functional Syntax abbreviation expands to text with
a final @. Check that suffix explicitly before using a plain string. -/
private def bare (l : WfLiteral) : Bool :=
  let text := String.ofList (DS.literalTerm l).2.toList.dropLast
  decide ((DS.literalTerm l).1 = DS.rdfPlainLiteral ∧ l.val.direction = none ∧
    (DS.literalTerm l).2 = text ++ "@" ∧ DS.Strings.Text text)

private def supported (l : WfLiteral) : Bool :=
  bare l || decide ((DS.literalTerm l).1 = xsdString ∧ l.val.direction = none ∧
    DS.Strings.Text (DS.literalTerm l).2) ||
    (DS.Numeric.readCode l).isSome ||
    (decide ((DS.literalTerm l).1 = xsdBoolean ∧ l.val.direction = none) &&
      (BooleanSemantics.lexical (DS.literalTerm l).2).isSome)

/-- Overapproximate a range by a union of datatype spaces. If a
literal cannot be classified, ignore the entire enumeration. -/
private def cover : DataRange → Option (List WfIri)
  | .datatype dt | .restriction dt _ => some [dt]
  | .oneOf ls =>
    if ls.all supported then some (ls.map fun l => (DS.literalTerm l).1) else none
  | _ => none

private def apart (t u : WfIri) : Bool :=
  (kind t).any fun a => (kind u).any fun b => decide (a ≠ b)

/-- Two disjoint covers contradict a positive lower bound. Restrictions
on all values alone do not imply the existence of a filler. -/
private def conflict (n : Nat) (rs : List DataRange) : Bool :=
  let cs := rs.filterMap cover
  decide (0 < n) && cs.any fun ts => cs.any fun us =>
    ts.all fun t => us.all (apart t)

def check (xs : List Axiom) : Bool := NumericClashes.checkWhere conflict xs

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {I : DS.Interpretation v Obj Data}

private theorem bare_sound (laws : DS.Primitive.Disjoint D) {l : WfLiteral}
    (h : bare l = true) : I.datatype (DS.literalTerm l).1 (I.literal l) := by
  obtain ⟨dt, dir, form, text⟩ := of_decide_eq_true h
  obtain ⟨strings⟩ := laws.strings
  have val := strings.value_plain text
  let s := String.ofList (DS.literalTerm l).2.toList.dropLast
  have same : D.value l = D.value (DS.Strings.plain s) := by
    rw [DS.DatatypeMap.value, if_pos dir, dt, form]
    rfl
  have ok := same.trans val
  have mem := DS.DatatypeMap.value_mem ok
  exact (I.agrees _ (D.space_name mem) _).mpr ⟨_, mem, (I.literal_of_value ok).symm⟩

private theorem supported_sound (laws : DS.Primitive.Disjoint D) {l : WfLiteral}
    (h : supported l = true) : I.datatype (DS.literalTerm l).1 (I.literal l) := by
  rcases Bool.or_eq_true_iff.mp h with other | boolean
  · rcases Bool.or_eq_true_iff.mp other with text | number
    · rcases Bool.or_eq_true_iff.mp text with plain | text
      · exact bare_sound laws plain
      obtain ⟨dt, dir, chars⟩ := of_decide_eq_true text
      rw [dt]
      exact laws.string I dt dir chars
    · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp number
      rw [DS.Numeric.readCode_eq] at hq
      exact laws.numeric I hq
  · obtain ⟨type, valid⟩ := Bool.and_eq_true_iff.mp boolean
    obtain ⟨dt, dir⟩ := of_decide_eq_true type
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp valid
    rw [dt]
    exact laws.boolean I dt dir hb

private theorem cover_sound (laws : DS.Primitive.Disjoint D) {r : DataRange}
    {ts : List WfIri} {y : Data} (h : cover r = some ts) (hy : I.range r y) :
    ∃ t ∈ ts, I.datatype t y := by
  unfold cover at h
  split at h
  · cases h
    rw [DS.Interpretation.range] at hy
    exact ⟨_, List.mem_singleton_self _, hy⟩
  · cases h
    rw [DS.Interpretation.range] at hy
    exact ⟨_, List.mem_singleton_self _, hy.1⟩
  · split at h <;> cases h
    rename_i all
    rw [DS.Interpretation.range] at hy
    obtain ⟨l, hl, rfl⟩ := hy
    exact ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, supported_sound laws (List.all_eq_true.mp all l hl)⟩
  · contradiction

private theorem impossible (laws : DS.Primitive.Disjoint D) {n : Nat} {rs : List DataRange}
    {P : Data → Prop} (many : Direct.AtLeast n P)
    (valid : ∀ y, P y → ∀ r ∈ rs, I.range r y)
    (h : conflict n rs = true) : False := by
  obtain ⟨pos, step⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨f, _, holds⟩ := many
  have atPoint := valid _ (holds ⟨0, of_decide_eq_true pos⟩)
  obtain ⟨ts, ht, step⟩ := List.any_eq_true.mp step
  obtain ⟨us, hu, all⟩ := List.any_eq_true.mp step
  obtain ⟨r, hr, rt⟩ := List.mem_filterMap.mp ht
  obtain ⟨s, hs, su⟩ := List.mem_filterMap.mp hu
  obtain ⟨t, mt, ty⟩ := cover_sound laws rt (atPoint r hr)
  obtain ⟨u, mu, uy⟩ := cover_sound laws su (atPoint s hs)
  have diff := List.all_eq_true.mp (List.all_eq_true.mp all t mt) u mu
  simp only [apart, Option.any_eq_true, decide_eq_true_eq] at diff
  obtain ⟨a, ha, b, hb, ne⟩ := diff
  exact laws.disjoint I ha hb ne _ ty uy

theorem sound (v : DS.Vocabulary D) (laws : DS.Primitive.Disjoint D)
    {xs : List Axiom} (h : check xs = true) : ¬ DS.Satisfiable v (fun a => a ∈ xs) :=
  NumericClashes.soundWhere v (reject := conflict) (impossible laws) h

#print axioms sound

namespace Tests
private def p : WfIri := ⟨"urn:p", rfl⟩
private def q : WfIri := ⟨"urn:q", rfl⟩
private def a : Individual := .named ⟨"urn:a", rfl⟩
private def b : Individual := .named ⟨"urn:b", rfl⟩
private def c : ClassExpr := .cls ⟨"urn:C", rfl⟩
private def fact := Axiom.classAssertion []
private def sub := Axiom.subClassOf [] c
private def integer := DataRange.datatype xsdInteger
private def string := DataRange.datatype xsdString
private def boolean := DataRange.datatype xsdBoolean
private def one : WfLiteral := ⟨⟨"1", xsdInteger, none, none⟩, rfl⟩
private def dec : WfLiteral := ⟨⟨"1.0", xsdDecimal, none, none⟩, rfl⟩
private def yes : WfLiteral := ⟨⟨"1", xsdBoolean, none, none⟩, rfl⟩
private def malformed : WfLiteral := ⟨⟨"yes", xsdBoolean, none, none⟩, rfl⟩
private def unknown : WfLiteral := ⟨⟨"1", ⟨"urn:unknown", rfl⟩, none, none⟩, rfl⟩
private def text := Literal.string "1"
private def value (l : WfLiteral) := fact (.dataHasValue p l) a
private def requiresRange (r : DataRange) := sub (.dataSomeValuesFrom [p] r)
private def permits (r : DataRange) := sub (.dataAllValuesFrom [p] r)
private def range := Axiom.dataPropertyRange [] p
private def func := Axiom.functionalDataProperty [] p

#guard check [range integer, value (Literal.string "aString")]
#guard check [range integer, value (DS.Strings.plain "a@b")]
#guard check [permits string, requiresRange integer, fact c a]
#guard !check [permits string, requiresRange integer]
#guard !check [permits string, permits integer, fact c a]
#guard !check [permits string, fact (.dataMinCard 0 p (some integer)) a, fact c a]
#guard !check [permits string, requiresRange string, fact c a]
#guard check [range boolean, fact (.dataSomeValuesFrom [p] (.oneOf [one, text])) a]
#guard !check [range boolean, fact (.dataSomeValuesFrom [p] (.oneOf [one, yes])) a]
#guard !check [range boolean, fact (.dataSomeValuesFrom [p] (.oneOf [one, unknown])) a]
#guard !check [range integer, value malformed]
#guard !check [range integer, value dec]
#guard !check [range string, value (DS.Strings.plain "1")]

-- The same spelling in three distinct primitive spaces. Without
-- functionality the assertions can simply add different values.
#guard check [func, value one, value yes]
#guard check [func, value text, value yes]
#guard check [func, value one, value text]
#guard !check [func, value one, value dec]
#guard !check [value one, value text, value yes]
#guard !check [func, value one, .dataPropertyAssertion [] p b yes]
#guard !check [func, value one, .dataPropertyAssertion [] q a yes]
end Tests

end L4Factoidal.OWL.PrimitiveClashes

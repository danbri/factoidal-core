/-
A joint witness to the three datatype contracts, OWL 2 §§4.1, 4.3
and 4.4. The disjoint sum enforces identity across these families.
Within the text family xsd:string values are also plain literals.
For xsd:string, the pattern facet covers exactly the forms in the
PatternForm fragment. Other string facets remain outside this map.
-/
import L4Factoidal.OWL.PrimitiveSpaces
import L4Factoidal.OWL.PatternSemantics

namespace L4Factoidal.OWL.DS.Primitive
open L4Factoidal.RDF Struct.DL.DatatypeVocabulary

abbrev Value := Numeric.RealValue ⊕ (Strings.Value ⊕ Bool)
def number (x : Numeric.RealValue) : Value := .inl x
def text (x : Strings.Value) : Value := .inr (.inl x)
def boolean (x : Bool) : Value := .inr (.inr x)

private def family : Value → Kind
  | .inl _ => .number
  | .inr (.inl _) => .text
  | .inr (.inr _) => .boolean

theorem kind_number {dt : WfIri} (h : RealFamily dt.val) : kind dt = some .number := by
  rw [kind, if_pos h]

theorem kind_text {dt : WfIri} (h : dt = xsdString ∨ dt = rdfPlainLiteral) :
    kind dt = some .text := by
  rcases h with rfl | rfl <;> decide

private noncomputable abbrev numbers := Numeric.fragment number
private abbrev booleans := BooleanSemantics.fragment boolean

variable (T : Strings.Tags)

private def space (dt : WfIri) (v : Value) : Prop :=
  match kind dt with
  | some .number => numbers.space dt v
  | some .text => ∃ x, Strings.Space T dt x ∧ text x = v
  | some .boolean => booleans.space dt v
  | none => False

private noncomputable def lexical (dt : WfIri) (s : String) : Option Value :=
  match kind dt with
  | some .number => numbers.lexical dt s
  | some .text => ((Strings.witness T).lexical dt s).map text
  | some .boolean => booleans.lexical dt s
  | none => none

noncomputable def witness : DatatypeMap Value where
  names dt := ∃ k, kind dt = some k
  space := space T
  lexical := lexical T
  facetSpace dt g b := numbers.facetSpace dt g b ∨ Pattern.arguments text dt g b
  facet g b x := numbers.facet g b x ∨ Pattern.test text g b x
  excludesLiteral := by
    rintro ⟨k, h⟩
    rw [show kind rdfsLiteral = none by decide] at h
    contradiction
  space_name := by
    intro dt v h
    unfold space at h
    split at h <;> first | exact ⟨_, by assumption⟩ | contradiction
  lexical_mem := by
    intro dt s v h
    unfold lexical at h
    unfold space
    split at h
    · exact numbers.lexical_mem h
    ·
      obtain ⟨x, val, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨x, (Strings.witness T).lexical_mem val, rfl⟩
    · exact booleans.lexical_mem h
    · contradiction
  facet_name := by
    rintro dt g v (h | h)
    · exact ⟨_, kind_number (numbers.facet_name h)⟩
    · exact ⟨_, kind_text (.inl h.1)⟩

theorem numeric_agreement : Numeric.Agrees (witness T) number where
  injective h := Sum.inl.inj h
  name h := ⟨_, kind_number h⟩
  agreement := by
    intro dt _ t
    have k := kind_number (dt := dt) t
    have sp : (witness T).space dt = numbers.space dt := by
      funext v
      simp only [witness, space, k]
    refine ⟨sp, ?_, ?_, fun g b _ => ?_⟩
    · funext s
      simp only [witness, lexical, k, numbers]
    · funext g b
      apply propext
      refine or_iff_left ?_
      intro pattern
      rw [kind_text (.inl pattern.1)] at k
      contradiction
    · funext x
      unfold DatatypeMap.facetExtension
      rw [sp]
      apply propext
      refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, .inl h.2⟩⟩
      obtain ⟨a, _, rfl⟩ := h.1
      rcases h.2 with yes | ⟨_, _, _, _, _, _, impossible, _⟩
      · exact yes
      · exact nomatch impossible

theorem boolean_agreement : BooleanSemantics.Agrees (witness T) boolean where
  injective h := Sum.inr.inj (Sum.inr.inj h)
  name := ⟨.boolean, by decide⟩
  agreement := by
    intro dt _ t
    change dt = xsdBoolean at t
    subst dt
    have k : kind xsdBoolean = some .boolean := by decide
    have noFacet (f : WfIri) (v : Value) : ¬ (witness T).facetSpace xsdBoolean f v := by
      rintro (h | h)
      · exact (by decide : ¬ RealFamily xsdBoolean.val) (numbers.facet_name h)
      · exact (by decide : xsdBoolean ≠ xsdString) h.1
    refine ⟨?_, ?_, ?_, fun f v h => False.elim (noFacet f v h)⟩
    · funext y
      simp only [witness, space, k, booleans]
    · funext s
      simp only [witness, lexical, k, booleans]
    · funext f v
      exact propext (iff_of_false (noFacet f v) id)

noncomputable def string_laws : Strings.Laws (witness T) where
  tags := T
  encode := text
  injective _ _ e := Sum.inl.inj (Sum.inr.inj e)
  space := by
    intro dt v dtok
    simp only [witness, space, kind_text dtok]
  lexical := by
    intro dt s v dtok
    simp only [witness, lexical, kind_text dtok, Option.map_eq_some_iff]
    let l := Strings.witnessLaws T
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy, eq⟩ := (l.lexical dtok).mp hx
      exact ⟨y, hy, congrArg text eq⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, (l.lexical dtok).mpr ⟨x, hx, rfl⟩, rfl⟩

/-- Pattern arguments are ordinary text values, even when the pattern
consists entirely of decimal digits. -/
noncomputable def pattern_laws : Pattern.Laws (witness T) where
  strings := string_laws T
  allowed hp := .inr ⟨rfl, rfl, _, hp, rfl⟩
  facet := by
    intro p s hp hs
    have no : ¬ numbers.facet Pattern.iri (Pattern.bound text p) (text (.text s)) := by
      rintro ⟨_, _, _, _, impossible⟩
      exact nomatch impossible
    exact (or_iff_right no).trans
      (Pattern.test_iff text (fun e => Sum.inl.inj (Sum.inr.inj e)) hp hs)

private theorem member {dt : WfIri} {k : Kind} {x : Value} (h : kind dt = some k)
    (hx : (witness T).space dt x) : family x = k := by
  change space T dt x at hx
  unfold space at hx
  rw [h] at hx
  cases k with
  | number => obtain ⟨z, _, rfl⟩ := hx; rfl
  | text => obtain ⟨z, _, rfl⟩ := hx; rfl
  | boolean => obtain ⟨_, z, rfl⟩ := hx; rfl

theorem disjoint : Disjoint (witness T) where
  name h := ⟨_, h⟩
  apart ht hu ne _ hx hy := ne ((member T ht hx).symm.trans (member T hu hy))
  strings := ⟨string_laws T⟩
  numbers := ⟨_, numeric_agreement T⟩
  booleans := ⟨_, boolean_agreement T⟩

#print axioms numeric_agreement
#print axioms boolean_agreement
#print axioms string_laws
#print axioms pattern_laws
#print axioms disjoint

end L4Factoidal.OWL.DS.Primitive

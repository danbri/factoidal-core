/-
OWL 2 Direct Semantics §§2.1–2.3, Tables 3, 4, 7 and 10.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/
Structural Specification §§4.2, 4.4, 7.5 and 9.3.6.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/

One concrete interpretation with two small datatypes. The Boolean
part uses the four lexical forms in XSD 1.1 Part 2 §3.3.2.
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#boolean
The signed zeros and their facet use custom datatype and facet IRIs.
They illustrate value identity without claiming a model of xsd:float.
-/
import L4Factoidal.OWL.DirectScope
import L4Factoidal.OWL.DirectAxioms

namespace L4Factoidal.OWL.DS.DataTests
open L4Factoidal.RDF Struct

private def zero : WfIri := ⟨"urn:example:Zero", rfl⟩
private def sign : WfIri := ⟨"urn:example:positiveSign", rfl⟩
private def flag : WfIri := ⟨"urn:example:flag", rfl⟩
private def number : WfIri := ⟨"urn:example:number", rfl⟩
private def subject : WfIri := ⟨"urn:example:s", rfl⟩

private inductive Value where
  | yes | no | plus | minus
  deriving DecidableEq

private def typeOf : Value → WfIri
  | .yes | .no => xsdBoolean
  | .plus | .minus => zero

private def lexical (dt : WfIri) (s : String) : Option Value :=
  if dt = xsdBoolean then
    if s = "true" ∨ s = "1" then some .yes
    else if s = "false" ∨ s = "0" then some .no
    else none
  else if dt = zero then
    if s = "+0" then some .plus
    else if s = "-0" then some .minus
    else none
  else none

private def types : DatatypeMap Value where
  names dt := dt = xsdBoolean ∨ dt = zero
  space dt y := typeOf y = dt
  lexical := lexical
  facetSpace dt f z := dt = zero ∧ f = sign ∧ typeOf z = xsdBoolean
  facet f z y := f = sign ∧ ((z = .yes ∧ y ≠ .minus) ∨ (z = .no ∧ y ≠ .plus))
  excludesLiteral := by decide
  space_name := by
    intro dt y h
    subst dt
    cases y <;> decide
  lexical_mem := by
    intro dt s y h
    unfold lexical at h
    split at h
    · subst dt
      split at h
      · cases h; rfl
      · split at h <;> cases h; rfl
    · split at h
      · subst dt
        split at h
        · cases h; rfl
        · split at h <;> cases h; rfl
      · contradiction
  facet_name h := .inr h.1

private def voc : Vocabulary types := { Vocabulary.minimal types with
  data p := p = topData ∨ p = bottomData ∨ p = flag ∨ p = number
  individuals i := i = .named subject
  hasTopData := .inl rfl
  hasBottomData := .inr (.inl rfl)
}

private def sample : Interpretation voc Unit Value where
  objNonempty := ⟨()⟩
  defaultData := .no
  embed := id
  injective _ _ h := h
  cls c _ := c = DS.thing
  obj p _ _ := p = DS.topObject
  dp p _ y :=
    if p = flag then y = .yes
    else if p = number then typeOf y = zero
    else p = DS.topData
  named _ := ()
  anonymous _ := ()
  isNamed _ := True
  datatype t y := t = rdfsLiteral ∨ types.space t y
  thing _ := rfl
  nothing _ := by decide
  topObject _ _ := rfl
  bottomObject _ _ := by decide
  topData _ _ := rfl
  bottomData _ _ := by change DS.bottomData ≠ DS.topData; decide
  literalTop _ := .inl rfl
  agrees t ht y := by
    have ne : t ≠ rdfsLiteral := fun h => types.excludesLiteral (h ▸ ht)
    simp [ne]
  named_mem _ _ := trivial

private def bool (s : String) : WfLiteral := ⟨⟨s, xsdBoolean, none, none⟩, rfl⟩
private def signed (s : String) : WfLiteral := ⟨⟨s, zero, none, none⟩, rfl⟩

theorem boolean_lexical (s : String) :
    voc.literals (bool s) ↔ s = "true" ∨ s = "1" ∨ s = "false" ∨ s = "0" := by
  change (∃ y, lexical xsdBoolean s = some y) ↔ _
  simp only [lexical, ↓reduceIte]
  rw [← or_assoc]
  split
  · rename_i h
    simp [h]
  · rename_i h
    split <;> rename_i hf <;> simp [h, hf]

/-- All four assertions used below satisfy the vocabulary conditions.
An out-of-space lexical form cannot acquire a denotation by using the
interpretation's arbitrary default. -/
theorem assertion_scope :
    Scope.axiom voc (.dataPropertyAssertion [] flag (.named subject) (bool "true")) ∧
    Scope.axiom voc (.dataPropertyAssertion [] flag (.named subject) (bool "1")) ∧
    Scope.axiom voc (.dataPropertyAssertion [] number (.named subject) (signed "+0")) ∧
    Scope.axiom voc (.dataPropertyAssertion [] number (.named subject) (signed "-0")) ∧
    ¬ Scope.axiom voc (.dataPropertyAssertion [] flag (.named subject) (bool "True")) := by
  have hf : voc.data flag := .inr (.inr (.inl rfl))
  have hn : voc.data number := .inr (.inr (.inr rfl))
  refine ⟨⟨hf, rfl, .yes, rfl⟩, ⟨hf, rfl, .yes, rfl⟩,
    ⟨hn, rfl, .plus, rfl⟩, ⟨hn, rfl, .minus, rfl⟩, ?_⟩
  intro h
  exact (by decide : ¬ ("True" = "true" ∨ "True" = "1" ∨ "True" = "false" ∨ "True" = "0"))
    ((boolean_lexical "True").mp h.2.2)

/-- Lexical inequality survives as structural inequality. Both pairs
of aliases have a single denotation per pair. -/
theorem boolean_aliases :
    literalTerm (bool "1") ≠ literalTerm (bool "true") ∧
    sample.literal (bool "1") = sample.literal (bool "true") ∧
    sample.literal (bool "0") = sample.literal (bool "false") ∧
    sample.literal (bool "1") ≠ sample.literal (bool "0") :=
  ⟨by decide, rfl, rfl, by decide⟩

/-- Two assertions on a functional property. Exactly one value qualifies
even when enumerating both lexical forms under the universal property. -/
theorem aliases_count_once :
    sample.holds (.dataPropertyAssertion [] flag (.named subject) (bool "true")) ∧
    sample.holds (.dataPropertyAssertion [] flag (.named subject) (bool "1")) ∧
    sample.holds (.functionalDataProperty [] flag) ∧
    sample.expr (.dataExactCard 1 topData (some (.oneOf [bool "true", bool "1"]))) () := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro _ a b ha hb
    change a = .yes at ha
    change b = .yes at hb
    exact ha.trans hb.symm
  · rw [Interpretation.expr]
    have unique (y : Value) :
        sample.dataFillers () topData (some (.oneOf [bool "true", bool "1"])) y ↔
          y = .yes := by
      simp [Interpretation.dataFillers, Interpretation.range, sample.topData,
        show sample.literal (bool "true") = .yes from rfl,
        show sample.literal (bool "1") = .yes from rfl, eq_comm]
    simp only [Direct.AtLeast, unique]
    refine ⟨⟨fun _ => .yes, fun _ _ _ => Subsingleton.elim _ _, fun _ => rfl⟩, ?_⟩
    rintro ⟨w, inj, image⟩
    exact (by decide : (0 : Fin 2) ≠ 1) (inj 0 1 ((image 0).trans (image 1).symm))

/-- A numerical comparison identifies the two zeros. -/
private def magnitude : Value → Option Nat
  | .plus | .minus => some 0
  | _ => none

/-- The two zeros are distinct values for both functionality and
cardinality. Each has a denoting lexical form in the signed datatype. -/
theorem signed_count_twice :
    magnitude (sample.literal (signed "+0")) = magnitude (sample.literal (signed "-0")) ∧
    sample.literal (signed "+0") ≠ sample.literal (signed "-0") ∧
    sample.holds (.dataPropertyAssertion [] number (.named subject) (signed "+0")) ∧
    sample.holds (.dataPropertyAssertion [] number (.named subject) (signed "-0")) ∧
    ¬ sample.holds (.functionalDataProperty [] number) ∧
    sample.expr (.dataMinCard 2 number none) () ∧
    ¬ sample.expr (.dataMaxCard 1 number none) () := by
  refine ⟨rfl, by decide, rfl, rfl, ?_, ?_⟩
  · exact fun h => Value.noConfusion (h () .plus .minus rfl rfl)
  · rw [Interpretation.expr, Interpretation.expr]
    have two : Direct.AtLeast 2 (sample.dataFillers () number none) := by
      refine ⟨fun i => if i = 0 then .plus else .minus, ?_, ?_⟩
      · decide
      · intro i
        exact ⟨by dsimp only; split <;> rfl, by simp⟩
    exact ⟨two, fun upper => upper two⟩

private def positive := DataRange.restriction zero [(sign, bool "1")]

/-- The constraining literal is Boolean. The restricted datatype is
signed. Its space excludes the Boolean value, even though the raw
facet test admits that value. -/
theorem restricts_base :
    Scope.range voc positive ∧
    types.facet sign .yes .yes ∧
    ∀ y, sample.range positive y ↔ y = .plus := by
  refine ⟨?_, by exact ⟨rfl, .inl ⟨rfl, by decide⟩⟩, ?_⟩
  · rw [positive, Scope.range]
    refine ⟨Or.inr rfl, ?_⟩
    intro pair hp
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨voc.hasNames (.inr rfl), .yes, rfl, rfl, rfl, rfl⟩
  · intro y
    rw [positive, Interpretation.range]
    constructor
    · rintro ⟨_, h⟩
      obtain ⟨a, b, ha, hb, rfl, _, signOk⟩ := h (sign, bool "1") (by simp)
      change some Value.yes = some a at ha
      cases ha
      change typeOf b = zero at hb
      cases b with
      | yes | no => exact False.elim ((by decide : xsdBoolean ≠ zero) hb)
      | plus => rfl
      | minus =>
        rcases signOk with ⟨_, ne⟩ | ⟨eq, _⟩
        · exact False.elim (ne rfl)
        · cases eq
    · rintro rfl
      refine ⟨Or.inr rfl, ?_⟩
      intro pair hp
      obtain rfl := List.mem_singleton.mp hp
      exact ⟨.yes, .plus, rfl, rfl, rfl, rfl, .inl ⟨rfl, by decide⟩⟩

/-- An empty property makes the universal restriction true and
the existential restriction false. The two signed values make just
the existential restriction true. -/
theorem data_quantifiers :
    sample.expr (.dataAllValuesFrom [bottomData] positive) () ∧
    ¬ sample.expr (.dataSomeValuesFrom [bottomData] positive) () ∧
    sample.expr (.dataSomeValuesFrom [number] positive) () ∧
    ¬ sample.expr (.dataAllValuesFrom [number] positive) () := by
  simp only [Interpretation.expr, List.cons.injEq, and_true, exists_eq_left']
  refine ⟨fun y h => False.elim (sample.bottomData () y h), ?_,
    ⟨.plus, rfl, (restricts_base.2.2 _).mpr rfl⟩, ?_⟩
  · rintro ⟨y, h, _⟩
    exact sample.bottomData () y h
  · intro h
    exact Value.noConfusion ((restricts_base.2.2 _).mp (h .minus rfl))

#print axioms boolean_lexical
#print axioms assertion_scope
#print axioms boolean_aliases
#print axioms aliases_count_once
#print axioms signed_count_twice
#print axioms restricts_base
#print axioms data_quantifiers

end L4Factoidal.OWL.DS.DataTests

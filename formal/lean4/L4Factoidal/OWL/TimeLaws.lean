/-
OWL 2 Structural Specification §4.7, Direct Semantics Tables 3 and 7.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Time_Instants

Equal instants give the same facet extension. Identity of literal
denotations additionally requires identity of timezone offsets.
-/
import L4Factoidal.OWL.TimeSemantics
import L4Factoidal.OWL.TimeIdentity
import L4Factoidal.OWL.TimeImage

namespace L4Factoidal.OWL.DS.Time.Agrees
open L4Factoidal.RDF Struct.DL.DatatypeVocabulary

variable {V Obj Data : Type} {D : DatatypeMap V} {e : Value → V}
  (laws : Agrees D e) {v : Vocabulary D} (I : Interpretation v Obj Data)
  {x y : Value} {a b : WfLiteral} {t g : WfIri}

include laws

theorem image (ht : Instant t.val) (w : V) :
    (∃ s, D.lexical t s = some w) ↔ D.space t w := by
  constructor
  · rintro ⟨_, h⟩
    exact D.lexical_mem h
  · intro h
    obtain ⟨x, hx, rfl⟩ := (laws.space_iff ht w).mp h
    obtain ⟨s, hs⟩ := (lexical_image t x).mpr hx
    refine ⟨s, ?_⟩
    rw [(laws.agreement _ (laws.name ht) ht).2.1]
    simp [fragment, hs]

theorem identity (ha : code a = some x) (hb : code b = some y) :
    I.literal a = I.literal b ↔ equal x y ∧ x.zone = y.zone := by
  rw [laws.same_value I ha hb, identity_iff (code_mem ha).1 (code_mem hb).1]

/-- Even equal points on the timeline with distinct offsets violate
functionality when both are asserted of one subject. -/
theorem offsets_functional (ha : code a = some x) (hb : code b = some y)
    (ne : x.zone ≠ y.zone) {p : WfIri} (h : I.holds (.functionalDataProperty [] p)) (u : Obj) :
    ¬ (I.dp p u (I.literal a) ∧ I.dp p u (I.literal b)) :=
  fun pair => ne ((laws.identity I ha hb).mp (h u _ _ pair.1 pair.2)).2

theorem same_bound (ha : code a = some x) (hb : code b = some y)
    (hx : space t x) (hy : space t y) (eq : equal x y) (hg : Bound g.val) :
    I.facet t g a = I.facet t g b := by
  have ht := space_name hx
  funext d
  apply propext
  by_cases ty : I.datatype t d
  · obtain ⟨w, hw, rfl⟩ := (I.agrees _ (laws.name ht) d).mp ty
    obtain ⟨z, hz, rfl⟩ := (laws.space_iff ht w).mp hw
    rw [laws.facet_iff I ha hx hg hz, laws.facet_iff I hb hy hg hz]
    exact facet_congr _ eq (equal_refl z)
  · have no (l : WfLiteral) : ¬ I.facet t g l d := by
      rintro ⟨_, w, _, hw, ed, _⟩
      exact ty ((I.agrees _ (laws.name ht) _).mpr ⟨w, hw, ed⟩)
    exact iff_of_false (no a) (no b)

#print axioms image
#print axioms identity
#print axioms offsets_functional
#print axioms same_bound

end L4Factoidal.OWL.DS.Time.Agrees

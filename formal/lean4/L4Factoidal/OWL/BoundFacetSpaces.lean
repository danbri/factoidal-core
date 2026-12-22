/-
OWL 2 Structural Specification §§4.1, 4.2, 4.4, 4.7, second edition.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Datatype_Maps

Derive the exact facet names and coverage of their arguments from
agreement on the real, floating, Boolean and time families. The
common datatype map may contain additional datatypes.
-/
import L4Factoidal.OWL.NumericRestrictions
import L4Factoidal.OWL.FloatingSemantics
import L4Factoidal.OWL.TimeSemantics
import L4Factoidal.OWL.BooleanSemantics

namespace L4Factoidal.OWL.DS.BoundFacetSpaces
open L4Factoidal.RDF Struct.DL.DatatypeVocabulary

/-- The families with the four comparison bounds, plus the Boolean
datatype for which OWL 2 specifies no constraining facets. -/
def Ordinary (u : WfIri) : Prop :=
  RealFamily u.val ∨ Struct.DL.DatatypeVocabulary.Floating u.val ∨
    Instant u.val ∨ u = xsdBoolean

private theorem format_of_name {u : WfIri} (h : Struct.DL.DatatypeVocabulary.Floating u.val) :
    ∃ k : DS.Floating.Format, u = k.iri := by
  rcases h with h | h
  · exact ⟨.double,Subtype.ext h⟩
  · exact ⟨.single,Subtype.ext h⟩

private theorem number {u : WfIri} (h : RealFamily u.val) : ∃ a, Numeric.space u a := by
  rcases (Numeric.realFamily_iff u).mp h with h | h | h | h
  · exact ⟨Numeric.RealValue.ofRat 0,.inl (Subtype.ext h)⟩
  · exact ⟨_,.inr (.inl ⟨Subtype.ext h,0,rfl⟩)⟩
  · exact ⟨_,.inr (.inr (.inl ⟨Subtype.ext h,0,Numeric.integer_is_finite_decimal 0,rfl⟩))⟩
  · obtain ⟨z,hz⟩ := (Numeric.integerType_iff _).mp h
    exact ⟨_,.inr (.inr (.inr ⟨z,hz,rfl⟩))⟩

private theorem instant {u : WfIri} (h : Instant u.val) : ∃ a, Time.space u a := by
  refine ⟨Time.midnight 1999 12 31 (some 0),Time.midnight_valid (by decide) ?_,?_⟩
  · intro z eq
    cases eq
    decide
  · rcases h with h | h
    · exact .inl (Subtype.ext h)
    · exact .inr ⟨Subtype.ext h,by simp⟩

private theorem disjoint {u : WfIri} (hu : Ordinary u) :
    ¬ (u.val = rdfPlainLiteral.val ∨ XsdString u.val ∨
      u.val = xsd "anyURI" ∨ Struct.DL.DatatypeVocabulary.Binary u.val) := by
  have names : RealFamily u.val ∨ Struct.DL.DatatypeVocabulary.Floating u.val ∨
      Instant u.val ∨ u.val = xsd "boolean" :=
    hu.imp_right fun h => h.imp_right fun h => h.imp_right fun eq => congrArg Subtype.val eq
  rintro (h | (h | h | h | h | h | h | h) | h | (h | h))
  all_goals
    rw [h] at names
    exact absurd names (by decide)

variable {A : Type} {D : DatatypeMap A} {e : DS.Floating.Format → DS.Floating.Value → A}
    {r : Numeric.RealValue → A} {i : Time.Value → A} {b : Bool → A}
    (floating : DS.Floating.Agrees D e r) (time : Time.Agrees D i)
    (boolean : BooleanSemantics.Agrees D b)
include floating time boolean

theorem name (u : WfIri) (hu : Ordinary u) : D.names u := by
  rcases hu with h | h | h | rfl
  · exact floating.real.name h
  · obtain ⟨k,rfl⟩ := format_of_name h
    exact floating.name k
  · exact time.name h
  · exact boolean.name

/-- Table 4 permits any real bound on owl:rational. Its coverage
witness can always be owl:real, including for irrational bounds. -/
private theorem classify {u : WfIri} (hu : Ordinary u) {f x} (h : D.facetSpace u f x) :
    Struct.DL.NormativeFacet u f ∧ Bound f.val ∧ ∃ v, D.space v x := by
  rcases hu with t | t | t | rfl
  · rw [(floating.real.agreement _ (floating.real.name t) t).2.2.1] at h
    obtain ⟨a,ha,rfl⟩ := h
    exact ⟨Numeric.facet_normative ha,ha.2.1,_,floating.real.mem (Numeric.space_real a)⟩
  · obtain ⟨k,rfl⟩ := format_of_name t
    rw [(floating.agreement _ (floating.name k) ⟨_,DS.Floating.format_iri k⟩).2.2.1] at h
    obtain ⟨hf,j,a,_,ha,rfl⟩ := h
    exact ⟨.inl ⟨.inr (.inl t),hf⟩,hf,_,floating.mem ha⟩
  · rw [(time.agreement _ (time.name t) t).2.2.1] at h
    obtain ⟨hf,a,ha,rfl⟩ := h
    exact ⟨.inl ⟨.inr (.inr t),hf⟩,hf,_,time.mem ha⟩
  · exact (boolean.no_facet f x h).elim

theorem arguments {u : WfIri} (hu : Ordinary u) {f x} (h : D.facetSpace u f x) :
    ∃ v, D.space v x :=
  (classify floating time boolean hu h).2.2

theorem bound {u : WfIri} (hu : Ordinary u) {f x} (h : D.facetSpace u f x) : Bound f.val :=
  (classify floating time boolean hu h).2.1

theorem facets (u : WfIri) (hu : Ordinary u) (f : WfIri) :
    Struct.DL.NormativeFacet u f ↔ ∃ x, D.facetSpace u f x := by
  constructor
  · rintro (⟨t | t | t,hf⟩ | ⟨t,_⟩ | ⟨t,_⟩ | ⟨t,_⟩)
    · obtain ⟨a,ha⟩ := number t
      exact ⟨_,floating.real.facet_space ⟨t,hf,.inr ha⟩⟩
    · obtain ⟨k,rfl⟩ := format_of_name t
      exact ⟨_,floating.facet_space (DS.Floating.space_zero k) hf⟩
    · obtain ⟨a,ha⟩ := instant t
      exact ⟨_,time.facet_space ha hf⟩
    · exact (disjoint hu (t.imp_right fun h => h.imp_right Or.inl)).elim
    · exact (disjoint hu (.inl t)).elim
    · exact (disjoint hu (.inr (.inr (.inr t)))).elim
  · rintro ⟨_,h⟩
    exact (classify floating time boolean hu h).1

#print axioms name
#print axioms facets
#print axioms arguments
#print axioms bound
end L4Factoidal.OWL.DS.BoundFacetSpaces

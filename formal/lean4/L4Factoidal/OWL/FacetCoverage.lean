/-
OWL 2 Structural Specification §4 and RDF-Based Semantics §4.1.
Support for the normative facet names and membership of each facet
argument in some value space of the same map. These are necessary
checks. They leave the meaning of each facet to its own family.
-/
import L4Factoidal.OWL.DatatypeFamily
import L4Factoidal.OWL.XmlLiteralSum

namespace L4Factoidal.OWL.DS.DatatypeMap
open L4Factoidal.RDF

structure Coverage {A : Type} (D : DatatypeMap A) : Prop where
  facets : ∀ t, D.names t → ∀ f, Struct.DL.NormativeFacet t f ↔ ∃ x, D.facetSpace t f x
  arguments : ∀ t f x, D.facetSpace t f x → ∃ v, D.space v x

namespace Coverage
variable {A B : Type} {D : DatatypeMap A} {E : DatatypeMap B} {j : A → B}
    (h : Coverage D)
include h

theorem old_facets (inc : D.Embedding E j) {t : WfIri} (ht : D.names t) (f : WfIri) :
    Struct.DL.NormativeFacet t f ↔ ∃ x, E.facetSpace t f x := by
  rw [h.facets t ht]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨_,(inc.facetSpace_apply ht _ _).mpr ha⟩
  · rintro ⟨x,hx⟩
    obtain ⟨a,ha,_⟩ := (inc.facetSpace ht _ _).mp hx
    exact ⟨a,ha⟩

theorem old_argument (inc : D.Embedding E j) {t f : WfIri} {x : B}
    (ht : D.names t) (hx : E.facetSpace t f x) : ∃ v, E.space v x := by
  obtain ⟨a,ha,rfl⟩ := (inc.facetSpace ht _ _).mp hx
  obtain ⟨v,hv⟩ := h.arguments _ _ _ ha
  exact ⟨v,(inc.space_apply (D.space_name hv) _).mpr hv⟩

theorem extend {F : Family A B} (apart : ∀ t, D.names t → ¬ F.names t)
    (facets : ∀ t, F.names t → ∀ f, Struct.DL.NormativeFacet t f ↔ ∃ x, F.facetSpace t f x)
    (arguments : ∀ t f x, F.facetSpace t f x → ∃ v, D.space v x) :
    Coverage (F.extend D apart) where
  facets := by
    rintro t (ht | ht) f
    · exact h.old_facets (F.embedding D apart) ht f
    rw [facets t ht f]
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨_,(Family.arguments apart ht f _).mpr ⟨a,ha,rfl⟩⟩
    · rintro ⟨x,hx⟩
      obtain ⟨a,ha,_⟩ := (Family.arguments apart ht f x).mp hx
      exact ⟨a,ha⟩
  arguments := by
    intro t f x hx
    rcases (F.extend D apart).facet_name hx with ht | ht
    · exact h.old_argument (F.embedding D apart) ht hx
    obtain ⟨a,ha,rfl⟩ := (Family.arguments apart ht f x).mp hx
    obtain ⟨v,hv⟩ := arguments _ _ _ ha
    exact ⟨v,hv⟩

theorem xml (s : XmlLiteral.Syntax) (absent : ¬ D.names rdfXMLLiteral) :
    Coverage (XmlLiteral.extend s D absent) where
  facets := by
    rintro t (ht | rfl) f
    · exact h.old_facets (XmlLiteral.embedding s D absent) ht f
    have no : ¬ Struct.DL.NormativeFacet rdfXMLLiteral f := by
      simp +decide [Struct.DL.NormativeFacet]
    exact iff_of_false no (fun ⟨_,m⟩ => (XmlLiteral.laws s D absent).noFacets _ _ m)
  arguments := by
    intro t f x hx
    rcases (XmlLiteral.extend s D absent).facet_name hx with ht | rfl
    · exact h.old_argument (XmlLiteral.embedding s D absent) ht hx
    · exact ((XmlLiteral.laws s D absent).noFacets _ _ hx).elim

/-- Fresh carrier elements for datatype entities have no lexical
forms, value space or facets of their own. -/
theorem reserve (B : Type) :
    Coverage (D.disjointSum (empty B) (fun _ _ => id)) where
  facets := by
    rintro t (ht | ht) f
    · exact h.old_facets (inl_embedding D _ _) ht f
    · contradiction
  arguments := by
    intro t f x hx
    have ht := (D.disjointSum (empty B) (fun _ _ => id)).facet_name hx
    exact h.old_argument (inl_embedding D _ _) (ht.elim id False.elim) hx

#print axioms extend
#print axioms xml
#print axioms reserve
end Coverage
end L4Factoidal.OWL.DS.DatatypeMap

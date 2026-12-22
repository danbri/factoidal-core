/-
OWL 2 Structural Specification §4.8 and RDF Concepts (2004) §5.1.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#XML_Literals
https://www.w3.org/TR/2004/REC-rdf-concepts-20040210/#section-XMLLiteral

Adjoin rdf:XMLLiteral to a map which omits it. XML lexical membership
is supplied by Syntax. The construction chooses XML values fresh for
the entire original carrier, including every XML Schema value.
-/
import L4Factoidal.OWL.DatatypeSum
import L4Factoidal.OWL.DirectXmlLiteral

namespace L4Factoidal.OWL.DS.XmlLiteral
open L4Factoidal.RDF

variable {A B : Type}

/-- The XML mapping survives a faithful embedding if every image
classified as an outside value was already classified that way. -/
theorem Laws.transfer {s : Syntax} {D : DatatypeMap A} {E : DatatypeMap B}
    {other : A → Prop} {outside : B → Prop} {e : A → B}
    (h : Laws s other D) (inc : D.Embedding E e)
    (reflects : ∀ a, outside (e a) → other a) : Laws s outside E where
  name := inc.name h.name
  domain t := (inc.lexicalSpace h.name t).trans (h.domain t)
  injective := by
    intro u v a hu hv
    rw [inc.lexical h.name, Option.map_eq_some_iff] at hu hv
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨y, hy, eq⟩ := hv
    cases inc.injective eq
    exact h.injective hx hy
  onto := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := (inc.space h.name b).mp hb
    obtain ⟨t, ht⟩ := h.onto a ha
    exact ⟨t, by rw [inc.lexical h.name, ht]; rfl⟩
  disjoint := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := (inc.space h.name b).mp hb
    exact fun outsideValue => h.disjoint a ha (reflects a outsideValue)
  noFacets := by
    intro f b hb
    obtain ⟨a, ha, _⟩ := (inc.facetSpace h.name f b).mp hb
    exact h.noFacets f a ha

/-- Empty eliminates the unused 'other' case of the XML fragment. -/
abbrev Extended (s : Syntax) (A : Type) := A ⊕ Value s Empty

variable (s : Syntax) (D : DatatypeMap A) (absent : ¬ D.names rdfXMLLiteral)

private theorem separate (absent : ¬ D.names rdfXMLLiteral) :
    ∀ t, D.names t → ¬ (fragment s Empty).names t := by
  intro t ht eq
  change t = rdfXMLLiteral at eq
  exact absent (eq ▸ ht)

noncomputable def extend (s : Syntax) (D : DatatypeMap A)
    (absent : ¬ D.names rdfXMLLiteral) : DatatypeMap (Extended s A) :=
  D.disjointSum (fragment s Empty) (separate s D absent)

/-- All old names retain exactly their lexical, value and facet spaces. -/
theorem embedding : D.Embedding (extend s D absent) Sum.inl :=
  D.inl_embedding (fragment s Empty) (separate s D absent)

theorem xmlEmbedding : (fragment s Empty).Embedding (extend s D absent) Sum.inr :=
  D.inr_embedding (fragment s Empty) (separate s D absent)

theorem names (t : WfIri) : (extend s D absent).names t ↔ D.names t ∨ t = rdfXMLLiteral :=
  Iff.rfl

theorem laws : Laws s (fun a => ∃ x, a = Sum.inl x) (extend s D absent) := by
  apply (fragment_laws s Empty).transfer (xmlEmbedding s D absent)
  rintro a ⟨_, eq⟩
  contradiction

/-- In this construction no distinct mapped datatype shares an XML
value. No separation between old datatypes is required. -/
theorem disjoint {t : WfIri} (ht : t ≠ rdfXMLLiteral) (a : Extended s A)
    (xml : (extend s D absent).space rdfXMLLiteral a) : ¬ (extend s D absent).space t a := by
  intro other
  have old := ((names s D absent t).mp ((extend s D absent).space_name other)).resolve_right ht
  obtain ⟨x, _, eq⟩ := ((embedding s D absent).space old a).mp other
  exact (laws s D absent).disjoint a xml ⟨x, eq.symm⟩

#print axioms Laws.transfer
#print axioms embedding
#print axioms xmlEmbedding
#print axioms names
#print axioms laws
#print axioms disjoint

end L4Factoidal.OWL.DS.XmlLiteral

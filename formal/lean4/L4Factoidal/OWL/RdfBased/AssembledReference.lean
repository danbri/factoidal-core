/-
OWL 2 RDF-Based Semantics (2012) §4.1 and Structural Specification §4.
RDF Concepts (2004) §5.1, as published and with the XML erratum.

Use the assembled Direct map as a common source of datatype meanings.
The IRI, language tag, pattern and XML syntax parameters remain external.
This constructs a specification. Existence of an interpretation satisfying
all the RDF-Based semantic tables is a separate question.
-/
import L4Factoidal.OWL.RdfBased.Assembly

namespace L4Factoidal.OWL.RdfBased.Assembly.Input
open L4Factoidal.RDF Spec2004 DS

variable {A : Type} {D : DatatypeMap A} (h : Input D)
    (p : AnyUri.Patterns) (s : XmlLiteral.Syntax)
    (iri : WfIri → Prop) (tag : String → Prop)

/-- Each datatype has its own resource in this construction. The
general reference condition also allows aliases that agree. -/
theorem code_injective {u v : WfIri} (eq : code (A := A) s u = code s v) : u = v :=
  Sum.inr.inj (Sum.inl.inj eq)

private theorem previous_value {u : WfIri} (ne : u ≠ rdfXMLLiteral)
    {x : Domain A s} (hx : (h.joint p s).space u x) : ∃ a, x = Sum.inl a := by
  cases x with
  | inl a => exact ⟨a,rfl⟩
  | inr a =>
    change (XmlLiteral.fragment s Empty).space u a at hx
    exact (ne hx.1).elim

/-- For both external sets in the XML disjointness check we use
the entire summand preceding the XML extension. This is a sufficient
overestimate of the required exclusions. It includes datatype
entities and makes no claim to characterise the external XSD spaces.
No additional XML subtypes or supertypes are introduced. -/
noncomputable def source : DirectReference.Source (h.joint p s) where
  names := funext fun t => propext (h.standard p s t)
  code := code s
  coherent := by
    intro u v _ _ eq
    cases code_injective s eq
    exact ⟨fun _ => Iff.rfl,fun _ => rfl,fun _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩
  facets := (h.jointCoverage p s).facets
  arguments := (h.jointCoverage p s).arguments
  real := embed s ∘ h.real
  numeric := h.numeric.lift (h.inclusion p s)
  strings := h.strings.lift (h.inclusion p s)
  raw a b eq := h.raw a b ((h.inclusion p s).injective eq)
  absoluteIRI := iri
  languageTag := tag
  xmlSyntax := s
  scope := ⟨fun x => ∃ a, x = Sum.inl a,fun x => ∃ a, x = Sum.inl a,fun _ => False⟩
  schemaIncludes := by
    intro u _ isSchema x hx
    refine h.previous_value p s ?_ hx
    rintro rfl
    exact (by decide +kernel :
      ¬ rdfXMLLiteral.val.startsWith "http://www.w3.org/2001/XMLSchema#") isSchema

/-- Even the corrected reading's additional exclusion for other mapped
datatypes stays inside the initial summand. -/
theorem excluded_iff (r : Reading) (x : Domain A s) :
    (h.source p s iri tag).excluded r x ↔ ∃ a, x = Sum.inl a := by
  constructor
  · rintro (⟨t,rfl⟩ | old | ⟨_,old | ⟨u,d,entry,ne,_,val⟩⟩)
    · exact ⟨_,rfl⟩
    · exact old
    · exact old
    · have other : u ≠ rdfXMLLiteral := by
        rintro rfl
        exact ne entry
      obtain ⟨hu,rfl⟩ := (h.source p s iri tag).entry.mp entry
      exact h.previous_value p s other (((h.source p s iri tag).value hu x).mp val)
  · exact fun old => .inr (.inl old)

theorem xml (r : Reading) :
    XmlLiteral.Laws s ((h.source p s iri tag).excluded r) (h.joint p s) := by
  have laws : XmlLiteral.Laws s (fun x => ∃ a, x = Sum.inl a) (h.joint p s) := by
    unfold joint
    apply XmlLiteral.laws
  exact { laws with
    disjoint := fun x hx other => laws.disjoint x hx ((h.excluded_iff p s iri tag r x).mp other) }

noncomputable def specification (r : Reading) : Rdf2004.Specification (Domain A s) :=
  DirectReference.spec (h.source p s iri tag) r (h.xml p s iri tag r)

theorem standardOnly (r : Reading) (u : WfIri) (d : DatatypeMaps.Datatype (Domain A s))
    (entry : (h.specification p s iri tag r).map u = some d) :
    u ∈ VocabularyTables.datatypeNames :=
  DirectReference.standardOnly (h.source p s iri tag) r (h.xml p s iri tag r) u d entry

#print axioms code_injective
#print axioms source
#print axioms excluded_iff
#print axioms xml
#print axioms specification
#print axioms standardOnly
end L4Factoidal.OWL.RdfBased.Assembly.Input

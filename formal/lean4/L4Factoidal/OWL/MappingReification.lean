/-
OWL 2 Mapping to RDF Graphs (second edition), §§3.1.2, 3.2.2 and 3.2.5.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

Table 8 records blank nodes before annotation matching consumes any
triples. Tables 10 and 17 share a four-triple pattern, tested against
the graph at the corresponding stage. This pattern alone need not
include the main triple or determine a unique annotation.
-/
import L4Factoidal.OWL.MappingVocabulary

namespace L4Factoidal.OWL.Mapping
open L4Factoidal.RDF

/-- The six rdf:type objects from Table 8. -/
def ReificationKind (k : WfIri) : Prop :=
  k = owlAxiom ∨ k = owlAnnotation ∨ k = owlAllDisjointClasses ∨
  k = owlAllDisjointProperties ∨ k = owlAllDifferent ∨ k = owlNegativePropertyAssertion

/-- Table 8. A type triple suffices even for an incomplete pattern. -/
def RIND (g : GraphDen) (x : Subject) : Prop :=
  (∃ b, x = .bnode b) ∧ ∃ k, ReificationKind k ∧ (⟨x, rdfType, .iri k⟩ : Triple) ∈ g

/-- The reification triples for a single annotation or axiom. Each
use of the pattern supplies the appropriate kind and main triple. -/
def frame (kind : WfIri) (b : BNodeId) (t : Triple) : GraphDen :=
  ⟨fun u =>
    u = ⟨.bnode b, rdfType, .iri kind⟩ ∨
    u = ⟨.bnode b, owlAnnotatedSource, t.s.toTerm⟩ ∨
    u = ⟨.bnode b, owlAnnotatedProperty, .iri t.p⟩ ∨
    u = ⟨.bnode b, owlAnnotatedTarget, t.o⟩⟩

/-- This tests the shared links only. The caller separately tests the
main triple, admissibility of its terms and any isolation requirement. -/
def Reifies (g : GraphDen) (kind : WfIri) (b : BNodeId) (t : Triple) : Prop :=
  frame kind b t ⊆ g

theorem reifies_iff (g : GraphDen) (kind : WfIri) (b : BNodeId) (t : Triple) :
    Reifies g kind b t ↔
      (⟨.bnode b, rdfType, .iri kind⟩ : Triple) ∈ g ∧
      (⟨.bnode b, owlAnnotatedSource, t.s.toTerm⟩ : Triple) ∈ g ∧
      (⟨.bnode b, owlAnnotatedProperty, .iri t.p⟩ : Triple) ∈ g ∧
      (⟨.bnode b, owlAnnotatedTarget, t.o⟩ : Triple) ∈ g := by
  constructor
  · intro h
    exact ⟨h (.inl rfl), h (.inr (.inl rfl)), h (.inr (.inr (.inl rfl))),
      h (.inr (.inr (.inr rfl)))⟩
  · rintro ⟨ty, src, pr, tgt⟩ _ (rfl | rfl | rfl | rfl)
    · exact ty
    · exact src
    · exact pr
    · exact tgt

theorem Reifies.rind {g : GraphDen} {kind : WfIri} {b : BNodeId} {t : Triple}
    (h : Reifies g kind b t) (k : ReificationKind kind) : RIND g (.bnode b) :=
  ⟨⟨b, rfl⟩, kind, k, ((reifies_iff ..).mp h).1⟩

theorem RIND.not_iri (g : GraphDen) (i : WfIri) : ¬ RIND g (.iri i) := by
  rintro ⟨⟨_, h⟩, _⟩
  cases h

#print axioms reifies_iff
#print axioms Reifies.rind

end L4Factoidal.OWL.Mapping

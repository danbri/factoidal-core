/-
OWL 2 Mapping to RDF Graphs (Second Edition), §3.2.5, Tables 16–17.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

A candidate occurrence is supplied by the axiom grammar, including
its side conditions and side triples. This module defines how its
annotations are determined. Multiple matches are alternatives.
-/
import L4Factoidal.OWL.MappingAnnotations
import L4Factoidal.OWL.MappingDecoration

namespace L4Factoidal.OWL.Mapping.Axioms
open L4Factoidal.RDF Struct Struct.Structural

structure Occurrence where
  main : Triple
  body : Axiom

/-- For the four multi-triple productions the type triple identifies
the axiom node. They take ANN directly, without an owl:Axiom. -/
def carrier (t : Triple) : Option Subject :=
  match t.s, t.o with
  | .bnode b, .iri k =>
    if t.p = rdfType ∧ (k = owlAllDisjointClasses ∨ k = owlAllDisjointProperties ∨
        k = owlAllDifferent ∨ k = owlNegativePropertyAssertion) then some (.bnode b)
    else none
  | _, _ => none

/-- Per-occurrence candidates. Only an unreified ordinary triple
admits the unannotated fallback. Global rule priority is separate. -/
def Via (g : GraphDen) (t : Triple) (direct x : Option Subject) : Prop :=
  match direct with
  | some u => x = some u
  | none => (∃ b, Reifies g owlAxiom b t ∧ x = some (.bnode b)) ∨
    ((¬ ∃ b, Reifies g owlAxiom b t) ∧ x = none)

/-- Candidate selection on the shape of a main triple. For the full
Table 16 relation the production also matters (see Pattern.direct). -/
def Source (g : GraphDen) (t : Triple) (x : Option Subject) : Prop :=
  Via g t (carrier t) x

def get (s : ANN.Store) : Option Subject → Annotations
  | some u => s u
  | none => fun _ => False

def Output (s : ANN.State) (rows : Occurrence → Prop) (a : AxiomId) : Prop :=
  ∃ r x, rows r ∧ Source s.graph r.main x ∧ a = decorateId (get s.ann x) (axiomId r.body)

theorem source_exists (g : GraphDen) (t : Triple) : ∃ x, Source g t x := by
  cases h : carrier t with
  | some u => exact ⟨some u, by simp [Source, Via, h]⟩
  | none =>
    simp only [Source, Via, h]
    by_cases e : ∃ b, Reifies g owlAxiom b t
    · obtain ⟨b, hb⟩ := e
      exact ⟨_, .inl ⟨b, hb, rfl⟩⟩
    · exact ⟨_, .inr ⟨e, rfl⟩⟩

theorem plain_iff (g : GraphDen) (t : Triple) :
    Source g t none ↔ carrier t = none ∧ ¬ ∃ b, Reifies g owlAxiom b t := by
  cases h : carrier t <;> simp [Source, Via, h]

#print axioms source_exists
#print axioms plain_iff

end L4Factoidal.OWL.Mapping.Axioms

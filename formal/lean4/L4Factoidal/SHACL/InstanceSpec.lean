/-
SHACL §1.4, W3C Recommendation 20 July 2017.
https://www.w3.org/TR/2017/REC-shacl-20170720/#dfn-shacl-subclass

These relations use the set of triples directly. The scan and indexed
implementations take finite enumerations. Their agreement with this
relation and invariance under a change of enumeration are proved in
ShaclTheorems.lean.
-/
import L4Factoidal.RDF.GraphDenotation
import L4Factoidal.SHACL.Vocabulary

namespace L4Factoidal.SHACL.Spec

open L4Factoidal.RDF

/-- A graph edge between RDF nodes. Blank nodes may occur at either end.
A literal cannot start an edge because it cannot be a triple subject. -/
def Edge (g : GraphDen) (x : Term) (p : WfIri) (y : Term) : Prop :=
  ∃ s : Subject, x = s.toTerm ∧ (⟨s, p, y⟩ : Triple) ∈ g

/-- SHACL subclass requires a nonempty sequence of subclass edges. -/
inductive SubClassOf (g : GraphDen) : Term → Term → Prop
  | direct {x y} (h : Edge g x rdfsSubClassOf y) : SubClassOf g x y
  | step {x y z} (h : Edge g x rdfsSubClassOf y) (rest : SubClassOf g y z) :
      SubClassOf g x z

theorem SubClassOf.trans {g : GraphDen} {a b c : Term}
    (h1 : SubClassOf g a b) (h2 : SubClassOf g b c) : SubClassOf g a c := by
  induction h1 with
  | direct h => exact .step h h2
  | step h _ ih => exact .step h (ih h2)

/-- The reflexive closure used in the definition of SHACL type. -/
def SubClassOrSelf (g : GraphDen) (x y : Term) : Prop := x = y ∨ SubClassOf g x y

/-- A SHACL type is an asserted type or a SHACL superclass of one. -/
def HasType (g : GraphDen) (n c : Term) : Prop :=
  ∃ t, Edge g n rdfType t ∧ SubClassOrSelf g t c

/-- A SHACL instance of the IRI supplied to sh:class or sh:targetClass. -/
def IsInstance (g : GraphDen) (n : Term) (c : WfIri) : Prop := HasType g n (.iri c)

end L4Factoidal.SHACL.Spec

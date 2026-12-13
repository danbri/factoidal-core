/-
Finite document representation shared by the Functional-Style Syntax,
OWL/XML and RDF mapping code. Lists preserve written occurrences.
StructuralSpec gives the separate set interpretation of a document.
-/
import L4Factoidal.OWL.StructuralSpec

namespace L4Factoidal.OWL.Struct
open L4Factoidal.RDF

/-! ## The ontology — section 3 -/

structure Ontology where
  /-- `Ontology( [ ontologyIRI [ versionIRI ] ] ...`; a version IRI
  requires an ontology IRI (section 3.1). -/
  iri         : Option WfIri := none
  versionIri  : Option WfIri := none
  /-- `Import( IRI )`. -/
  imports     : List WfIri := []
  annotations : List Annotation := []
  axioms      : List Axiom := []

/-- Supply the identity of axioms and annotations explicitly. Converting
an enumeration only observes membership in the image of each function. -/
def Ontology.denote {Ax Ann : Type} (o : Ontology) (ax : Axiom → Ax)
    (ann : Annotation → Ann) : OntologyDen Ax Ann where
  iri := o.iri
  versionIri := o.versionIri
  imports i := i ∈ o.imports
  annotations y := ∃ a ∈ o.annotations, ann a = y
  axioms y := ∃ a ∈ o.axioms, ax a = y

/-- At the grammar boundary we ask about the written trees themselves. -/
def Ontology.written (o : Ontology) : OntologyDen Axiom Annotation where
  iri := o.iri
  versionIri := o.versionIri
  imports i := i ∈ o.imports
  annotations a := a ∈ o.annotations
  axioms a := a ∈ o.axioms

theorem Ontology.denote_id (o : Ontology) : o.denote id id = o.written := by
  simp [denote, written]

theorem Ontology.denote_congr {Ax Ann : Type} {p q : Ontology}
    (ax : Axiom → Ax) (ann : Annotation → Ann)
    (hi : p.iri = q.iri) (hv : p.versionIri = q.versionIri)
    (hd : ∀ i, i ∈ p.imports ↔ i ∈ q.imports)
    (hn : ∀ a, a ∈ p.annotations ↔ a ∈ q.annotations)
    (ha : ∀ a, a ∈ p.axioms ↔ a ∈ q.axioms) :
    p.denote ax ann = q.denote ax ann := by
  simp only [denote, hi, hv, hd, hn, ha]

#print axioms Ontology.denote_id
#print axioms Ontology.denote_congr

end L4Factoidal.OWL.Struct

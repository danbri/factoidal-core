/-
From the finite document representation to OWL 2 Structural
Specification §§2.1 and 3.1, second edition, 11 December 2012.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/

The input consists of parsed syntax trees. This file makes no claim
about a concrete parser, loader or user interface.
-/
import L4Factoidal.OWL.Structure
import L4Factoidal.OWL.StructuralEquivalence

namespace L4Factoidal.OWL.Struct.Ontology
open Structural

/-- Interpret the document collections using structural identities
throughout their nested annotations, axioms and expressions. -/
def structural (o : Ontology) : OntologyDen AxiomId AnnotationId :=
  o.denote axiomId annotationId

/-- Converting the collections to sets before taking structural
identities and taking their images directly give the same result. -/
theorem structural_eq (o : Ontology) : o.structural = ontologyId o.written := rfl

theorem structural_eq_iff (x y : Ontology) :
    x.structural = y.structural ↔
      x.iri = y.iri ∧ x.versionIri = y.versionIri ∧
      (∀ i, i ∈ x.imports ↔ i ∈ y.imports) ∧
      SameElements annotationId (members x.annotations) (members y.annotations) ∧
      SameElements axiomId (members x.axioms) (members y.axioms) :=
  ontologyId_eq_iff x.written y.written

/-- Equal sets of written trees suffice, even if one enumeration
contains repetitions. The converse can fail for permuted operands. -/
theorem structural_of_written {x y : Ontology} (h : x.written = y.written) :
    x.structural = y.structural := congrArg ontologyId h

theorem structural_perm {x y : Ontology}
    (hi : x.iri = y.iri) (hv : x.versionIri = y.versionIri)
    (hd : x.imports.Perm y.imports) (hn : x.annotations.Perm y.annotations)
    (ha : x.axioms.Perm y.axioms) : x.structural = y.structural :=
  denote_congr _ _ hi hv (fun _ => hd.mem_iff) (fun _ => hn.mem_iff) (fun _ => ha.mem_iff)

/-- Two occurrences of structurally equivalent axioms contribute one
member, even if the written trees differ in their nested operand order. -/
theorem structural_duplicate (o : Ontology) {x y : Axiom} (h : axiomId x = axiomId y) :
    structural { o with axioms := x :: y :: o.axioms } =
      structural { o with axioms := y :: o.axioms } := by
  simp only [structural, denote, OntologyDen.mk.injEq, true_and]
  funext a
  simp [h]

#print axioms structural_eq
#print axioms structural_eq_iff
#print axioms structural_perm
#print axioms structural_duplicate

end L4Factoidal.OWL.Struct.Ontology

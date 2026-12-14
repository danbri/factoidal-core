import L4Factoidal.OWL.MappingPropertyCheck

/-! Controls for the final five rows of OWL 2 Mapping Table 16. -/
namespace L4Factoidal.OWL.Mapping.PropertyTests
open L4Factoidal.RDF Struct

private def x : WfIri := ⟨"urn:example:x", rfl⟩
private def y : WfIri := ⟨"urn:example:y", rfl⟩
private def row (p : WfIri) : Triple := ⟨.iri x, p, .iri y⟩
private def marker (k : WfIri) : Triple := ⟨.iri x, rdfType, .iri k⟩
private def onlyX (i : WfIri) := i == x
private def neither (_ : WfIri) := false
private def both (_ : WfIri) := true

-- Neither OWL 1 marker requires x to be an annotation property.
theorem old_class :
    annotationPropertyAxiom neither (marker owlDeprecatedClass) =
      some (.annotationAssertion [] owlDeprecated (.named x)
        (.lit ⟨⟨"true", xsdBoolean, none, none⟩, rfl⟩)) :=
  (annotationPropertyAxiom_iff ..).mpr (.deprecatedClass x)

theorem old_property :
    annotationPropertyAxiom neither (marker owlDeprecatedProperty) = some (deprecatedAxiom x) :=
  (annotationPropertyAxiom_iff ..).mpr (.deprecatedProperty x)

theorem sub :
    annotationPropertyAxiom both (row rdfsSubPropertyOf) = some (.subAnnotationPropertyOf [] x y) :=
  (annotationPropertyAxiom_iff ..).mpr (.subProperty rfl rfl)

theorem domain :
    annotationPropertyAxiom onlyX (row rdfsDomain) = some (.annotationPropertyDomain [] x y) :=
  (annotationPropertyAxiom_iff ..).mpr (.domain rfl)

theorem range :
    annotationPropertyAxiom onlyX (row rdfsRange) = some (.annotationPropertyRange [] x y) :=
  (annotationPropertyAxiom_iff ..).mpr (.range rfl)

-- Both ends of a subproperty row must be declared.
#guard (annotationPropertyAxiom onlyX (row rdfsSubPropertyOf)).isNone
#guard (annotationPropertyAxiom (· == y) (row rdfsSubPropertyOf)).isNone
#guard (annotationPropertyAxiom neither (row rdfsDomain)).isNone
#guard (annotationPropertyAxiom neither (row rdfsRange)).isNone
#guard (annotationPropertyAxiom both (marker owlClass)).isNone
#guard (annotationPropertyAxiom both (marker owlDeprecated)).isNone
#guard (annotationPropertyAxiom both ⟨.bnode "b", rdfType, .iri owlDeprecatedClass⟩).isNone
#guard (annotationPropertyAxiom both ⟨.bnode "b", rdfsDomain, .iri y⟩).isNone
#guard (annotationPropertyAxiom both ⟨.iri x, rdfsRange, .bnode "b"⟩).isNone
#guard (annotationPropertyAxiom both ⟨.iri x, rdfsDomain, .literal (Literal.string "y")⟩).isNone

#print axioms old_class
#print axioms sub
#print axioms range

end L4Factoidal.OWL.Mapping.PropertyTests

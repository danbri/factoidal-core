/-
Logical controls for the single-triple Table 16 patterns. These
examples assume the relevant expression assignments. No parser or
reasoner is used to establish or refute occurrences.
-/
import L4Factoidal.OWL.MappingBinaryAxioms

namespace L4Factoidal.OWL.Mapping.Axioms.BinaryTests
open L4Factoidal.RDF Struct

variable {a : Assignments} {i j : WfIri} {x y : Subject}
    {c d : ClassExpr} {p q : ObjPropExpr} {dr : DataRange}

-- The six declaration rows have no prior assignment side condition.
example : Binary a ⟨typeTriple (.iri i) owlClass, .declaration [] .cls i⟩ :=
  .declaration .cls _
example : Binary a ⟨typeTriple (.iri i) rdfsDatatype, .declaration [] .datatype i⟩ :=
  .declaration .datatype _
example : Binary a ⟨typeTriple (.iri i) owlObjectProperty, .declaration [] .objectProperty i⟩ :=
  .declaration .objectProperty _
example : Binary a ⟨typeTriple (.iri i) owlDatatypeProperty, .declaration [] .dataProperty i⟩ :=
  .declaration .dataProperty _
example : Binary a ⟨typeTriple (.iri i) owlAnnotationProperty, .declaration [] .annotationProperty i⟩ :=
  .declaration .annotationProperty _
example : Binary a ⟨typeTriple (.iri i) owlNamedIndividual, .declaration [] .namedIndividual i⟩ :=
  .declaration .namedIndividual _

-- Two assigned anonymous expressions can be equivalent. In a datatype
-- definition, only the right hand expression may be anonymous.
example (hx : a.CE (.bnode "u") = some c) (hy : a.CE (.bnode "v") = some d) :
    Binary a ⟨⟨.bnode "u", owlEquivalentClass, .bnode "v"⟩, .equivalentClasses [] [c,d]⟩ :=
  .equivalentClasses hx hy

example (hx : a.DR (.iri i) = some (.datatype i)) (hy : a.DR y = some dr) :
    Binary a ⟨⟨.iri i, owlEquivalentClass, y.toTerm⟩, .datatypeDefinition [] i dr⟩ :=
  .datatypeDefinition hx hy

theorem no_anonymous_datatype (s : BNodeId) (t : Term) :
    ¬ Binary a ⟨⟨.bnode s, owlEquivalentClass, t⟩, .datatypeDefinition [] i dr⟩ := by
  intro h
  generalize e : (⟨⟨.bnode s, owlEquivalentClass, t⟩, .datatypeDefinition [] i dr⟩ :
    Occurrence) = r at h
  cases h <;> simp only [Occurrence.mk.injEq, Triple.mk.injEq, reduceCtorEq, false_and, and_false] at e
  case annotationProperty ha => cases ha <;> simp [deprecatedAxiom] at e

example (hx : a.OPE (.bnode "inverse") = some (.inverse i)) (hy : a.OPE y = some q) :
    Binary a ⟨⟨.bnode "inverse", rdfsSubPropertyOf, y.toTerm⟩,
      .subObjectPropertyOf [] (.single (.inverse i)) q⟩ :=
  .subObjectPropertyOf hx hy

example (hx : a.OPE x = some p) (hy : a.OPE y = some q) :
    Binary a ⟨⟨x, owlInverseOf, y.toTerm⟩, .inverseObjectProperties [] p q⟩ :=
  .inverseObjectProperties hx hy

example (hx : a.OPE x = some p) (hy : a.CE y = some c) :
    Binary a ⟨⟨x, rdfsRange, y.toTerm⟩, .objectPropertyRange [] p c⟩ :=
  .objectPropertyRange hx hy

example (hx : a.DPE x = some i) (hy : a.DR y = some dr) :
    Binary a ⟨⟨x, rdfsRange, y.toTerm⟩, .dataPropertyRange [] i dr⟩ :=
  .dataPropertyRange hx hy

-- owl:FunctionalProperty has two distinct rows, depending on the
-- assignment. A direct data property assertion requires a literal.
example (hx : a.OPE x = some p) :
    Binary a ⟨typeTriple x owlFunctionalProperty, .objectPropertyCharacteristic [] .functional p⟩ :=
  .characteristic .functional hx

example (hx : a.DPE x = some i) :
    Binary a ⟨typeTriple x owlFunctionalProperty, .functionalDataProperty [] i⟩ :=
  .functionalDataProperty hx

example (hx : a.OPE x = some p) :
    Binary a ⟨typeTriple x owlInverseFunctionalProperty,
      .objectPropertyCharacteristic [] .inverseFunctional p⟩ :=
  .characteristic .inverseFunctional hx

example (hx : a.DPE (.iri i) = some i) :
    Binary a ⟨⟨.bnode "s", i, .literal (Literal.string "example")⟩,
      .dataPropertyAssertion [] i (.anon "s") (Literal.string "example")⟩ :=
  .dataPropertyAssertion _ _ hx rfl

theorem object_role_no_literal (valid : a.valid) (op : a.OPE (.iri i) = some p)
    (l : WfLiteral) (body : Axiom) : ¬ Binary a ⟨⟨x, i, .literal l⟩, body⟩ := by
  intro h
  obtain ⟨_, _, dp, _⟩ := (literal_iff ..).mp h
  exact (valid (.iri i)).1 ⟨by simp [op], by simp [dp]⟩

theorem no_direction (l : WfLiteral) (hd : l.val.direction ≠ none) (body : Axiom) :
    ¬ Binary a ⟨⟨x, i, .literal l⟩, body⟩ :=
  fun h => hd ((literal_iff ..).mp h).1

-- Neither named nor anonymous individual occurrences need a class
-- assignment in the identity and object property assertion rows.
example : Binary a ⟨⟨.iri i, owlSameAs, .bnode "t"⟩, .sameIndividual [] [.named i, .anon "t"]⟩ :=
  .sameIndividual (.iri i) (.bnode "t")
example (hx : a.OPE (.iri i) = some p) :
    Binary a ⟨⟨.bnode "s", i, .bnode "t"⟩, .objectPropertyAssertion [] p (.anon "s") (.anon "t")⟩ :=
  .objectPropertyAssertion (.bnode "s") (.bnode "t") hx
example (hy : a.CE y = some c) :
    Binary a ⟨⟨.bnode "s", rdfType, y.toTerm⟩, .classAssertion [] c (.anon "s")⟩ :=
  .classAssertion (.bnode "s") hy

-- AP targets of rdfs:domain need no CE assignment.
example (hi : a.AP (.iri i) = some i) :
    Binary a ⟨⟨.iri i, rdfsDomain, .iri j⟩, .annotationPropertyDomain [] i j⟩ :=
  .annotationProperty (.domain hi)
example : Binary a ⟨typeTriple (.iri i) owlDeprecatedProperty, deprecatedAxiom i⟩ :=
  .annotationProperty (.deprecatedProperty i)

theorem no_annotated_body (t : Triple) (ann : Annotation) :
    ¬ Binary a ⟨t, .subClassOf [ann] c d⟩ := by
  intro h
  have impossible : [ann] = [] := h.unannotated
  contradiction

#print axioms no_anonymous_datatype
#print axioms object_role_no_literal
#print axioms no_direction
#print axioms no_annotated_body

end L4Factoidal.OWL.Mapping.Axioms.BinaryTests

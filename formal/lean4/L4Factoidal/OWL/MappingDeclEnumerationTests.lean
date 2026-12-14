import L4Factoidal.OWL.MappingDeclEnumeration

/-! Controls for Table 7 enumeration on post-rewrite graphs. -/
namespace L4Factoidal.OWL.Mapping.DeclEnumerationTests
open L4Factoidal.RDF Struct

private def i : WfIri := ⟨"urn:test:i", rfl⟩
private def j : WfIri := ⟨"urn:test:j", rfl⟩
private def ty (kind : WfIri) := typeTriple (.iri i) kind
private def links (kind : WfIri) := frameList owlAxiom "f" (ty kind)

-- Each ordinary and reified row in isolation. The frame need not
-- be accompanied by the ordinary triple. Both can occur together.
private def rows : List (EntityKind × WfIri) :=
  [(.cls, owlClass), (.datatype, rdfsDatatype), (.objectProperty, owlObjectProperty),
   (.dataProperty, owlDatatypeProperty), (.annotationProperty, owlAnnotationProperty),
   (.namedIndividual, owlNamedIndividual)]

#guard rows.all fun (k, kind) => declarations [ty kind] == [(k, i)]
#guard rows.all fun (k, kind) => declarations (links kind) == [(k, i)]
#guard rows.all fun (k, kind) =>
  declarations ([ty kind, ty kind] ++ (links kind).reverse ++ links kind) == [(k, i)]

-- Each of the four frame triples is essential, and their blank-node
-- subjects must agree.
#guard (links owlClass).all fun t => (declarations ((links owlClass).erase t)).isEmpty
#guard (declarations (typeTriple (.bnode "other") owlAxiom :: (links owlClass).tail)).isEmpty
#guard (declarations (frameList owlAnnotation "f" (ty owlClass))).isEmpty
#guard (declarations (frameList owlAxiom "f" ⟨.iri i, j, .iri owlClass⟩)).isEmpty
#guard (declarations (frameList owlAxiom "f" (typeTriple (.bnode "x") owlClass))).isEmpty
#guard (declarations [typeTriple (.bnode "x") owlClass, ty j, ⟨.iri i, j, .iri owlClass⟩]).isEmpty

-- Only explicit local declarations are enumerated. Table 6 rewriting
-- and Table 9 compatibility checks are independent operations.
#guard (declarations []).isEmpty
#guard (declarations [ty owlOntologyProperty]).isEmpty
#guard declarations (declarationResidualList [ty owlOntologyProperty]) == [(.annotationProperty, i)]
private def mixed := typeTriple (.iri j) owlClass :: links owlNamedIndividual
#guard (declarations mixed).length == 2 && (declarations mixed).contains (.cls, j) &&
  (declarations mixed).contains (.namedIndividual, i)
private def conflict := ty owlClass :: links rdfsDatatype
#guard (declarations conflict).length == 2 && !compatible conflict []
#guard (declarations conflict.reverse).contains (.cls, i) &&
  (declarations conflict.reverse).contains (.datatype, i)

theorem duplicate (t : Triple) (ts : List Triple) :
    (declarations (t :: t :: ts)).Perm (declarations (t :: ts)) :=
  declarations_perm (GraphDen.ofList_duplicate ..)

theorem only_reified : ofDeclarations (declarations (links owlClass)) .cls i := by
  rw [declarations_eq, ← decl_iff]
  decide +kernel

#print axioms duplicate
#print axioms only_reified

end L4Factoidal.OWL.Mapping.DeclEnumerationTests

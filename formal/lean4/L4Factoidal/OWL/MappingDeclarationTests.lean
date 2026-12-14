import L4Factoidal.OWL.MappingDeclarationCheck
import L4Factoidal.OWL.MappingReificationCheck

/-! OWL 2 Mapping §§3.1.2 and 3.2.1. Inputs here start after Table 4. -/
namespace L4Factoidal.OWL.Mapping.DeclarationTests
open L4Factoidal.RDF Struct

private def i : WfIri := ⟨"urn:example:i", rfl⟩
private def j : WfIri := ⟨"urn:example:j", rfl⟩
private def node := Subject.bnode "x"
private def ty := typeTriple (.iri i)

-- Table 5. The removal tests can overlap on the same subject.
#guard (table5List [ty owlOntology]).isEmpty
#guard [owlClass, rdfsDatatype, owlDataRange, owlRestriction].all fun c =>
  !(table5List [ty c, ty rdfsClass]).contains (ty rdfsClass)
#guard !(table5List [ty owlRestriction, ty rdfsClass, ty owlClass]).contains (ty owlClass)
#guard (table5List [ty rdfsClass, typeTriple node owlClass]).contains (ty rdfsClass)
#guard [owlObjectProperty, owlFunctionalProperty, owlInverseFunctionalProperty,
    owlTransitiveProperty, owlDatatypeProperty, owlAnnotationProperty, owlOntologyProperty].all
  fun c => !(table5List [ty c, ty rdfProperty]).contains (ty rdfProperty)

private def listType := typeTriple node rdfList
private def link : Triple := ⟨node, rdfRest, .iri rdfNil⟩
private def head : Triple := ⟨node, rdfFirst, .iri i⟩
#guard !(table5List [link, listType, head]).contains listType
#guard (table5List [listType, head]).contains listType
#guard (table5List [link, listType, {head with o := .literal (Literal.string "v")}]).contains listType

-- Table 6 is a separate phase. A new object declaration does not
-- restart Table 5, which has no symmetric property row.
private def sym := declarationResidualList [ty rdfProperty, ty owlSymmetricProperty]
#guard sym.contains (ty rdfProperty)
#guard sym.contains (ty owlObjectProperty)
#guard [owlInverseFunctionalProperty, owlTransitiveProperty, owlSymmetricProperty].all fun c =>
  let ys := declarationResidualList [ty c]
  ys.contains (ty c) && decl ys .objectProperty i
#guard !decl (declarationResidualList [ty owlFunctionalProperty]) .objectProperty i
#guard !(table6List [typeTriple node owlSymmetricProperty]).contains (typeTriple node owlObjectProperty)
#guard (table6List [typeTriple node owlOntologyProperty]).contains (typeTriple node owlOntologyProperty)

private def legacy := [ty rdfProperty, ty owlOntologyProperty]
#guard !(declarationResidualList legacy).contains (ty rdfProperty)
#guard !(declarationResidualList legacy).contains (ty owlOntologyProperty)
#guard decl (declarationResidualList legacy) .annotationProperty i

-- All twelve Table 7 rows, including isolated reification frames.
private def pairs : List (EntityKind × WfIri) :=
  [(.cls, owlClass), (.datatype, rdfsDatatype), (.objectProperty, owlObjectProperty),
   (.dataProperty, owlDatatypeProperty), (.annotationProperty, owlAnnotationProperty),
   (.namedIndividual, owlNamedIndividual)]
private def links (kind : WfIri) := frameList owlAxiom "x" (ty kind)
#guard pairs.all fun (k, c) => decl [ty c] k i && decl (links c) k i
#guard !decl (links owlClass) .datatype i
#guard !decl (links owlClass) .cls j
#guard !decl (links owlClass).tail .cls i
#guard !decl (frameList owlAnnotation "x" (ty owlClass)) .cls i
#guard !decl (frameList owlAxiom "x" ⟨.iri i, j, .iri owlClass⟩) .cls i
#guard !decl [typeTriple node owlClass] .cls i

-- Table 9 admits cross-category punning and forbids all four conflicts.
#guard compatible [ty owlNamedIndividual, ty owlClass, ty owlObjectProperty] []
#guard compatible ((links owlClass).reverse ++ links owlClass) [(.cls, i), (.cls, i)]
#guard !compatible [ty owlObjectProperty, ty owlDatatypeProperty] []
#guard !compatible [ty owlAnnotationProperty] [(.objectProperty, i)]
#guard !compatible [] [(.dataProperty, i), (.annotationProperty, i)]
#guard !compatible (links owlClass) [(.datatype, i)]
#guard !compatible [typeTriple (.iri xsdInteger) owlClass] []
#guard !compatible [] [(.dataProperty, rdfsLabel)]
#guard ((initialMaps [ty owlNamedIndividual] []).CE (.iri i)).isNone
#guard ((initialMaps [] [(.objectProperty, i)]).OPE (.iri i)).isSome
#guard (initialMaps [] []).AP (.iri rdfsLabel) == some rdfsLabel
#guard ((initialMaps [] []).DR (.iri xsdInteger)).isSome
#guard ((initialMaps [ty owlClass] []).CE node).isNone

theorem legacy_annotation : Decl (declarationResidual (.ofList legacy)) .annotationProperty i := by
  rw [← declarationResidualList_eq, ← decl_iff]
  decide +kernel

theorem reified_class : Decl (.ofList (links owlClass)) .cls i :=
  (decl_iff ..).mp (by decide +kernel)

theorem imported_conflict : ¬ Compatible (AllDecl (.ofList (links owlClass))
    (ofDeclarations [(.datatype, i)])) :=
  mt (compatible_iff ..).mpr (by decide +kernel)

theorem duplicates (t : Triple) (xs : List Triple) :
    decl (declarationResidualList (t :: t :: xs)) = decl (declarationResidualList (t :: xs)) :=
  decl_congr (declarationResidualList_congr (GraphDen.ofList_duplicate ..))

#print axioms legacy_annotation
#print axioms reified_class
#print axioms imported_conflict
#print axioms duplicates

end L4Factoidal.OWL.Mapping.DeclarationTests

/-
OWL 2 RDF-Based Semantics (2012), Tables 5.1–5.3.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Retain the collection interpretation while typing the selected
numbers as lower bounds, paired bounds or exact counts. No qualified cardinality
predicate or owl:onClass is reassigned in this interpretation.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumVocabulary
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassListVocabulary

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.MinimumRole
open L4Factoidal.RDF RL VocabularyTables
open MaximumRole (Numbers Layout)
variable {M : Family} (n : Numbers M) (lit : WfLiteral → U M)

inductive Spelling where
  | lower | exactCount | bounds
  deriving DecidableEq

def spelling : Spelling :=
  match n.layout with
  | .exactCount => .exactCount
  | .unit => if n.paired then .bounds else .exactCount
  | _ => .lower

private def choice (k : Spelling) (u : WfIri) : Option Point :=
  if u.val.toByteArray.data.toList[21]? != some 50 then none else
  if u == owlRestriction then some (cc 0) else
  if u == owlOnProperty then some (pp 15) else
  if u == owlMaxCardinality then (if k = .bounds then some (pp 17) else none) else
  if u == owlMinCardinality then (if k = .exactCount then none else some (pp 17)) else
  if u == owlCardinality then (if k = .exactCount then some (pp 17) else none) else none

def denote (k : Spelling) (u : WfIri) : U M :=
  match choice k u with
  | some i => .base i
  | none => ClassList.denote u

private abbrev usingNames (k : Spelling) : RDF.Interp :=
  { ClassList.interp lit with iIri := denote k, iext := MaximumRole.extension n }

abbrev interp : RDF.Interp := usingNames n lit (spelling n)

theorem fixed_data {k : Spelling} {u : WfIri} (h : u ∈ datatypeNames ∨ u ∈ facetNames) :
    denote (M := M) k u = name u := by
  have all : ∀ u ∈ datatypeNames ++ facetNames, choice k u = none := by cases k <;> decide +kernel
  rw [denote,all u (List.mem_append.mpr h)]
  exact ClassList.fixed_data h

open Spec2004

theorem fixed_rdf {k : Spelling} {u : WfIri} (h : rdfVocabulary u ∨ rdfsVocabulary u) :
    denote (M := M) k u = ClassList.denote u := by
  rw [denote,choice,if_pos (bne_iff_ne.mpr (MaximumRole.rdfByte h))]

local notation "I" => model M lit
local notation "J" => interp n lit

private theorem classes (h : Classes (ClassList.interp lit)) : Classes J :=
  ⟨h.allDifferent, h.allDisjointClasses, h.allDisjointProperties, h.annotation,
   h.annotationProperty, h.asymmetricProperty, h.axiomClass, h.rdfsClassMember, h.cls,
   h.dataRange, h.datatype, h.datatypeProperty, h.deprecatedClass, h.deprecatedProperty,
   h.functionalProperty, h.inverseFunctionalProperty, h.irreflexiveProperty, h.literal,
   h.namedIndividual, h.negativePropertyAssertion, h.nothing, h.objectProperty, h.ontology,
   h.ontologyProperty, h.property, h.reflexiveProperty, h.resource,
   ⟨h.rdfsClassMember,fun _ h => h⟩, h.symmetricProperty, h.thing, h.transitiveProperty⟩

/-- Collection rows retain their old interpretation. The typing of
the same property extension at owl:maxQualifiedCardinality in the other model
supplies the bound on each selected predicate. -/
private theorem propertyTypes (c : Classes I) (base : Properties I)
    (l : Properties (ClassList.interp lit)) (h : Properties (MaximumRole.interp n lit)) :
    Properties J := by
  have exactType (k : Spelling) : VocabularyTables.Property (usingNames n lit k)
      owlCardinality RDFS.rdfProperty owlRestriction xsdNonNegativeInteger := by
    cases k with
    | lower | bounds => exact h.cardinality
    | exactCount => exact h.maxQualifiedCardinality
  have minType (k : Spelling) : VocabularyTables.Property (usingNames n lit k)
      owlMinCardinality RDFS.rdfProperty owlRestriction xsdNonNegativeInteger := by
    cases k with
    | lower | bounds => exact h.maxQualifiedCardinality
    | exactCount => exact h.minCardinality
  have maxType (k : Spelling) : VocabularyTables.Property (usingNames n lit k)
      owlMaxCardinality RDFS.rdfProperty owlRestriction xsdNonNegativeInteger := by
    cases k with
    | lower | exactCount => exact MaximumRole.relax lit c base.maxCardinality
    | bounds => exact h.maxQualifiedCardinality
  exact ⟨h.allValuesFrom, h.annotatedProperty, h.annotatedSource, h.annotatedTarget,
   h.assertionProperty, h.backwardCompatibleWith, h.bottomDataProperty, h.bottomObjectProperty,
   exactType (spelling n), h.comment, h.complementOf, h.datatypeComplementOf, h.deprecated,
   h.differentFrom, l.disjointUnionOf, h.disjointWith, l.distinctMembers, h.equivalentClass,
   h.equivalentProperty, l.hasKey, h.hasSelf, h.hasValue, h.imports, h.incompatibleWith,
   l.intersectionOf, h.inverseOf, h.isDefinedBy, h.label, maxType (spelling n),
   MaximumRole.relax lit c base.maxQualifiedCardinality, l.members, minType (spelling n),
   h.minQualifiedCardinality, MaximumRole.relax lit c base.onClass, h.onDataRange,
   h.onDatatype, l.oneOf, h.onProperty, h.priorVersion, l.propertyChainAxiom,
   h.propertyDisjointWith, h.qualifiedCardinality, h.sameAs, h.seeAlso,
   h.someValuesFrom, h.sourceIndividual, h.targetIndividual, h.targetValue, h.topDataProperty,
   h.topObjectProperty, l.unionOf, h.versionInfo, h.versionIRI, l.withRestrictions⟩

theorem vocabulary (multiple : Bool) : VocabularyTables J multiple := by
  have h := Expanded.vocabulary lit multiple
  have l := ClassList.vocabulary lit multiple
  have v := MaximumRole.vocabulary n lit multiple
  refine ⟨⟨v.parts.datatype,v.parts.dataProperty,v.parts.ontologyProperty,v.parts.annotationProperty⟩,
    classes n lit l.classes, propertyTypes n lit h.classes h.properties l.properties v.properties,
    ?_,?_,fun ok => MaximumRole.relax lit h.classes (q := owlOnProperties)
      (t := RDFS.rdfsResource) (l.onPropertiesTyping ok)⟩
  · intro u mem
    have eq : (J).iIri u = (I).iIri u := fixed_data (.inl mem)
    unfold Member
    rw [eq]
    exact h.datatypes u mem
  · intro u mem
    have eq : (J).iIri u = (I).iIri u := fixed_data (.inr mem)
    unfold Member
    rw [eq]
    exact h.facets u mem

#print axioms fixed_data
#print axioms fixed_rdf
#print axioms vocabulary
end L4Factoidal.OWL.RdfBased.Model.Expanded.MinimumRole

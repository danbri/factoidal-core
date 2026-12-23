/-
OWL 2 RDF-Based Semantics §§4.4, 5.1–5.3 (2012).
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

One interpretation of the ontology vocabulary. The expanded model
already has IX = IR and IOAP = IP. We may therefore take IOXP = IP
and let the five ontology properties denote the top object property.
These choices are local to the model. In particular, the truth of an
owl:imports triple here says nothing about the contents of another graph.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.Vocabulary
import L4Factoidal.RDF.Spec2004

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.Ontology
open L4Factoidal.RDF RL VocabularyTables

variable {M : Family} (lit : WfLiteral → U M)

/-- The byte test skips comparisons outside the OWL namespace.
Every positive choice requires an exact name match. -/
private def choice (u : WfIri) : Option Point :=
  if u.val.toByteArray.data.toList[21]? != some 50 then none else
  if u == owlOntologyProperty then some (cc 1) else
  if u == owlBackwardCompatibleWith || u == owlImports || u == owlIncompatibleWith ||
      u == owlPriorVersion || u == owlVersionIRI then some (pp 13)
  else none

def denote (u : WfIri) : U M :=
  match choice u with
  | some pt => .base pt
  | none => name u

abbrev interp : RDF.Interp := { model M lit with iIri := denote }

theorem fixed_data {u : WfIri} (h : u ∈ datatypeNames ∨ u ∈ facetNames) :
    denote (M := M) u = name u := by
  have all : ∀ u ∈ datatypeNames ++ facetNames, choice u = none := by decide +kernel
  rw [denote,all u (List.mem_append.mpr h)]

open Spec2004

theorem fixed_rdf {u : WfIri} (h : rdfVocabulary u ∨ rdfsVocabulary u) :
    denote (M := M) u = name u := by
  have all : ∀ u ∈ Spec2004.rdfNames ++ rdfsNames, choice u = none := by decide +kernel
  have same : choice u = none := by
    rcases h with (fixed | ⟨n,eq,_⟩) | schema
    · exact all u (List.mem_append_left _ fixed)
    · have byte : u.val.toByteArray.data.toList[21]? ≠ some 50 := by
        rw [eq,rdfMemberIriStr,String.toByteArray_append,ByteArray.data_append,
          Array.toList_append,List.getElem?_append_left (by decide +kernel)]
        decide +kernel
      rw [choice,if_pos (bne_iff_ne.mpr byte)]
    · exact all u (List.mem_append_right _ schema)
  rw [denote,same]

local notation "I" => model M lit
local notation "J" => interp lit

theorem ontology (x : U M) : icext J x ((J).iIri owlOntology) :=
  (Expanded.vocabulary lit false).classes.thing.2 x

private theorem parts (h : Parts I) : Parts J where
  datatype := h.datatype
  dataProperty := h.dataProperty
  ontologyProperty _ hp := ⟨hp,fun x y _ => ⟨ontology lit x,ontology lit y⟩⟩
  annotationProperty := h.annotationProperty

private theorem classes (h : Classes I) : Classes J :=
  ⟨h.allDifferent, h.allDisjointClasses, h.allDisjointProperties, h.annotation,
   h.annotationProperty, h.asymmetricProperty, h.axiomClass, h.rdfsClassMember, h.cls,
   h.dataRange, h.datatype, h.datatypeProperty, h.deprecatedClass, h.deprecatedProperty,
   h.functionalProperty, h.inverseFunctionalProperty, h.irreflexiveProperty, h.literal,
   h.namedIndividual, h.negativePropertyAssertion, h.nothing, h.objectProperty, h.ontology,
   h.property, h.property, h.reflexiveProperty, h.resource, h.restriction,
   h.symmetricProperty, h.thing, h.transitiveProperty⟩

private theorem propertyTypes (h : Properties I) : Properties J := by
  have link : VocabularyTables.Property J owlImports owlOntologyProperty owlOntology owlOntology :=
    ⟨h.topObjectProperty.1,fun x y _ => ⟨ontology lit x,ontology lit y⟩⟩
  have version : VersionProperty J owlBackwardCompatibleWith := ⟨link,h.topObjectProperty.1⟩
  exact ⟨h.allValuesFrom, h.annotatedProperty, h.annotatedSource, h.annotatedTarget,
    h.assertionProperty, version, h.bottomDataProperty, h.bottomObjectProperty,
    h.cardinality, h.comment, h.complementOf, h.datatypeComplementOf, h.deprecated,
    h.differentFrom, h.disjointUnionOf, h.disjointWith, h.distinctMembers, h.equivalentClass,
    h.equivalentProperty, h.hasKey, h.hasSelf, h.hasValue, link, version,
    h.intersectionOf, h.inverseOf, h.isDefinedBy, h.label, h.maxCardinality,
    h.maxQualifiedCardinality, h.members, h.minCardinality, h.minQualifiedCardinality, h.onClass,
    h.onDataRange, h.onDatatype, h.oneOf, h.onProperty, version, h.propertyChainAxiom,
    h.propertyDisjointWith, h.qualifiedCardinality, h.sameAs, h.seeAlso, h.someValuesFrom,
    h.sourceIndividual, h.targetIndividual, h.targetValue, h.topDataProperty, h.topObjectProperty,
    h.unionOf, h.versionInfo, link, h.withRestrictions⟩

theorem vocabulary (multiple : Bool) : VocabularyTables J multiple := by
  have h := Expanded.vocabulary lit multiple
  refine ⟨parts lit h.parts,classes lit h.classes,propertyTypes lit h.properties,
    ?_,?_,h.onPropertiesTyping⟩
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

#print axioms fixed_rdf
#print axioms fixed_data
#print axioms ontology
#print axioms vocabulary
end L4Factoidal.OWL.RdfBased.Model.Expanded.Ontology

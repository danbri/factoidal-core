/-
OWL 2 RDF-Based Semantics §§4.4, 5.1–5.3 (2012).
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

An interpretation with IX = ∅. Assign owl:Ontology the denotation of
owl:Nothing, leaving the ontology property class and each property
unchanged. Table 5.1 requires every ontology property to have empty
extension under this choice. This includes unnamed properties.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.Vocabulary
import L4Factoidal.OWL.RdfBased.Model.Expanded.TableEdges
import L4Factoidal.RDF.Spec2004

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.NoOntology
open L4Factoidal.RDF RL VocabularyTables

variable {M : Family} (lit : WfLiteral → U M)

/-- The byte test skips comparisons outside the OWL namespace.
Every positive choice requires an exact name match. -/
private def choice (u : WfIri) : Option Point :=
  if u.val.toByteArray.data.toList[21]? != some 50 then none else
  if u == owlOntology then some (cc 5) else none

def denote (u : WfIri) : U M :=
  match choice u with
  | some pt => .base pt
  | none => name u

abbrev interp : RDF.Interp := { model M lit with iIri := denote }

/-- Model construction.
Says: the new assignment agrees on datatype and facet names.
Does not say: this determines every IRI denotation. -/
theorem fixed_data {u : WfIri} (h : u ∈ datatypeNames ∨ u ∈ facetNames) :
    denote (M := M) u = name u := by
  have all : ∀ u ∈ datatypeNames ++ facetNames, choice u = none := by decide +kernel
  rw [denote,all u (List.mem_append.mpr h)]

open Spec2004

/-- Model construction.
Says: all RDF and RDFS names, including numbered properties, keep their denotations.
Does not say: the result extends to all OWL names. -/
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

/-- Model construction.
Says: no element belongs to the extension of owl:Ontology in this interpretation.
Does not say: OWL requires that class to be empty. -/
theorem no_ontology (x : U M) : ¬ icext J x ((J).iIri owlOntology) :=
  (Expanded.vocabulary lit false).classes.nothing.2 x

/-- Model construction.
Says: the sole ontology property has empty extension, so Table 5.1 still holds.
Does not say: every OWL interpretation has only one ontology property. -/
private theorem parts (h : Parts I) : Parts J where
  datatype := h.datatype
  dataProperty := h.dataProperty
  ontologyProperty p hp := by
    refine ⟨(h.ontologyProperty p hp).1,?_⟩
    have single : ∀ i : Point, Mem (ext 7) i → i = pp 24 := by
      unfold Mem
      decide +kernel
    have eq := single (tag p) ((classOf lit 7 p).mp hp)
    have pinP : p = prop 24 := pin eq (by rw [eq]; decide)
    rw [pinP]
    exact fun x y edge => (no_link lit x y edge).elim
  annotationProperty := h.annotationProperty

/-- Model construction.
Says: the empty class is an admissible denotation of owl:Ontology in Table 5.2.
Does not say: the term owl:Ontology is undefined. -/
private theorem classes (h : Classes I) : Classes J :=
  ⟨h.allDifferent, h.allDisjointClasses, h.allDisjointProperties, h.annotation,
   h.annotationProperty, h.asymmetricProperty, h.axiomClass, h.rdfsClassMember, h.cls,
   h.dataRange, h.datatype, h.datatypeProperty, h.deprecatedClass, h.deprecatedProperty,
   h.functionalProperty, h.inverseFunctionalProperty, h.irreflexiveProperty, h.literal,
   h.namedIndividual, h.negativePropertyAssertion, h.nothing, h.objectProperty, h.nothing.1,
   h.ontologyProperty, h.property, h.reflexiveProperty, h.resource, h.restriction,
   h.symmetricProperty, h.thing, h.transitiveProperty⟩

/-- Model construction.
Says: the five ontology links satisfy their domain and range constraints vacuously.
Does not say: ontology links must always be absent. -/
private theorem propertyTypes (h : Properties I) : Properties J := by
  have link : VocabularyTables.Property J owlImports owlOntologyProperty owlOntology owlOntology :=
    ⟨h.imports.1,fun x y edge => (no_link lit x y edge).elim⟩
  have version : VersionProperty J owlBackwardCompatibleWith := ⟨link,h.backwardCompatibleWith.2⟩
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

/-- Model construction.
Says: this assignment satisfies Tables 5.1–5.3 under either tuple option.
Does not say: vocabulary conditions alone imply all the OWL semantic conditions. -/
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
#print axioms no_ontology
#print axioms parts
#print axioms classes
#print axioms propertyTypes
#print axioms vocabulary
end L4Factoidal.OWL.RdfBased.Model.Expanded.NoOntology

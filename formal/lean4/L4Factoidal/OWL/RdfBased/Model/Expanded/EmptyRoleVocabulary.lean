/-
OWL 2 RDF-Based Semantics Tables 5.1–5.3. The two models use the
empty property in different restrictions. In value mode owl:hasValue
shares its extension with owl:onProperty. In universal mode
owl:allValuesFrom shares its extension with owl:equivalentClass.
The original negative assertion and data property classes are retained.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.EmptyRole
import L4Factoidal.OWL.RdfBased.Model.Expanded.Vocabulary
import L4Factoidal.RDF.Spec2004

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.EmptyRole
open L4Factoidal.RDF RL VocabularyTables
variable (k : Mode) {M : Family} (lit : WfLiteral → U M)

private def choice (u : WfIri) : Option Point :=
  if u.val.toByteArray.data.toList[21]? != some 50 then none else
  if u == owlRestriction then some (cc 0) else
  if u == owlOnProperty then some (pp 15) else
  if u == owlHasValue then
    match k with
    | .value => some (pp 15)
    | .universal => none
  else if u == owlAllValuesFrom then
    match k with
    | .value => none
    | .universal => some (pp 6)
  else none

def denote (u : WfIri) : U M :=
  match choice k u with
  | some i => .base i
  | none => name u

abbrev interp : RDF.Interp :=
  { model M lit with iIri := denote k, iext := extension k }

theorem fixed_data {u : WfIri} (h : u ∈ datatypeNames ∨ u ∈ facetNames) :
    denote (M := M) k u = name u := by
  have all : ∀ u ∈ datatypeNames ++ facetNames, choice k u = none := by
    cases k <;> decide +kernel
  rw [denote,all u (List.mem_append.mpr h)]

open Spec2004

theorem fixed_rdf {u : WfIri} (h : rdfVocabulary u ∨ rdfsVocabulary u) :
    denote (M := M) k u = name u := by
  have all : ∀ u ∈ Spec2004.rdfNames ++ rdfsNames, choice k u = none := by
    cases k <;> decide +kernel
  have same : choice k u = none := by
    rcases h with (fixed | ⟨n,eq,_⟩) | schema
    · exact all u (List.mem_append_left _ fixed)
    · have byte : u.val.toByteArray.data.toList[21]? ≠ some 50 := by
        rw [eq,rdfMemberIriStr,String.toByteArray_append,ByteArray.data_append,
          Array.toList_append,List.getElem?_append_left (by decide +kernel)]
        decide +kernel
      rw [choice.eq_def,if_pos (bne_iff_ne.mpr byte)]
    · exact all u (List.mem_append_right _ schema)
  rw [denote,same]

local notation "I" => model M lit
local notation "J" => interp k lit

theorem typed {r x y : U M} (h : extension k r x y) : IP r := by
  unfold extension at h
  split at h
  · rename_i e
    exact (show Mem (ext 1) (tag r) from e.symm ▸ (by unfold Mem; decide +kernel : Mem (ext 1) (pp 21)))
  split at h
  · rename_i e
    exact (show Mem (ext 1) (tag r) from e.symm ▸ (by unfold Mem; decide +kernel : Mem (ext 1) (pp 2)))
  split at h
  · rename_i e
    exact (show Mem (ext 1) (tag r) from e.symm ▸ (by unfold Mem; decide +kernel : Mem (ext 1) (pp 15)))
  exact edge_ip (fun _ => nil) h

theorem original {x : U M} (h : member 6 x ∨ member 7 x) :
    extension k x = relation x := by
  have cert : ∀ i : Point, Mem (ext 6) i ∨ Mem (ext 7) i →
      i ≠ pp 21 ∧ i ≠ pp 2 ∧ i ≠ pp 15 := by unfold Mem; decide +kernel
  obtain ⟨a,b,c⟩ := cert (tag x) h
  funext s t
  rw [extension,if_neg a,if_neg b,if_neg c]

private theorem parts (h : Parts I) : Parts J where
  datatype := h.datatype
  annotationProperty := h.annotationProperty
  dataProperty p hp := by
    have eq := original k (.inl ((classOf lit 6 p).mp hp))
    have row := h.dataProperty p hp
    exact ⟨row.1,fun x y e => row.2 x y (by change relation p x y; rw [← eq]; exact e)⟩
  ontologyProperty p hp := by
    have eq := original k (.inr ((classOf lit 7 p).mp hp))
    have row := h.ontologyProperty p hp
    exact ⟨row.1,fun x y e => row.2 x y (by change relation p x y; rw [← eq]; exact e)⟩

private theorem classes (h : Classes I) : Classes J :=
  ⟨h.allDifferent, h.allDisjointClasses, h.allDisjointProperties, h.annotation,
   h.annotationProperty, h.asymmetricProperty, h.axiomClass, h.rdfsClassMember, h.cls,
   h.dataRange, h.datatype, h.datatypeProperty, h.deprecatedClass, h.deprecatedProperty,
   h.functionalProperty, h.inverseFunctionalProperty, h.irreflexiveProperty, h.literal,
   h.namedIndividual, h.negativePropertyAssertion, h.nothing, h.objectProperty, h.ontology,
   h.ontologyProperty, h.property, h.reflexiveProperty, h.resource,
   ⟨h.rdfsClassMember,fun _ h => h⟩, h.symmetricProperty, h.thing, h.transitiveProperty⟩

/-- A domain bound by the old restriction class is also bound by
rdfs:Class, the denotation of owl:Restriction in the new assignment. -/
private theorem relax (c : Classes I) {q t : WfIri}
    (h : VocabularyTables.Property I q RDFS.rdfProperty owlRestriction t) :
    VocabularyTables.Property I q RDFS.rdfProperty RDFS.rdfsClass t := by
  refine ⟨h.1,fun x y xy => ?_⟩
  have both := h.2 x y xy
  exact ⟨c.restriction.2 x both.1,both.2⟩

private theorem propertyTypes (c : Classes I) (h : Properties I) : Properties J := by
  have onP : VocabularyTables.Property J owlOnProperty RDFS.rdfProperty owlRestriction
      RDFS.rdfProperty := by
    refine ⟨(ip lit (prop 15)).mpr ⟨.inl 15,rfl⟩,?_⟩
    intro x y xy
    obtain ⟨rfl,rfl⟩ := (link k x y).mp xy
    refine ⟨?_,h.bottomObjectProperty.1⟩
    cases k with
    | value => exact c.nothing.1
    | universal => exact c.thing.1
  have value : VocabularyTables.Property J owlHasValue RDFS.rdfProperty owlRestriction
      RDFS.rdfsResource := by
    cases k with
    | value => exact ⟨onP.1,fun x y e => ⟨(onP.2 x y e).1,c.resource.2 y⟩⟩
    | universal => exact relax lit c h.hasValue
  have universal : VocabularyTables.Property J owlAllValuesFrom RDFS.rdfProperty owlRestriction
      RDFS.rdfsClass := by
    cases k with
    | value => exact relax lit c h.allValuesFrom
    | universal => exact h.equivalentClass
  have targetRow : VocabularyTables.Property J owlTargetIndividual RDFS.rdfProperty
      owlNegativePropertyAssertion RDFS.rdfsResource :=
    ⟨h.targetIndividual.1,fun x y _ => ⟨c.thing.2 x,c.resource.2 y⟩⟩
  exact ⟨universal, h.annotatedProperty, h.annotatedSource, h.annotatedTarget,
    h.assertionProperty, h.backwardCompatibleWith, h.bottomDataProperty, h.bottomObjectProperty,
    relax lit c h.cardinality, h.comment, h.complementOf, h.datatypeComplementOf, h.deprecated,
    h.differentFrom, h.disjointUnionOf, h.disjointWith, h.distinctMembers, h.equivalentClass,
    h.equivalentProperty, h.hasKey, relax lit c h.hasSelf, value, h.imports, h.incompatibleWith,
    h.intersectionOf, h.inverseOf, h.isDefinedBy, h.label, relax lit c h.maxCardinality,
    relax lit c h.maxQualifiedCardinality, h.members, relax lit c h.minCardinality,
    relax lit c h.minQualifiedCardinality, relax lit c h.onClass, relax lit c h.onDataRange,
    h.onDatatype, h.oneOf, onP, h.priorVersion, h.propertyChainAxiom,
    h.propertyDisjointWith, relax lit c h.qualifiedCardinality, h.sameAs, h.seeAlso,
    relax lit c h.someValuesFrom, h.sourceIndividual, targetRow, h.targetValue, h.topDataProperty,
    h.topObjectProperty, h.unionOf, h.versionInfo, h.versionIRI, h.withRestrictions⟩

theorem vocabulary (multiple : Bool) : VocabularyTables J multiple := by
  have h := Expanded.vocabulary lit multiple
  refine ⟨parts k lit h.parts,
    classes k lit h.classes,propertyTypes k lit h.classes h.properties,?_,?_,
    fun ok => relax lit h.classes (h.onPropertiesTyping ok)⟩
  · intro u mem
    have eq : (J).iIri u = (I).iIri u := fixed_data k (.inl mem)
    unfold Member
    rw [eq]
    exact h.datatypes u mem
  · intro u mem
    have eq : (J).iIri u = (I).iIri u := fixed_data k (.inr mem)
    unfold Member
    rw [eq]
    exact h.facets u mem

#print axioms typed
#print axioms fixed_data
#print axioms fixed_rdf
#print axioms vocabulary
end L4Factoidal.OWL.RdfBased.Model.Expanded.EmptyRole

/-
OWL 2 RDF-Based Semantics (2012), Tables 5.1–5.3.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Both maximum predicates have the same extension, with values drawn
from the specified nonnegative integer space. This is a typing proof
only. The restriction conditions are checked separately.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumRole
import L4Factoidal.OWL.RdfBased.Model.Expanded.Vocabulary
import L4Factoidal.RDF.Spec2004

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumRole
open L4Factoidal.RDF RL VocabularyTables
variable {M : Family} (n : Numbers M) (lit : WfLiteral → U M)

private def choice (u : WfIri) : Option Point :=
  if u.val.toByteArray.data.toList[21]? != some 50 then none else
  if u == owlRestriction then some (cc 0) else
  if u == owlOnProperty then some (pp 15) else
  if u == owlOnClass then some (pp 6) else
  if u == owlMaxCardinality || u == owlMaxQualifiedCardinality then some (pp 17) else none

def denote (u : WfIri) : U M :=
  match choice u with
  | some i => .base i
  | none => name u

abbrev interp : RDF.Interp :=
  { model M lit with iIri := denote, iext := extension n }

theorem fixed_data {u : WfIri} (h : u ∈ datatypeNames ∨ u ∈ facetNames) :
    denote (M := M) u = name u := by
  have all : ∀ u ∈ datatypeNames ++ facetNames, choice u = none := by decide +kernel
  rw [denote,all u (List.mem_append.mpr h)]

open Spec2004

/-- The final year digit in the RDF and RDFS namespaces differs
from the corresponding byte of the OWL namespace, including for all
RDF container membership properties. -/
theorem rdfByte {u : WfIri} (h : rdfVocabulary u ∨ rdfsVocabulary u) :
    u.val.toByteArray.data.toList[21]? ≠ some 50 := by
  have all : ∀ u ∈ Spec2004.rdfNames ++ rdfsNames,
      u.val.toByteArray.data.toList[21]? ≠ some 50 := by decide +kernel
  rcases h with (fixed | ⟨n,eq,_⟩) | schema
  · exact all u (List.mem_append_left _ fixed)
  · rw [eq,rdfMemberIriStr,String.toByteArray_append,ByteArray.data_append,
      Array.toList_append,List.getElem?_append_left (by decide +kernel)]
    decide +kernel
  · exact all u (List.mem_append_right _ schema)

theorem fixed_rdf {u : WfIri} (h : rdfVocabulary u ∨ rdfsVocabulary u) :
    denote (M := M) u = name u := by
  rw [denote,choice,if_pos (bne_iff_ne.mpr (rdfByte h))]

local notation "I" => model M lit
local notation "J" => interp n lit

/-- All data properties still have literal values as objects. This
includes the modified property and all the facet properties. -/
private theorem parts (c : Classes I) (h : Parts I) : Parts J where
  datatype := h.datatype
  annotationProperty := h.annotationProperty
  dataProperty p hp := by
    have typed := (h.dataProperty p hp).1
    obtain ⟨q,rfl⟩ := (ip lit p).mp typed
    have kind : Mem (ext 6) (pp (index q)) := by
      have hit := (classOf lit 6 _).mp hp
      rwa [member,tag_property] at hit
    have cert : ∀ u : Layout, ∀ r : Pred, Mem (ext 6) (pp r) →
        below (high u r) (cols (cc 2).val) = true := by
      intro u
      cases u <;> unfold Mem <;> decide +kernel
    refine ⟨typed,fun x y e => (classOf lit 2 y).mpr ?_⟩
    exact (cols_iff 2 _ _).mp (below_at (cert n.layout _ kind) _ (upper n (q := q) e))
  ontologyProperty p hp :=
    ⟨(h.ontologyProperty p hp).1,fun x y _ =>
      ⟨c.thing.2 x,c.thing.2 y⟩⟩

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
theorem relax (c : Classes I) {q t : WfIri}
    (h : VocabularyTables.Property I q RDFS.rdfProperty owlRestriction t) :
    VocabularyTables.Property I q RDFS.rdfProperty RDFS.rdfsClass t := by
  refine ⟨h.1,fun x y xy => ?_⟩
  have both := h.2 x y xy
  exact ⟨c.restriction.2 x both.1,both.2⟩

/-- Table 5.3 requires all selected values to be actual
members of the datatype, even when they project to one sample point. -/
private theorem source_class (c : Classes I) :
    icext J (cls (restrictionClass n.layout)) ((J).iIri owlRestriction) := by
  cases n.layout with
  | maximum | minimum | unit => exact c.thing.1
  | exactCount => exact c.nothing.1

private theorem bound_types (c : Classes I) :
    VocabularyTables.Property J owlMaxCardinality RDFS.rdfProperty owlRestriction
      xsdNonNegativeInteger := by
  refine ⟨(ip lit (prop 17)).mpr ⟨.inl 17,rfl⟩,?_⟩
  intro x y xy
  obtain ⟨a,rfl,rfl,ha⟩ := (selected n x y).mp xy
  refine ⟨?_,?_⟩
  · rw [owner]
    split
    · exact c.nothing.1
    · exact source_class n lit c
  have mem : xsdNonNegativeInteger ∈ datatypeNames := by decide +kernel
  have e : (J).iIri xsdNonNegativeInteger = U.dt xsdNonNegativeInteger :=
    (fixed_data (.inl mem)).trans (name_datatype mem)
  rw [e]
  apply (icext_iff lit _ _).mpr
  exact ⟨a,rfl,allowed_space n ha⟩

private theorem propertyTypes (c : Classes I) (h : Properties I) : Properties J := by
  have onP : VocabularyTables.Property J owlOnProperty RDFS.rdfProperty owlRestriction
      RDFS.rdfProperty := by
    refine ⟨(ip lit (prop 15)).mpr ⟨.inl 15,rfl⟩,?_⟩
    intro x y xy
    obtain ⟨rfl,rfl⟩ := (link n x y).mp xy
    exact ⟨source_class n lit c,(ip lit (prop (role n.layout))).mpr ⟨.inl (role n.layout),rfl⟩⟩
  have dataTarget : VocabularyTables.Property J owlTargetValue RDFS.rdfProperty
      owlNegativePropertyAssertion RDFS.rdfsLiteral := by
    refine ⟨h.targetValue.1,fun x y e => ⟨c.thing.2 x,(classOf lit 2 y).mpr ?_⟩⟩
    have ok : ∀ u : Layout, below (high u 22) (cols (cc 2).val) = true := by decide +kernel
    exact (cols_iff 2 _ _).mp (below_at (ok n.layout) _ (upper n (q := .inl 22) e))
  have targetRow : VocabularyTables.Property J owlTargetIndividual RDFS.rdfProperty
      owlNegativePropertyAssertion RDFS.rdfsResource :=
    ⟨h.targetIndividual.1,fun x y _ => ⟨c.thing.2 x,c.resource.2 y⟩⟩
  exact ⟨relax lit c h.allValuesFrom, h.annotatedProperty, h.annotatedSource, h.annotatedTarget,
    h.assertionProperty, h.backwardCompatibleWith, h.bottomDataProperty, h.bottomObjectProperty,
    relax lit c h.cardinality, h.comment, h.complementOf, h.datatypeComplementOf, h.deprecated,
    h.differentFrom, h.disjointUnionOf, h.disjointWith, h.distinctMembers, h.equivalentClass,
    h.equivalentProperty, h.hasKey, relax lit c h.hasSelf, relax lit c h.hasValue, h.imports, h.incompatibleWith,
    h.intersectionOf, h.inverseOf, h.isDefinedBy, h.label, bound_types n lit c,
    bound_types n lit c, h.members, relax lit c h.minCardinality,
    relax lit c h.minQualifiedCardinality, h.equivalentClass, relax lit c h.onDataRange,
    h.onDatatype, h.oneOf, onP, h.priorVersion, h.propertyChainAxiom,
    h.propertyDisjointWith, relax lit c h.qualifiedCardinality, h.sameAs, h.seeAlso,
    relax lit c h.someValuesFrom, h.sourceIndividual, targetRow, dataTarget, h.topDataProperty,
    h.topObjectProperty, h.unionOf, h.versionInfo, h.versionIRI, h.withRestrictions⟩

theorem vocabulary (multiple : Bool) : VocabularyTables J multiple := by
  have h := Expanded.vocabulary lit multiple
  refine ⟨parts n lit h.classes h.parts,
    classes n lit h.classes,propertyTypes n lit h.classes h.properties,?_,?_,
    fun ok => relax lit h.classes (h.onPropertiesTyping ok)⟩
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

#print axioms bound_types
#print axioms fixed_data
#print axioms fixed_rdf
#print axioms vocabulary
end L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumRole

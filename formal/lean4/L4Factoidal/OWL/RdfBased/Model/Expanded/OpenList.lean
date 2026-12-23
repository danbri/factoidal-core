/-
A second choice of denotations for RDF list vocabulary. RDF Semantics
(2004) permits the two list predicates to share a denotation with
rdf:type. This interpretation retains the universal rdf:List class
of ClassList and all other denotations. We transport OWL 2 RDF-Based
Semantics Tables 5.1–5.3 here. The RDF axioms are checked separately.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassListVocabulary

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.OpenList
open L4Factoidal.RDF RL VocabularyTables

variable {M : Family}

/-- A length and first-local-byte screen avoids reducing two full IRI
comparisons on every vocabulary row. The equalities decide both aliases. -/
private def overridden (u : WfIri) : Bool :=
  let localByte := u.val.toByteArray.data.toList[43]?
  (u.val.utf8ByteSize == 48 && localByte == some 102 && u == rdfFirst) ||
    (u.val.utf8ByteSize == 47 && localByte == some 114 && u == rdfRest)

def denote (u : WfIri) : U M :=
  if overridden u then prop 0 else ClassList.denote u

abbrev interp (lit : WfLiteral → U M) : RDF.Interp :=
  { ClassList.interp lit with iIri := denote }

theorem typeName : denote (M := M) rdfType = prop 0 := rfl
theorem listName : denote (M := M) RDFS.rdfList = cls 4 := rfl
theorem nilName : denote (M := M) rdfNil = nil := rfl
theorem firstName : denote (M := M) rdfFirst = prop 0 := rfl
theorem restName : denote (M := M) rdfRest = prop 0 := rfl
theorem intersectionName : denote (M := M) owlIntersectionOf = prop 27 := rfl
theorem unionName : denote (M := M) owlUnionOf = prop 28 := rfl
theorem disjointName : denote (M := M) owlDisjointUnionOf = prop 29 := rfl
theorem membersName : denote (M := M) owlMembers = prop 30 := rfl
theorem distinctName : denote (M := M) owlDistinctMembers = prop 30 := rfl
theorem markerName : denote (M := M) owlAllDisjointProperties = cls 1 := rfl

theorem unchanged {u : WfIri} (hf : u ≠ rdfFirst) (hr : u ≠ rdfRest) :
    denote (M := M) u = ClassList.denote u := by
  unfold denote
  apply if_neg
  simp only [overridden,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
  rintro (⟨_,a⟩ | ⟨_,a⟩)
  · exact hf a
  · exact hr a

private theorem aliases : ∀ u ∈ datatypeNames ++ facetNames, overridden u = false := by
  decide +kernel

theorem same_data {u : WfIri} (h : u ∈ datatypeNames ∨ u ∈ facetNames) :
    denote (M := M) u = ClassList.denote u := by
  simp [denote,aliases u (List.mem_append.mpr h)]

theorem fixed_data {u : WfIri} (h : u ∈ datatypeNames ∨ u ∈ facetNames) :
    denote (M := M) u = name u :=
  (same_data h).trans (ClassList.fixed_data h)

variable (lit : WfLiteral → U M)
local notation "J" => interp lit

theorem universal (x : U M) : icext J x (cls 4) := ClassList.universal lit x
theorem isClass (k : Kind) : icext J (cls k) (cls 0) := ClassList.isClass lit k
theorem isProperty (k : Pred) : icext J (prop k) (cls 1) := ClassList.isProperty lit k

/-- Transport the vocabulary for any underlying interpretation. Using an
abstract interpretation here keeps the proof independent of the lookup
tables and class extensions of the concrete witness. -/
private abbrev replaceListPredicates (i : RDF.Interp) (target : i.idom) : RDF.Interp :=
  { i with iIri := fun u => if overridden u then target else i.iIri u }

section Transport
variable {i : RDF.Interp} (target : i.idom)
local notation "K" => replaceListPredicates i target

private theorem classes (h : Classes i) : Classes K :=
  ⟨h.allDifferent, h.allDisjointClasses, h.allDisjointProperties, h.annotation,
   h.annotationProperty, h.asymmetricProperty, h.axiomClass, h.rdfsClassMember, h.cls,
   h.dataRange, h.datatype, h.datatypeProperty, h.deprecatedClass, h.deprecatedProperty,
   h.functionalProperty, h.inverseFunctionalProperty, h.irreflexiveProperty, h.literal,
   h.namedIndividual, h.negativePropertyAssertion, h.nothing, h.objectProperty, h.ontology,
   h.ontologyProperty, h.property, h.reflexiveProperty, h.resource, h.restriction,
   h.symmetricProperty, h.thing, h.transitiveProperty⟩

private theorem properties (h : Properties i) : Properties K :=
  ⟨h.allValuesFrom, h.annotatedProperty, h.annotatedSource, h.annotatedTarget,
   h.assertionProperty, h.backwardCompatibleWith, h.bottomDataProperty,
   h.bottomObjectProperty, h.cardinality, h.comment, h.complementOf, h.datatypeComplementOf,
   h.deprecated, h.differentFrom, h.disjointUnionOf, h.disjointWith, h.distinctMembers,
   h.equivalentClass, h.equivalentProperty, h.hasKey, h.hasSelf, h.hasValue, h.imports,
   h.incompatibleWith, h.intersectionOf, h.inverseOf, h.isDefinedBy, h.label,
   h.maxCardinality, h.maxQualifiedCardinality, h.members, h.minCardinality,
   h.minQualifiedCardinality, h.onClass, h.onDataRange, h.onDatatype, h.oneOf, h.onProperty,
   h.priorVersion, h.propertyChainAxiom, h.propertyDisjointWith, h.qualifiedCardinality,
   h.sameAs, h.seeAlso, h.someValuesFrom, h.sourceIndividual, h.targetIndividual,
   h.targetValue, h.topDataProperty, h.topObjectProperty, h.unionOf, h.versionInfo,
   h.versionIRI, h.withRestrictions⟩

/-- Neither list predicate occurs as a named constant in the vocabulary
tables. For the two quantified rows, use agreement on the entire set
of datatype and facet names. -/
private theorem transport {multiple : Bool} (h : VocabularyTables i multiple) :
    VocabularyTables K multiple := by
  refine ⟨⟨h.parts.datatype,h.parts.dataProperty,h.parts.ontologyProperty,h.parts.annotationProperty⟩,
    classes target h.classes,properties target h.properties,?_,?_,h.onPropertiesTyping⟩
  · intro u mem
    have eq : (K).iIri u = i.iIri u := by
      simp [replaceListPredicates,aliases u (List.mem_append_left _ mem)]
    unfold Member
    rw [eq]
    exact h.datatypes u mem
  · intro u mem
    have eq : (K).iIri u = i.iIri u := by
      simp [replaceListPredicates,aliases u (List.mem_append_right _ mem)]
    unfold Member
    rw [eq]
    exact h.facets u mem

end Transport

theorem vocabulary (multiple : Bool) : VocabularyTables J multiple :=
  transport (i := ClassList.interp lit) (prop 0) (ClassList.vocabulary lit multiple)

#print axioms firstName
#print axioms restName
#print axioms same_data
#print axioms fixed_data
#print axioms vocabulary
end L4Factoidal.OWL.RdfBased.Model.Expanded.OpenList

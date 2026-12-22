/-
Preservation of the non-facet rows of OWL 2 RDF-Based Semantics §5.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The interpretation assigns new denotations to some IRIs while keeping
the domain and all property extensions fixed. The proof needs no
injectivity or surjectivity of the supplied function. Table 5.7 uses
the externally supplied facet space and has its own obligation.

When rdf:first denotes the bottom object property, only empty
sequences can remain. Each table with a sequence premise can use
the original row for that same reading. No converse is needed.
-/
import L4Factoidal.OWL.RdfBased.Rename

namespace L4Factoidal.OWL.RdfBased.Rename
open L4Factoidal.RDF VocabularyTables

variable {i : RDF.Interp} (f : Change)

/-! ## Tables 5.1–5.3

All names in the fixed rows are preserved by definition. For the
quantified datatype and facet clauses, check the two finite name
tables and use membership to specialise the result. -/

private theorem parts (h : Parts i) : Parts (rename i f) :=
  ⟨h.datatype, h.dataProperty, h.ontologyProperty, h.annotationProperty⟩

private theorem classes (h : Classes i) : Classes (rename i f) :=
  ⟨h.allDifferent, h.allDisjointClasses, h.allDisjointProperties, h.annotation,
   h.annotationProperty, h.asymmetricProperty, h.axiomClass, h.rdfsClassMember, h.cls,
   h.dataRange, h.datatype, h.datatypeProperty, h.deprecatedClass, h.deprecatedProperty,
   h.functionalProperty, h.inverseFunctionalProperty, h.irreflexiveProperty, h.literal,
   h.namedIndividual, h.negativePropertyAssertion, h.nothing, h.objectProperty, h.ontology,
   h.ontologyProperty, h.property, h.reflexiveProperty, h.resource, h.restriction,
   h.symmetricProperty, h.thing, h.transitiveProperty⟩

private theorem propertyTypes (h : Properties i) : Properties (rename i f) :=
  ⟨h.allValuesFrom, h.annotatedProperty, h.annotatedSource, h.annotatedTarget,
   h.assertionProperty, h.backwardCompatibleWith, h.bottomDataProperty, h.bottomObjectProperty,
   h.cardinality, h.comment, h.complementOf, h.datatypeComplementOf, h.deprecated,
   h.differentFrom, h.disjointUnionOf, h.disjointWith, h.distinctMembers, h.equivalentClass,
   h.equivalentProperty, h.hasKey, h.hasSelf, h.hasValue, h.imports, h.incompatibleWith,
   h.intersectionOf, h.inverseOf, h.isDefinedBy, h.label, h.maxCardinality,
   h.maxQualifiedCardinality, h.members, h.minCardinality, h.minQualifiedCardinality, h.onClass,
   h.onDataRange, h.onDatatype, h.oneOf, h.onProperty, h.priorVersion, h.propertyChainAxiom,
   h.propertyDisjointWith, h.qualifiedCardinality, h.sameAs, h.seeAlso, h.someValuesFrom,
   h.sourceIndividual, h.targetIndividual, h.targetValue, h.topDataProperty, h.topObjectProperty,
   h.unionOf, h.versionInfo, h.versionIRI, h.withRestrictions⟩

private theorem fixed {names : List WfIri} (all : names.all protectedName = true)
    {u : WfIri} (mem : u ∈ names) : (rename i f).iIri u = i.iIri u := by
  change i.iIri (target f u) = i.iIri u
  rw [fixed_target f (List.all_eq_true.mp all u mem)]

theorem vocabulary {b : Bool} (h : VocabularyTables i b) :
    VocabularyTables (rename i f) b where
  parts := parts f h.parts
  classes := classes f h.classes
  properties := propertyTypes f h.properties
  datatypes := by
    intro u mem
    have all : datatypeNames.all protectedName = true := by decide +kernel
    unfold Member
    rw [fixed (i := i) f all mem]
    exact h.datatypes u mem
  facets := by
    intro u mem
    have all : facetNames.all protectedName = true := by decide +kernel
    unfold Member
    rw [fixed (i := i) f all mem]
    exact h.facets u mem
  onPropertiesTyping := h.onPropertiesTyping

/-! ## Tables 5.4–5.6 -/

theorem boolean (bottom : EmptyBottom i) (h : BooleanTables i) : BooleanTables (rename i f) where
  intersectionOf z s cs read := h.intersectionOf z s cs (seq (i := i) f bottom s cs read)
  datatypeIntersection z s ds read := h.datatypeIntersection z s ds (seq (i := i) f bottom s ds read)
  unionOf z s cs read := h.unionOf z s cs (seq (i := i) f bottom s cs read)
  datatypeUnion z s ds read := h.datatypeUnion z s ds (seq (i := i) f bottom s ds read)
  complementOf := h.complementOf
  datatypeComplementOf := h.datatypeComplementOf
  oneOf z s xs read := h.oneOf z s xs (seq (i := i) f bottom s xs read)
  datatypeOneOf z s xs read := h.datatypeOneOf z s xs (seq (i := i) f bottom s xs read)

private theorem restrictions {p : Parameters i} {f : Change}
    (ok : Stable p f) (h : RestrictionTables i p.numbers) :
    RestrictionTables (rename i f) (params ok).numbers where
  someValues := h.someValues
  allValues := h.allValues
  hasValue := h.hasValue
  hasSelf := h.hasSelf
  cardinality b := by
    cases b with
    | minimum => exact h.cardinality .minimum
    | maximum => exact h.cardinality .maximum
    | exactly => exact h.cardinality .exactly
  onClass b := by
    cases b with
    | minimum => exact h.onClass .minimum
    | maximum => exact h.onClass .maximum
    | exactly => exact h.onClass .exactly
  onData b := by
    cases b with
    | minimum => exact h.onData .minimum
    | maximum => exact h.onData .maximum
    | exactly => exact h.onData .exactly

theorem multiple (bottom : EmptyBottom i) {t : RestrictionTables.TupleExtension i}
    (h : RestrictionTables.OnProperties i t) :
    RestrictionTables.OnProperties (rename i f) (tuple f t) where
  someValues z c s ps read := h.someValues z c s ps (seq (i := i) f bottom s ps read)
  allValues z c s ps read := h.allValues z c s ps (seq (i := i) f bottom s ps read)

/-! ## Tables 5.8–5.15 -/

theorem relations (bottom : EmptyBottom i) (h : RelationTables i) : RelationTables (rename i f) where
  subClassOf := h.subClassOf
  subPropertyOf := h.subPropertyOf
  domain := h.domain
  range := h.range
  sameAs := h.sameAs
  differentFrom := h.differentFrom
  equivalentClass := h.equivalentClass
  disjointWith := h.disjointWith
  equivalentProperty := h.equivalentProperty
  propertyDisjointWith := h.propertyDisjointWith
  disjointUnionOf z s cs read := h.disjointUnionOf z s cs (seq (i := i) f bottom s cs read)
  allDifferent s xs read := h.allDifferent s xs (seq (i := i) f bottom s xs read)
  distinctMembers s xs read := h.distinctMembers s xs (seq (i := i) f bottom s xs read)
  allDisjointClasses s xs read := h.allDisjointClasses s xs (seq (i := i) f bottom s xs read)
  allDisjointProperties s xs read := h.allDisjointProperties s xs (seq (i := i) f bottom s xs read)

theorem path (ps : List i.idom) (x y : i.idom) :
    PropertyPath (rename i f) ps x y ↔ PropertyPath i ps x y := by
  induction ps generalizing x with
  | nil => exact Iff.rfl
  | cons p ps ih => exact exists_congr fun z => and_congr Iff.rfl (ih z)

theorem properties (bottom : EmptyBottom i) (h : PropertyTables i) : PropertyTables (rename i f) where
  chain q s ps read := by
    have same : PropertyPath (rename i f) ps = PropertyPath i ps :=
      funext fun x => funext fun y => propext (path (i := i) f ps x y)
    rw [same]
    exact h.chain q s ps (seq (i := i) f bottom s ps read)
  inverse := h.inverse
  functional := h.functional
  inverseFunctional := h.inverseFunctional
  reflexive := h.reflexive
  irreflexive := h.irreflexive
  symmetric := h.symmetric
  asymmetric := h.asymmetric
  transitive := h.transitive
  hasKey c s ps read := h.hasKey c s ps (seq (i := i) f bottom s ps read)
  negativeIndividual := h.negativeIndividual
  negativeIndividualWitness := h.negativeIndividualWitness
  negativeValue := h.negativeValue
  negativeValueWitness := h.negativeValueWitness

/-- Preserve both options for the tuple extension. The caller supplies
the transported datatype restriction condition for the same parameters. -/
theorem tables {p : Parameters i} {f : Change} (h : SemanticTables i p)
    (ok : Stable p f) (facets : FacetTable (rename i f) (params ok).facets) :
    SemanticTables (rename i f) (params ok) where
  vocabulary := by
    change VocabularyTables (rename i f) (p.tuples.map (tuple f)).isSome
    rw [Option.isSome_map]
    exact vocabulary f h.vocabulary
  boolean := boolean f h.vocabulary.properties.bottomObjectProperty.2 h.boolean
  restrictions := restrictions ok h.restrictions
  multiple := by
    intro t ht
    change p.tuples.map (tuple f) = some t at ht
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp ht
    exact multiple f h.vocabulary.properties.bottomObjectProperty.2 (h.multiple u hu)
  facets := facets
  relations := relations f h.vocabulary.properties.bottomObjectProperty.2 h.relations
  properties := properties f h.vocabulary.properties.bottomObjectProperty.2 h.properties

#print axioms vocabulary
#print axioms path
#print axioms multiple
#print axioms tables
end L4Factoidal.OWL.RdfBased.Rename

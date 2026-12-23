/-
Model construction for OWL 2 RDF-Based Semantics (2012), §§4–5.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

A single auxiliary name denotes any chosen resource of the expanded
interpretation. In particular it may denote a literal value, even
when none of the original names denotes that value. The remaining
IRIs, the datatype embedding and all property extensions stay fixed.
This witness can then be used by the general renaming construction.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.Existence
import L4Factoidal.OWL.RdfBased.Rename

namespace L4Factoidal.OWL.RdfBased.LiteralAlias
open L4Factoidal.RDF Spec2004 VocabularyTables JointDatatypes Model Model.Expanded

def auxiliary : WfIri := ⟨"urn:example:assigned-value",rfl⟩

section Transport
variable (i : RDF.Interp) (value : i.idom)

def chosen (u : WfIri) : i.idom := if u = auxiliary then value else i.iIri u
abbrev transport : RDF.Interp := { i with iIri := chosen i value }

local notation "I" => i
local notation "J" => transport i value

private theorem fixed_data {u : WfIri} (h : u ∈ datatypeNames ∨ u ∈ facetNames) :
    chosen i value u = i.iIri u := by
  have all : ∀ u ∈ datatypeNames ++ facetNames, u ≠ auxiliary := by decide +kernel
  rw [chosen,if_neg (all u (List.mem_append.mpr h))]

private theorem fixed_rdf {u : WfIri} (h : rdfVocabulary u ∨ rdfsVocabulary u) :
    chosen i value u = i.iIri u := by
  have all : ∀ u ∈ Spec2004.rdfNames ++ rdfsNames, u ≠ auxiliary := by decide +kernel
  suffices u ≠ auxiliary by rw [chosen,if_neg this]
  rcases h with (fixed | numbered) | schema
  · exact all u (List.mem_append_left _ fixed)
  · rintro rfl
    exact (by decide +kernel : (memberDigits? auxiliary.val).isSome ≠ true)
      ((memberDigits_isSome_iff _).mpr numbered)
  · exact all u (List.mem_append_right _ schema)

private theorem parts (h : Parts I) : Parts J :=
  ⟨h.datatype, h.dataProperty, h.ontologyProperty, h.annotationProperty⟩

private theorem classes (h : Classes I) : Classes J :=
  ⟨h.allDifferent, h.allDisjointClasses, h.allDisjointProperties, h.annotation,
   h.annotationProperty, h.asymmetricProperty, h.axiomClass, h.rdfsClassMember, h.cls,
   h.dataRange, h.datatype, h.datatypeProperty, h.deprecatedClass, h.deprecatedProperty,
   h.functionalProperty, h.inverseFunctionalProperty, h.irreflexiveProperty, h.literal,
   h.namedIndividual, h.negativePropertyAssertion, h.nothing, h.objectProperty, h.ontology,
   h.ontologyProperty, h.property, h.reflexiveProperty, h.resource, h.restriction,
   h.symmetricProperty, h.thing, h.transitiveProperty⟩

private theorem propertyTypes (h : Properties I) : Properties J :=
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

private theorem vocabulary {b : Bool} (h : VocabularyTables I b) : VocabularyTables J b := by
  refine ⟨parts i value h.parts,classes i value h.classes,propertyTypes i value h.properties,
    ?_,?_,h.onPropertiesTyping⟩
  · intro u mem
    have eq : (J).iIri u = (I).iIri u := fixed_data i value (.inl mem)
    unfold Member
    rw [eq]
    exact h.datatypes u mem
  · intro u mem
    have eq : (J).iIri u = (I).iIri u := fixed_data i value (.inr mem)
    unfold Member
    rw [eq]
    exact h.facets u mem

private theorem seq {s : i.idom} {xs : List i.idom} (h : SeqIs J s xs) : SeqIs I s xs := by
  induction xs generalizing s with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨l,first,rest,tail⟩ := h
    exact ⟨l,first,rest,ih tail⟩

private theorem path (ps : List (i.idom)) (x y : i.idom) :
    PropertyPath J ps x y ↔ PropertyPath I ps x y := by
  induction ps generalizing x with
  | nil => exact Iff.rfl
  | cons p ps ih => exact exists_congr fun z => and_congr Iff.rfl (ih z)

private theorem boolean (h : BooleanTables I) : BooleanTables J where
  intersectionOf z s cs read := h.intersectionOf z s cs (seq i value read)
  datatypeIntersection z s ds read := h.datatypeIntersection z s ds (seq i value read)
  unionOf z s cs read := h.unionOf z s cs (seq i value read)
  datatypeUnion z s ds read := h.datatypeUnion z s ds (seq i value read)
  complementOf := h.complementOf
  datatypeComplementOf := h.datatypeComplementOf
  oneOf z s xs read := h.oneOf z s xs (seq i value read)
  datatypeOneOf z s xs read := h.datatypeOneOf z s xs (seq i value read)

private theorem relations (h : RelationTables I) : RelationTables J where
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
  disjointUnionOf z s cs read := h.disjointUnionOf z s cs (seq i value read)
  allDifferent s xs read := h.allDifferent s xs (seq i value read)
  distinctMembers s xs read := h.distinctMembers s xs (seq i value read)
  allDisjointClasses s xs read := h.allDisjointClasses s xs (seq i value read)
  allDisjointProperties s xs read := h.allDisjointProperties s xs (seq i value read)

private theorem properties (h : PropertyTables I) : PropertyTables J where
  chain q s ps read := by
    have same : PropertyPath J ps = PropertyPath I ps :=
      funext fun x => funext fun y => propext (path i value ps x y)
    rw [same]
    exact h.chain q s ps (seq i value read)
  inverse := h.inverse
  functional := h.functional
  inverseFunctional := h.inverseFunctional
  reflexive := h.reflexive
  irreflexive := h.irreflexive
  symmetric := h.symmetric
  asymmetric := h.asymmetric
  transitive := h.transitive
  hasKey c s ps read := h.hasKey c s ps (seq i value read)
  negativeIndividual := h.negativeIndividual
  negativeIndividualWitness := h.negativeIndividualWitness
  negativeValue := h.negativeValue
  negativeValueWitness := h.negativeValueWitness

private theorem axiom_rows (G : GraphDen)
    (over : ∀ {t}, t ∈ G → IriTripleOver (fun u => rdfVocabulary u ∨ rdfsVocabulary u) t)
    (h : GraphDen.Satisfies I G) : GraphDen.Satisfies J G := by
  obtain ⟨a,holds⟩ := h
  refine ⟨a,?_⟩
  intro t mem
  obtain ⟨s,p,b,rfl,hs,hp,hb⟩ := over mem
  change (J).iext (chosen i value p) (chosen i value s) (chosen i value b)
  rw [fixed_rdf i value hs,fixed_rdf i value hp,fixed_rdf i value hb]
  exact holds _ mem
end Transport

section Tables
variable {M : Family} (value : U M) (lit : WfLiteral → U M)

abbrev interp : RDF.Interp := transport (Expanded.model M lit) value

local notation "J" => interp value lit

private theorem restrictions (ns : NonnegativeValues J) : RestrictionTables J ns where
  someValues _ _ _ _ e := (no_link lit _ _ e).elim
  allValues _ _ _ _ e := (no_link lit _ _ e).elim
  hasValue _ _ _ _ e := (no_link lit _ _ e).elim
  hasSelf _ _ _ _ e := (no_link lit _ _ e).elim
  cardinality _ _ _ _ _ e := (no_link lit _ _ e).elim
  onClass _ _ _ _ _ _ e := (no_link lit _ _ e).elim
  onData _ _ _ _ _ _ e := (no_link lit _ _ e).elim

end Tables

variable (o : Options) (pair : XmlPair o) (iri : WfIri → Prop) (tags : String → Prop)
    (r : Reading) (accept : IncludesVocabulary iri) (value : U (family o pair))
    (lit : WfLiteral → U (family o pair))
    (P : Plain → Prop) (plain : ∀ a, P a → a.Valid (rdf o iri tags r).syntaxRules)

local notation "D" => rdf o iri tags r
local notation "I" => Expanded.model (family o pair) lit
local notation "J" => interp value lit

include accept plain in
private theorem ground : Ground D P J (realise o pair) := by
  have g := Expanded.ground o pair iri tags r accept lit P plain
  refine ⟨g.names,g.rdfNames,g.schemaNames,g.expanded,g.plainSyntax,g.plain,g.properties,
    axiom_rows I value _ ?_ g.axioms,axiom_rows I value _ ?_ g.schemaAxioms,
    g.member,g.faithful,?_,?_⟩
  · intro t mem
    obtain ⟨s,p,b,eq,hs,hp,hb⟩ := rdfAxioms_over mem
    exact ⟨s,p,b,eq,.inl hs,.inl hp,.inl hb⟩
  · intro t mem
    exact rdfsAxioms_over mem
  · intro u d hd
    have hu := ((source o iri tags).entry.mp hd).1
    exact (fixed_data I value (.inl ((standard o u).mp hu))).trans (g.named u d hd)
  · intro u d hd
    have hu := ((source o iri tags).entry.mp hd).1
    have eq : (J).iIri u = (I).iIri u := fixed_data I value (.inl ((standard o u).mp hu))
    rw [eq]
    exact g.datatype u d hd

include accept plain in
private theorem basis : Basis D P J (realise o pair) := by
  apply Standard.basis (S := source o iri tags) (r := r) (xml := xml o iri tags r)
    (ground o pair iri tags r accept value lit P plain)
  · intro u hu y
    have eq : (J).iIri u = (I).iIri u := fixed_data I value (.inl ((standard o u).mp hu))
    rw [eq]
    exact values o pair lit u hu y
  · apply Standard.separate (source o iri tags)
    intro a b ha hb e
    change chosen I value a = chosen I value b at e
    rw [fixed_data I value (.inr ha),fixed_data I value (.inr hb)] at e
    change Expanded.name (M := family o pair) a = Expanded.name b at e
    rw [name_facet ha,name_facet hb] at e
    exact U.facet.inj e

include accept plain in
/-- Model existence.
Says: the auxiliary name may denote any resource in an interpretation
of the joint map for either RDF reading and either tuple option.
Does not say: every such assignment satisfies a given graph. -/
theorem interpretation (multiple : Bool) :
    ∃ p, Rdf2004.Interpretation D multiple (scope D P) (assignment (i := J) D (realise o pair))
      p (realise o pair) := by
  have b := basis o pair iri tags r accept value lit P plain
  have laws : b.Laws multiple := {
    empty := no_first lit
    vocabulary := vocabulary I value (Expanded.vocabulary lit multiple)
    boolean := boolean I value (Expanded.boolean lit)
    restrictions := restrictions value lit b.numbers
    atNil := Expanded.atNil lit
    relations := relations I value (Expanded.relations lit)
    properties := properties I value (property_tables lit)
  }
  exact ⟨_,(b.carrier laws).complete⟩

#print axioms interpretation
end L4Factoidal.OWL.RdfBased.LiteralAlias

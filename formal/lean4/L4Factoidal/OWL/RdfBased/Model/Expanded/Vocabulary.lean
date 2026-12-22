/-
OWL 2 RDF-Based Semantics, Tables 5.1–5.3.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Projection bounds apply to every resource, including the new values,
classes and facet properties. Neither the choice of literal assignment
nor the optional owl:onProperties row changes the construction.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.Interpretation
import L4Factoidal.OWL.RdfBased.Model.Expanded.Bounds

namespace L4Factoidal.OWL.RdfBased.Model.Expanded
open L4Factoidal.RDF RL VocabularyTables

variable {M : Family} (lit : WfLiteral → U M)

private theorem inclusion (s t : Kind) (h : below (ext s) (ext t) = true) (x : U M) :
    icext (model M lit) x (cls s) → icext (model M lit) x (cls t) :=
  fun hx => (classOf lit t x).mpr (below_at h (tag x).val ((classOf lit s x).mp hx))

private theorem edge_types (q : Property) (s t : Kind)
    (h : below (upperBound (index q)) (rows (cc s).val) = true ∧
      below (upperBound (index q)) (cols (cc t).val) = true)
    (x y : U M) (e : (model M lit).iext (property q) x y) :
    icext (model M lit) x (cls s) ∧ icext (model M lit) y (cls t) := by
  have hit := rel_upper ((property_edge lit q x y).mp e)
  exact ⟨(classOf lit s x).mpr ((rows_iff s (tag x) (tag y)).mp (below_at h.1 _ hit)),
    (classOf lit t y).mpr ((cols_iff t (tag x) (tag y)).mp (below_at h.2 _ hit))⟩

private theorem kind_at (k : Kind) (q : Property)
    (h : icext (model M lit) (property q) (cls k)) :
    (ext k).testBit (pp (index q)).val = true := by
  have hit := (classOf lit k _).mp h
  rwa [member,tag_property] at hit

/-! ## Table 5.1 -/

private theorem parts : Parts (model M lit) where
  datatype d hd := by
    have typed := inclusion lit 3 0 (by decide +kernel) d hd
    refine ⟨typed,?_⟩
    rcases (ic lit d).mp typed with ⟨c,rfl⟩ | ⟨t,rfl⟩
    · have ok : ∀ k : Kind, (ext 3).testBit (cc k).val = true →
          below (ext k) (ext 2) = true := by decide +kernel
      exact inclusion lit c 2 (ok c ((classOf lit 3 _).mp hd))
    · intro x hx
      obtain ⟨a,rfl,_⟩ := (icext_iff lit x _).mp hx
      exact (classOf lit 2 _).mpr (by change (ext 2).testBit 46 = true; decide +kernel)
  dataProperty p hp := by
    have typed := inclusion lit 6 1 (by decide +kernel) p hp
    obtain ⟨q,rfl⟩ := (ip lit p).mp typed
    have ok : ∀ r : Pred, (ext 6).testBit (pp r).val = true →
        below (upperBound r) (rows 29) = true ∧
        below (upperBound r) (cols 27) = true := by decide +kernel
    exact ⟨typed,fun x y e =>
      (edge_types lit q 4 2 (ok _ (kind_at lit 6 q hp)) x y e).2⟩
  ontologyProperty p hp := by
    have typed := inclusion lit 7 1 (by decide +kernel) p hp
    obtain ⟨q,rfl⟩ := (ip lit p).mp typed
    have ok : ∀ r : Pred, (ext 7).testBit (pp r).val = true →
        below (upperBound r) (rows 29) = true ∧
        below (upperBound r) (cols 29) = true := by decide +kernel
    exact ⟨typed,edge_types lit q 4 4 (ok _ (kind_at lit 7 q hp))⟩
  annotationProperty := inclusion lit 1 1 (by decide +kernel)

/-! ## Table 5.2 -/

private theorem is_class (c : Kind) : icext (model M lit) (cls c) (cls 0) :=
  (ic lit _).mpr (.inl ⟨c,rfl⟩)

private theorem subset_class (c d : Kind) (h : below (ext c) (ext d) = true) :
    icext (model M lit) (cls c) (cls 0) ∧ ∀ x : U M, icext (model M lit) x (cls c) → icext (model M lit) x (cls d) :=
  ⟨is_class lit c,inclusion lit c d h⟩

private theorem universal (x : U M) : icext (model M lit) x (cls 4) := by
  have all : ∀ i : Point, (ext 4).testBit i.val = true := by decide +kernel
  exact (classOf lit 4 x).mpr (all (tag x))

private theorem empty_class (x : U M) : ¬ icext (model M lit) x (cls 5) := by
  rw [classOf]
  change ¬ (0 : Nat).testBit (tag x).val = true
  simp

private theorem class_rows : Classes (model M lit) where
  allDifferent := is_class lit 4
  allDisjointClasses := is_class lit 4
  allDisjointProperties := is_class lit 4
  annotation := is_class lit 4
  annotationProperty := is_class lit 1
  asymmetricProperty := subset_class lit 12 1 (by decide +kernel)
  axiomClass := is_class lit 4
  rdfsClassMember := is_class lit 0
  cls := ⟨is_class lit 0,fun _ => Iff.rfl⟩
  dataRange := ⟨is_class lit 3,fun _ => Iff.rfl⟩
  datatype := is_class lit 3
  datatypeProperty := is_class lit 6
  deprecatedClass := subset_class lit 5 0 (by decide +kernel)
  deprecatedProperty := subset_class lit 5 1 (by decide +kernel)
  functionalProperty := subset_class lit 9 1 (by decide +kernel)
  inverseFunctionalProperty := subset_class lit 10 1 (by decide +kernel)
  irreflexiveProperty := subset_class lit 14 1 (by decide +kernel)
  literal := (classOf lit 3 (cls 2)).mpr (by change (ext 3).testBit (cc 2).val = true; decide +kernel)
  namedIndividual := is_class lit 4
  negativePropertyAssertion := is_class lit 4
  nothing := ⟨is_class lit 5,empty_class lit⟩
  objectProperty := ⟨is_class lit 1,fun _ => Iff.rfl⟩
  ontology := is_class lit 4
  ontologyProperty := is_class lit 7
  property := is_class lit 1
  reflexiveProperty := subset_class lit 13 1 (by decide +kernel)
  resource := ⟨is_class lit 4,universal lit⟩
  restriction := subset_class lit 5 0 (by decide +kernel)
  symmetricProperty := subset_class lit 11 1 (by decide +kernel)
  thing := ⟨is_class lit 4,universal lit⟩
  transitiveProperty := subset_class lit 15 1 (by decide +kernel)

/-! ## Table 5.3 -/

/-- For this assignment the four indices are the property, its kind,
its domain class and its range class. The property name and class
names are interpreted by the same model as in the other tables. -/
private theorem typed_property (p : Pred) (k d r : Kind)
    (ok : (ext k).testBit (pp p).val = true ∧
      below (upperBound p) (rows (cc d).val) = true ∧ below (upperBound p) (cols (cc r).val) = true) :
    icext (model M lit) (prop p) (cls k) ∧ ∀ x y : U M, (model M lit).iext (prop p) x y →
      icext (model M lit) x (cls d) ∧ icext (model M lit) y (cls r) :=
  ⟨(classOf lit k _).mpr ok.1,edge_types lit (.inl p) d r ok.2⟩

private theorem version :
    (icext (model M lit) (prop 24) (cls 7) ∧ ∀ x y : U M, (model M lit).iext (prop 24) x y →
      icext (model M lit) x (cls 4) ∧ icext (model M lit) y (cls 4)) ∧ icext (model M lit) (prop 24) (cls 1) :=
  let h := typed_property lit 24 7 4 4 (by decide +kernel)
  ⟨h,(ip lit _).mpr ⟨.inl 24,rfl⟩⟩

private theorem bottom (x y : U M) : ¬ (model M lit).iext (prop 24) x y := by
  rw [prop_edge,ordinary (by decide)]
  exact empty _ _

/-- All six cardinality predicates have empty extension here, so
their range condition holds for the actual datatype name. -/
private theorem cardinalRange :
    icext (model M lit) (prop 24) (cls 1) ∧
      ∀ x y, (model M lit).iext (prop 24) x y →
        icext (model M lit) x (cls 5) ∧ icext (model M lit) y (name xsdNonNegativeInteger) :=
  ⟨(ip lit _).mpr ⟨.inl 24,rfl⟩,fun x y h => (bottom lit x y h).elim⟩

private theorem full_data (x y : U M) : (model M lit).iext (prop 14) x y ↔ icext (model M lit) y (cls 2) := by
  rw [prop_edge,ordinary (by decide),classOf]
  exact data_iff _ _

private theorem full_object (x y : U M) : (model M lit).iext (prop 13) x y :=
  (prop_edge lit 13 x y).mpr ((ordinary (by decide) x y).mpr (top_iff _ _))

private theorem property_rows : Properties (model M lit) where
  allValuesFrom := typed_property lit 24 1 5 0 (by decide +kernel)
  annotatedProperty := typed_property lit 13 1 4 4 (by decide +kernel)
  annotatedSource := typed_property lit 13 1 4 4 (by decide +kernel)
  annotatedTarget := typed_property lit 13 1 4 4 (by decide +kernel)
  assertionProperty := typed_property lit 23 1 4 1 (by decide +kernel)
  backwardCompatibleWith := version lit
  bottomDataProperty := ⟨(typed_property lit 24 6 4 2 (by decide +kernel)).1,bottom lit⟩
  bottomObjectProperty := ⟨(ip lit _).mpr ⟨.inl 24,rfl⟩,bottom lit⟩
  cardinality := cardinalRange lit
  comment := typed_property lit 14 1 4 2 (by decide +kernel)
  complementOf := typed_property lit 10 1 0 0 (by decide +kernel)
  datatypeComplementOf := typed_property lit 24 1 3 3 (by decide +kernel)
  deprecated := typed_property lit 24 1 4 4 (by decide +kernel)
  differentFrom := typed_property lit 12 1 4 4 (by decide +kernel)
  disjointUnionOf := typed_property lit 16 1 0 8 (by decide +kernel)
  disjointWith := typed_property lit 8 1 0 0 (by decide +kernel)
  distinctMembers := typed_property lit 15 1 4 8 (by decide +kernel)
  equivalentClass := typed_property lit 6 1 0 0 (by decide +kernel)
  equivalentProperty := typed_property lit 5 1 1 1 (by decide +kernel)
  hasKey := typed_property lit 19 1 0 8 (by decide +kernel)
  hasSelf := typed_property lit 24 1 5 4 (by decide +kernel)
  hasValue := typed_property lit 24 1 5 4 (by decide +kernel)
  imports := typed_property lit 24 7 4 4 (by decide +kernel)
  incompatibleWith := version lit
  intersectionOf := typed_property lit 17 1 0 8 (by decide +kernel)
  inverseOf := typed_property lit 9 1 1 1 (by decide +kernel)
  isDefinedBy := typed_property lit 24 1 4 4 (by decide +kernel)
  label := typed_property lit 14 1 4 2 (by decide +kernel)
  maxCardinality := cardinalRange lit
  maxQualifiedCardinality := cardinalRange lit
  members := typed_property lit 15 1 4 8 (by decide +kernel)
  minCardinality := cardinalRange lit
  minQualifiedCardinality := cardinalRange lit
  onClass := typed_property lit 24 1 5 0 (by decide +kernel)
  onDataRange := typed_property lit 24 1 5 3 (by decide +kernel)
  onDatatype := typed_property lit 24 1 3 3 (by decide +kernel)
  oneOf := typed_property lit 16 1 0 8 (by decide +kernel)
  onProperty := typed_property lit 24 1 5 1 (by decide +kernel)
  priorVersion := version lit
  propertyChainAxiom := typed_property lit 18 1 1 8 (by decide +kernel)
  propertyDisjointWith := typed_property lit 7 1 1 1 (by decide +kernel)
  qualifiedCardinality := cardinalRange lit
  sameAs := typed_property lit 11 1 4 4 (by decide +kernel)
  seeAlso := typed_property lit 24 1 4 4 (by decide +kernel)
  someValuesFrom := typed_property lit 24 1 5 0 (by decide +kernel)
  sourceIndividual := typed_property lit 20 1 4 4 (by decide +kernel)
  targetIndividual := typed_property lit 21 1 4 4 (by decide +kernel)
  targetValue := typed_property lit 22 1 4 2 (by decide +kernel)
  topDataProperty := ⟨(typed_property lit 14 6 4 2 (by decide +kernel)).1,full_data lit⟩
  topObjectProperty := ⟨(ip lit _).mpr ⟨.inl 13,rfl⟩,full_object lit⟩
  unionOf := typed_property lit 16 1 0 8 (by decide +kernel)
  versionInfo := typed_property lit 24 1 4 4 (by decide +kernel)
  versionIRI := typed_property lit 24 7 4 4 (by decide +kernel)
  withRestrictions := typed_property lit 24 1 3 8 (by decide +kernel)

private theorem datatype_rows (t : WfIri) (ht : t ∈ datatypeNames) :
    Member (model M lit) t RDFS.rdfsDatatype := by
  apply (classOf lit 3 (name t)).mpr
  rw [name_datatype ht]
  change (ext 3).testBit 41 = true
  decide +kernel

private theorem facet_rows (f : WfIri) (hf : f ∈ facetNames) :
    Member (model M lit) f owlDatatypeProperty := by
  apply (classOf lit 6 (name f)).mpr
  rw [name_facet hf]
  change (ext 6).testBit 14 = true
  decide +kernel

theorem vocabulary (multiple : Bool) : VocabularyTables (model M lit) multiple where
  parts := parts lit
  classes := class_rows lit
  properties := property_rows lit
  datatypes := datatype_rows lit
  facets := facet_rows lit
  onPropertiesTyping _ := typed_property lit 24 1 5 8 (by decide +kernel)

#print axioms vocabulary

end L4Factoidal.OWL.RdfBased.Model.Expanded

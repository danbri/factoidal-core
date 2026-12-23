/-
A witness for the vocabulary conditions of OWL 2 RDF-Based Semantics,
Tables 5.1–5.3, including either reading of owl:onProperties.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

All extension bounds concern the infinite carrier. For a property
edge we project its particular endpoints, then use the upper mask,
which permits all type-correct additional assertion links. The model's
assignments of datatype and facet names only witness these tables.
-/
import L4Factoidal.OWL.RdfBased.Model.Interpretation
import L4Factoidal.OWL.RdfBased.Model.Shapes
import L4Factoidal.OWL.RdfBased.Model.Projection

namespace L4Factoidal.OWL.RdfBased.Model
open L4Factoidal.RDF RL VocabularyTables

private theorem inclusion (s t : Kind) (h : below (ext s) (ext t) = true) (x : Node) :
    icext model x (cls s) → icext model x (cls t) :=
  fun hx => (classOf t x).mpr (below_at h (point x).val ((classOf s x).mp hx))

private theorem edge_types (p : Pred) (s t : Kind)
    (h : below (hi p) (rows (cc s).val) = true ∧ below (hi p) (cols (cc t).val) = true)
    (x y : Node) (e : model.iext (prop p) x y) :
    icext model x (cls s) ∧ icext model y (cls t) := by
  obtain ⟨f,block,sep,_⟩ := project_three x y y
  have hit := (bounds block sep p).2 ((prop_edge p x y).mp e)
  have dom := (rows_iff s (f x) (f y)).mp (below_at h.1 _ hit)
  have rng := (cols_iff t (f x) (f y)).mp (below_at h.2 _ hit)
  exact ⟨(classOf s x).mpr ((member_project block s x).mpr dom),
    (classOf t y).mpr ((member_project block t y).mpr rng)⟩

private theorem property_member (p : Pred) (k : Kind) :
    icext model (prop p) (cls k) ↔ Mem (ext k) (pp p) := by
  rw [classOf,member,point_prop]

/-! ## Table 5.1 -/

private theorem parts : Parts model where
  datatype d hd := by
    have typed := inclusion 3 0 (by decide +kernel) d hd
    obtain ⟨c,rfl⟩ := (ic d).mp typed
    have ok : ∀ k : Kind, (ext 3).testBit (cc k).val = true →
        below (ext k) (ext 2) = true := by decide +kernel
    exact ⟨typed,inclusion c 2 (ok c ((classOf 3 _).mp hd))⟩
  dataProperty p hp := by
    have typed := inclusion 6 1 (by decide +kernel) p hp
    obtain ⟨q,rfl⟩ := (ip p).mp typed
    have ok : ∀ r : Pred, (ext 6).testBit (pp r).val = true →
        below (hi r) (rows 29) = true ∧ below (hi r) (cols 27) = true := by decide +kernel
    exact ⟨typed,fun x y e => (edge_types q 4 2 (ok q ((property_member q 6).mp hp)) x y e).2⟩
  ontologyProperty p hp := by
    have typed := inclusion 7 1 (by decide +kernel) p hp
    obtain ⟨q,rfl⟩ := (ip p).mp typed
    have ok : ∀ r : Pred, (ext 7).testBit (pp r).val = true →
        below (hi r) (rows 30) = true ∧ below (hi r) (cols 30) = true := by decide +kernel
    exact ⟨typed,edge_types q 5 5 (ok q ((property_member q 7).mp hp))⟩
  annotationProperty := inclusion 7 1 (by decide +kernel)

/-! ## Table 5.2 -/

private theorem is_class (c : Kind) : icext model (cls c) (cls 0) :=
  (ic _).mpr ⟨c,rfl⟩

private theorem subset_class (c d : Kind) (h : below (ext c) (ext d) = true) :
    icext model (cls c) (cls 0) ∧ ∀ x : Node, icext model x (cls c) → icext model x (cls d) :=
  ⟨is_class c,inclusion c d h⟩

private theorem universal (x : Node) : icext model x (cls 4) := by
  have all : ∀ i : Point, (ext 4).testBit i.val = true := by decide +kernel
  exact (classOf 4 x).mpr (all (point x))

private theorem empty_class (x : Node) : ¬ icext model x (cls 5) := by
  rw [classOf]
  change ¬ (0 : Nat).testBit (point x).val = true
  simp

private theorem class_rows : Classes model where
  allDifferent := is_class 4
  allDisjointClasses := is_class 4
  allDisjointProperties := is_class 4
  annotation := is_class 5
  annotationProperty := is_class 7
  asymmetricProperty := subset_class 12 1 (by decide +kernel)
  axiomClass := is_class 5
  rdfsClassMember := is_class 0
  cls := ⟨is_class 0,fun _ => Iff.rfl⟩
  dataRange := ⟨is_class 3,fun _ => Iff.rfl⟩
  datatype := is_class 3
  datatypeProperty := is_class 6
  deprecatedClass := subset_class 5 0 (by decide +kernel)
  deprecatedProperty := subset_class 5 1 (by decide +kernel)
  functionalProperty := subset_class 9 1 (by decide +kernel)
  inverseFunctionalProperty := subset_class 10 1 (by decide +kernel)
  irreflexiveProperty := subset_class 14 1 (by decide +kernel)
  literal := (classOf 3 (cls 2)).mpr (by unfold member Mem; decide +kernel)
  namedIndividual := is_class 5
  negativePropertyAssertion := is_class 4
  nothing := ⟨is_class 5,empty_class⟩
  objectProperty := ⟨is_class 1,fun _ => Iff.rfl⟩
  ontology := is_class 5
  ontologyProperty := is_class 7
  property := is_class 1
  reflexiveProperty := subset_class 13 1 (by decide +kernel)
  resource := ⟨is_class 4,universal⟩
  restriction := subset_class 5 0 (by decide +kernel)
  symmetricProperty := subset_class 11 1 (by decide +kernel)
  thing := ⟨is_class 4,universal⟩
  transitiveProperty := subset_class 15 1 (by decide +kernel)

/-! ## Table 5.3 -/

/-- For this assignment the four indices are the property, its kind,
its domain class and its range class. The property name and class
names are interpreted by the same model as in the other tables. -/
private theorem typed_property (p : Pred) (k d r : Kind)
    (ok : (ext k).testBit (pp p).val = true ∧
      below (hi p) (rows (cc d).val) = true ∧ below (hi p) (cols (cc r).val) = true) :
    icext model (prop p) (cls k) ∧ ∀ x y : Node, model.iext (prop p) x y →
      icext model x (cls d) ∧ icext model y (cls r) :=
  ⟨(property_member p k).mpr ok.1,edge_types p d r ok.2⟩

private theorem version :
    (icext model (prop 24) (cls 7) ∧ ∀ x y : Node, model.iext (prop 24) x y →
      icext model x (cls 5) ∧ icext model y (cls 5)) ∧ icext model (prop 24) (cls 7) :=
  let h := typed_property 24 7 5 5 (by decide +kernel)
  ⟨h,h.1⟩

private theorem bottom (x y : Node) : ¬ model.iext (prop 24) x y := by
  rw [prop_edge,ordinary (by decide)]
  exact empty _ _

private theorem full_data (x y : Node) : model.iext (prop 14) x y ↔ icext model y (cls 2) := by
  rw [prop_edge,ordinary (by decide),classOf]
  exact data_iff _ _

private theorem full_object (x y : Node) : model.iext (prop 13) x y :=
  (prop_edge 13 x y).mpr ((ordinary (by decide) x y).mpr (top_iff _ _))

private theorem property_rows : Properties model where
  allValuesFrom := typed_property 24 1 5 0 (by decide +kernel)
  annotatedProperty := typed_property 24 1 4 4 (by decide +kernel)
  annotatedSource := typed_property 24 1 4 4 (by decide +kernel)
  annotatedTarget := typed_property 24 1 4 4 (by decide +kernel)
  assertionProperty := typed_property 23 1 4 1 (by decide +kernel)
  backwardCompatibleWith := version
  bottomDataProperty := ⟨(typed_property 24 6 4 2 (by decide +kernel)).1,bottom⟩
  bottomObjectProperty := ⟨(ip _).mpr ⟨24,rfl⟩,bottom⟩
  cardinality := typed_property 24 1 5 16 (by decide +kernel)
  comment := typed_property 24 7 4 2 (by decide +kernel)
  complementOf := typed_property 10 1 0 0 (by decide +kernel)
  datatypeComplementOf := typed_property 24 1 3 3 (by decide +kernel)
  deprecated := typed_property 24 7 4 4 (by decide +kernel)
  differentFrom := typed_property 12 1 4 4 (by decide +kernel)
  disjointUnionOf := typed_property 16 1 0 4 (by decide +kernel)
  disjointWith := typed_property 8 1 0 0 (by decide +kernel)
  distinctMembers := typed_property 17 1 4 4 (by decide +kernel)
  equivalentClass := typed_property 6 1 0 0 (by decide +kernel)
  equivalentProperty := typed_property 5 1 1 1 (by decide +kernel)
  hasKey := typed_property 19 1 0 4 (by decide +kernel)
  hasSelf := typed_property 24 1 5 4 (by decide +kernel)
  hasValue := typed_property 24 1 5 4 (by decide +kernel)
  imports := typed_property 24 7 5 5 (by decide +kernel)
  incompatibleWith := version
  intersectionOf := typed_property 17 1 0 4 (by decide +kernel)
  inverseOf := typed_property 9 1 1 1 (by decide +kernel)
  isDefinedBy := typed_property 24 7 4 4 (by decide +kernel)
  label := typed_property 24 7 4 2 (by decide +kernel)
  maxCardinality := typed_property 24 1 5 16 (by decide +kernel)
  maxQualifiedCardinality := typed_property 24 1 5 16 (by decide +kernel)
  members := typed_property 17 1 4 4 (by decide +kernel)
  minCardinality := typed_property 24 1 5 16 (by decide +kernel)
  minQualifiedCardinality := typed_property 24 1 5 16 (by decide +kernel)
  onClass := typed_property 24 1 5 0 (by decide +kernel)
  onDataRange := typed_property 24 1 5 3 (by decide +kernel)
  onDatatype := typed_property 24 1 3 3 (by decide +kernel)
  oneOf := typed_property 16 1 0 4 (by decide +kernel)
  onProperty := typed_property 24 1 5 1 (by decide +kernel)
  priorVersion := version
  propertyChainAxiom := typed_property 18 1 1 4 (by decide +kernel)
  propertyDisjointWith := typed_property 7 1 1 1 (by decide +kernel)
  qualifiedCardinality := typed_property 24 1 5 16 (by decide +kernel)
  sameAs := typed_property 11 1 4 4 (by decide +kernel)
  seeAlso := typed_property 24 7 4 4 (by decide +kernel)
  someValuesFrom := typed_property 24 1 5 0 (by decide +kernel)
  sourceIndividual := typed_property 20 1 4 4 (by decide +kernel)
  targetIndividual := typed_property 21 1 4 4 (by decide +kernel)
  targetValue := typed_property 22 1 4 2 (by decide +kernel)
  topDataProperty := ⟨(typed_property 14 6 4 2 (by decide +kernel)).1,full_data⟩
  topObjectProperty := ⟨(ip _).mpr ⟨13,rfl⟩,full_object⟩
  unionOf := typed_property 16 1 0 4 (by decide +kernel)
  versionInfo := typed_property 24 7 4 4 (by decide +kernel)
  versionIRI := typed_property 24 7 5 5 (by decide +kernel)
  withRestrictions := typed_property 24 1 3 4 (by decide +kernel)

private theorem datatype_rows (t : WfIri) (ht : t ∈ datatypeNames) :
    Member model t RDFS.rdfsDatatype := by
  have ok : ∀ u ∈ datatypeNames, (ext 3).testBit (point (name u)).val = true := by
    decide +kernel
  exact (classOf 3 _).mpr (ok t ht)

private theorem facet_rows (f : WfIri) (hf : f ∈ facetNames) :
    Member model f owlDatatypeProperty := by
  have ok : ∀ u ∈ facetNames, (ext 6).testBit (point (name u)).val = true := by
    decide +kernel
  exact (classOf 6 _).mpr (ok f hf)

theorem vocabulary (multiple : Bool) : VocabularyTables model multiple where
  parts := parts
  classes := class_rows
  properties := property_rows
  datatypes := datatype_rows
  facets := facet_rows
  onPropertiesTyping _ := typed_property 24 1 5 4 (by decide +kernel)

#print axioms vocabulary

end L4Factoidal.OWL.RdfBased.Model

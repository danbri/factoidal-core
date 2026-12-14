import L4Factoidal.OWL.MappingDataExpressions

/-! Positive and negative instances of OWL 2 Mapping Tables 11, 12 and 14. -/
namespace L4Factoidal.OWL.Mapping.DataTests
open L4Factoidal.RDF Struct

private def p : WfIri := ⟨"urn:example:p", rfl⟩
private def lo : WfIri := ⟨"http://www.w3.org/2001/XMLSchema#minInclusive", rfl⟩
private def zero : WfLiteral := ⟨⟨"0", xsdInteger, none, none⟩, rfl⟩

private def cell (x : BNodeId) (y next : Term) : GraphDen :=
  {⟨.bnode x, rdfFirst, y⟩} ∪ {⟨.bnode x, rdfRest, next⟩}

private def one (y : Term) : GraphDen := cell "last" y (.iri rdfNil) ∪ ∅
private def two (x y : Term) : GraphDen := cell "first" x (.bnode "last") ∪ one y

private theorem singleton (y : Term) : Sequence (.bnode "last") [y] (one y) :=
  ⟨["last"], ListFootprint.cons "last" y .nil (by decide)⟩

private theorem pair (x y : Term) : Sequence (.bnode "first") [x, y] (two x y) :=
  ⟨["first", "last"], ListFootprint.cons "first" x
    (.cons "last" y .nil (by decide)) (by change "first" ∉ ["last"]; decide)⟩

variable {a : Assignments} (available : GraphDen)

theorem inverse (h : a.OPE (.iri p) = some (.prop p)) (fresh : a.OPE (.bnode "i") = none) :
    InverseRule a "i" (.inverse p) {⟨.bnode "i", owlInverseOf, .iri p⟩} :=
  .inverse fresh h

theorem no_redefinition {q r : ObjPropExpr} {g : GraphDen}
    (h : a.OPE (.bnode "i") = some q) : ¬ InverseRule a "i" r g := by
  intro bad
  cases bad with
  | inverse fresh => rw [fresh] at h; contradiction

private def vals : List (Subject × DataRange) :=
  [(.iri xsdInteger, .datatype xsdInteger), (.iri xsdDecimal, .datatype xsdDecimal)]

variable (known : ∀ y ∈ vals, a.DR y.1 = some y.2)

include known in
theorem intersection :
    DataRule a "d" (.intersection [.datatype xsdInteger, .datatype xsdDecimal])
      (dataEdges "d" rdfsDatatype owlIntersectionOf (.bnode "first") ∪
        two (.iri xsdInteger) (.iri xsdDecimal)) available :=
  .intersection (ys := vals) (pair _ _) (by decide) known

include known in
theorem union :
    DataRule a "d" (.union [.datatype xsdInteger, .datatype xsdDecimal])
      (dataEdges "d" rdfsDatatype owlUnionOf (.bnode "first") ∪
        two (.iri xsdInteger) (.iri xsdDecimal)) available :=
  .union (ys := vals) (pair _ _) (by decide) known

theorem complement {d : DataRange} (h : a.DR (.bnode "already") = some d) :
    DataRule a "d" (.complement d)
      (dataEdges "d" rdfsDatatype owlDatatypeComplementOf (.bnode "already")) available :=
  .complement h

theorem oneOf :
    DataRule a "d" (.oneOf [zero])
      (dataEdges "d" rdfsDatatype owlOneOf (.bnode "last") ∪ one (.literal zero)) available :=
  .oneOf (singleton _) (by decide)

theorem legacyOneOf :
    DataRule a "d" (.oneOf [zero])
      (dataEdges "d" owlDataRange owlOneOf (.bnode "last") ∪ one (.literal zero)) available :=
  .legacyOneOf (singleton _) (by decide)

theorem legacyEmpty :
    DataRule a "d" (.complement (.datatype DS.rdfsLiteral))
      (dataEdges "d" owlDataRange owlOneOf (.iri rdfNil) ∪ ∅) available :=
  .legacyEmpty .nil

theorem no_empty_oneOf (g : GraphDen) : ¬ DataRule a "d" (.oneOf []) g available := by
  intro bad
  generalize eq : DataRange.oneOf [] = r at bad
  cases bad <;> simp at eq <;> subst_vars <;> contradiction

theorem restriction (h : a.DR (.iri xsdInteger) = some (.datatype xsdInteger)) :
    ∃ g, DataRule a "d" (.restriction xsdInteger [(lo, zero)]) g g ∧
      (⟨.bnode "facet", lo, .literal zero⟩ : Triple) ∈ g ∧
      (⟨.bnode "last", rdfFirst, .bnode "facet"⟩ : Triple) ∈ g ∧
      (⟨.bnode "d", owlWithRestrictions, .bnode "last"⟩ : Triple) ∈ g := by
  refine ⟨_, .restriction (fs := [("facet", lo, zero)]) h (singleton _) (.full _ _), ?_⟩
  exact ⟨.inr ⟨_, List.mem_cons_self, rfl⟩,
    .inl (.inr (.inl (.inl rfl))), .inl (.inl (.inr rfl))⟩

-- An empty facet list is a Table 12 pattern but violates §7.5.
theorem empty_restriction (h : a.DR (.iri xsdInteger) = some (.datatype xsdInteger)) :
    (∃ g, DataRule a "d" (.restriction xsdInteger []) g g) ∧
    ¬ Arity.range (.restriction xsdInteger []) :=
  ⟨⟨_, .restriction (fs := []) h .nil (.full _ _)⟩,
    fun bad => (restriction_arity_iff ..).mp bad rfl⟩

private def hi : WfIri := ⟨"http://www.w3.org/2001/XMLSchema#maxInclusive", rfl⟩
private def low := ("z", lo, zero)
private def high := ("z", hi, zero)
private def fixed :=
  dataEdges "d" rdfsDatatype owlOnDatatype (.iri xsdInteger) ∪
    {⟨.bnode "d", owlWithRestrictions, .bnode "first"⟩} ∪
    two (.bnode "z") (.bnode "z")

/-- In the list [z,z] both positions could bind the lower bound. If
the upper bound is present as well, the resulting set of triples
would be strictly smaller than a possible match in this graph. -/
theorem repeated_facet_nonmaximal (sub : fixed ∪ facetEdges [low, high] ⊆ available) :
    ¬ MaximalFacets available fixed [low, low] := by
  intro bad
  have smaller : fixed ∪ facetEdges [low, low] ⊆ fixed ∪ facetEdges [low, high] := by
    rintro t (mem | ⟨f, hf, rfl⟩)
    · exact .inl mem
    · simp at hf
      subst f
      exact .inr ⟨_, List.mem_cons_self, rfl⟩
  have larger :
      (⟨.bnode "z", hi, .literal zero⟩ : Triple) ∈ fixed ∪ facetEdges [low, high] :=
    .inr ⟨high, by simp, rfl⟩
  have absurdEdge := bad [low, high] rfl smaller sub larger
  simp +decide [fixed, dataEdges, typeTriple, two, one, cell, facetEdges, low, lo, hi] at absurdEdge
  exact (by decide : hi ≠ lo) (congrArg Triple.p absurdEdge)

theorem repeated_facet_derivation (h : a.DR (.iri xsdInteger) = some (.datatype xsdInteger)) :
    DataRule a "d" (.restriction xsdInteger [(lo, zero), (hi, zero)])
      (fixed ∪ facetEdges [low, high]) (fixed ∪ facetEdges [low, high]) :=
  .restriction (fs := [low, high]) h (pair _ _) (.full _ _)

#print axioms repeated_facet_derivation
#print axioms repeated_facet_nonmaximal
#print axioms no_redefinition
#print axioms intersection
#print axioms restriction
#print axioms no_empty_oneOf
#print axioms empty_restriction

end L4Factoidal.OWL.Mapping.DataTests

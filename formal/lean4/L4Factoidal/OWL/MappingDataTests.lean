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

variable {a : Assignments}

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
        two (.iri xsdInteger) (.iri xsdDecimal)) :=
  .intersection (ys := vals) (pair _ _) (by decide) known

include known in
theorem union :
    DataRule a "d" (.union [.datatype xsdInteger, .datatype xsdDecimal])
      (dataEdges "d" rdfsDatatype owlUnionOf (.bnode "first") ∪
        two (.iri xsdInteger) (.iri xsdDecimal)) :=
  .union (ys := vals) (pair _ _) (by decide) known

theorem complement {d : DataRange} (h : a.DR (.bnode "already") = some d) :
    DataRule a "d" (.complement d)
      (dataEdges "d" rdfsDatatype owlDatatypeComplementOf (.bnode "already")) :=
  .complement h

theorem oneOf :
    DataRule a "d" (.oneOf [zero])
      (dataEdges "d" rdfsDatatype owlOneOf (.bnode "last") ∪ one (.literal zero)) :=
  .oneOf (singleton _) (by decide)

theorem legacyOneOf :
    DataRule a "d" (.oneOf [zero])
      (dataEdges "d" owlDataRange owlOneOf (.bnode "last") ∪ one (.literal zero)) :=
  .legacyOneOf (singleton _) (by decide)

theorem legacyEmpty :
    DataRule a "d" (.complement (.datatype DS.rdfsLiteral))
      (dataEdges "d" owlDataRange owlOneOf (.iri rdfNil) ∪ ∅) :=
  .legacyEmpty .nil

theorem no_empty_oneOf (g : GraphDen) : ¬ DataRule a "d" (.oneOf []) g := by
  intro bad
  generalize eq : DataRange.oneOf [] = r at bad
  cases bad <;> simp at eq <;> subst_vars <;> contradiction

theorem restriction (h : a.DR (.iri xsdInteger) = some (.datatype xsdInteger)) :
    ∃ g, DataRule a "d" (.restriction xsdInteger [(lo, zero)]) g ∧
      (⟨.bnode "facet", lo, .literal zero⟩ : Triple) ∈ g ∧
      (⟨.bnode "last", rdfFirst, .bnode "facet"⟩ : Triple) ∈ g ∧
      (⟨.bnode "d", owlWithRestrictions, .bnode "last"⟩ : Triple) ∈ g := by
  refine ⟨_, .restriction (fs := [("facet", lo, zero)]) h (singleton _), ?_⟩
  exact ⟨.inr ⟨_, List.mem_cons_self, rfl⟩,
    .inl (.inr (.inl (.inl rfl))), .inl (.inl (.inr rfl))⟩

-- An empty facet list is a Table 12 pattern but violates §7.5.
theorem empty_restriction (h : a.DR (.iri xsdInteger) = some (.datatype xsdInteger)) :
    (∃ g, DataRule a "d" (.restriction xsdInteger []) g) ∧
    ¬ Arity.range (.restriction xsdInteger []) :=
  ⟨⟨_, .restriction (fs := []) h .nil⟩, fun bad => (restriction_arity_iff ..).mp bad rfl⟩

#print axioms no_redefinition
#print axioms intersection
#print axioms restriction
#print axioms no_empty_oneOf
#print axioms empty_restriction

end L4Factoidal.OWL.Mapping.DataTests

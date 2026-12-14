/-
Tests of the OWL 2 Mapping Tables 13 and 15. The executable numeric
reader is used only here, via its agreement theorem.
-/
import L4Factoidal.OWL.MappingClassExpressions
import L4Factoidal.OWL.NumericCode

namespace L4Factoidal.OWL.Mapping.ClassTests
open L4Factoidal.RDF Struct DS.Numeric

private def nni (s : String) : WfLiteral :=
  ⟨⟨s, ⟨"http://www.w3.org/2001/XMLSchema#nonNegativeInteger", rfl⟩, none, none⟩, rfl⟩
private def decimalLit (s : String) : WfLiteral := ⟨⟨s, xsdDecimal, none, none⟩, rfl⟩
private def ratio (s : String) : WfLiteral := ⟨⟨s, rationalIRI, none, none⟩, rfl⟩
private def byte256 : WfLiteral :=
  ⟨⟨"256", ⟨"http://www.w3.org/2001/XMLSchema#unsignedByte", rfl⟩, none, none⟩, rfl⟩
private def doubleTwo : WfLiteral := ⟨⟨"2.0", xsdDouble, none, none⟩, rfl⟩

theorem cardinality_values :
    NNInt (nni "+002") 2 ∧ NNInt (nni "-0") 0 ∧ NNInt (decimalLit "2.00") 2 ∧
    NNInt (ratio "6/3") 2 := by
  simp only [NNInt, ← readCode_eq]
  decide +kernel

theorem no_value (n : Nat) :
    ¬ NNInt (nni "-1") n ∧ ¬ NNInt (nni "2.0") n ∧ ¬ NNInt byte256 n ∧
    ¬ NNInt (Literal.string "2") n ∧ ¬ NNInt doubleTwo n := by
  have h : readCode (nni "-1") = none ∧ readCode (nni "2.0") = none ∧
      readCode byte256 = none ∧ readCode (Literal.string "2") = none ∧
      readCode doubleTwo = none := by decide +kernel
  simp [NNInt, ← readCode_eq, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]

theorem nonintegral (n : Nat) : ¬ NNInt (decimalLit "2.5") n := by
  intro h
  rw [NNInt, ← readCode_eq, show readCode (decimalLit "2.5") = some (mkRat 5 2)
    from by decide +kernel] at h
  have den := congrArg Rat.den (Option.some.inj h)
  exact (by decide : (2 : Nat) ≠ 1) den

theorem negative_integer (n : Nat) : ¬ NNInt (decimalLit "-2") n := by
  intro h
  rw [NNInt, ← readCode_eq, show readCode (decimalLit "-2") = some (-2)
    from by decide +kernel] at h
  have num : (-2 : Int) = n := congrArg Rat.num (Option.some.inj h)
  omega

private def i : WfIri := ⟨"urn:i", rfl⟩
private def p : WfIri := ⟨"urn:p", rfl⟩
private def q : WfIri := ⟨"urn:q", rfl⟩
private def inv := Subject.bnode "inv"
private def a : Assignments where
  CE x := if x = .iri i then some (.cls i) else none
  DR x := if x = .iri xsdInteger then some (.datatype xsdInteger) else none
  OPE x := if x = inv then some (.inverse p) else none
  DPE x := if x = .iri p then some p else if x = .iri q then some q else none
  AP _ := none

-- An inverse property is referenced as a blank node. Its own defining
-- triple was consumed at an earlier step and is absent from this match.
example : ClassRule a "x" (.minCard 2 (.inverse p) (some (.cls i)))
    (restrictionEdges "x" inv owlMinQualifiedCardinality (.literal (ratio "6/3")) ∪
      {⟨.bnode "x", owlOnClass, .iri i⟩}) :=
  .minCardQualified (z := .iri i) cardinality_values.2.2.2 rfl rfl

example : ClassRule a "x" (.dataExactCard 2 q (some (.datatype xsdInteger)))
    (restrictionEdges "x" (.iri q) owlQualifiedCardinality (.literal (decimalLit "2.00")) ∪
      {⟨.bnode "x", owlOnDataRange, .iri xsdInteger⟩}) :=
  .dataExactCardQualified (z := .iri xsdInteger) cardinality_values.2.2.1 rfl rfl

example : ClassRule a "x" (.hasSelf (.inverse p))
    (restrictionEdges "x" inv owlHasSelf (.literal trueLiteral)) := .hasSelf rfl

private def otherTrue : WfLiteral := ⟨⟨"1", xsdBoolean, none, none⟩, rfl⟩

theorem exact_self_literal : ¬ ClassRule a "x" (.hasSelf (.inverse p))
    (restrictionEdges "x" inv owlHasSelf (.literal otherTrue)) := by
  have needed {g : GraphDen} (r : ClassRule a "x" (.hasSelf (.inverse p)) g) :
      typeTriple (.bnode "x") owlClass ∈ g ∨
      (⟨.bnode "x", owlHasSelf, .literal trueLiteral⟩ : Triple) ∈ g := by
    cases r <;> first | exact .inr (.inr (.inr rfl)) | exact .inl (.inl (.inl rfl))
  intro h
  have e := needed h
  simp only [restrictionEdges, GraphDen.mem_union, GraphDen.mem_singleton] at e
  revert e
  decide +kernel

-- A blank node cannot occupy Table 13's *:z position.
theorem named_only (g : GraphDen) :
    ¬ ClassRule a "x" (.hasValue (.inverse p) (.anon "z")) g := by
  intro h
  cases h <;> rename_i ce <;> simp [a] at ce

private def singleton (o : Term) : GraphDen :=
  {⟨.bnode "l", rdfFirst, o⟩} ∪ {⟨.bnode "l", rdfRest, .iri rdfNil⟩}

-- The singular and list data-property rows both permit a single property.
example : ClassRule a "x" (.dataAllValuesFrom [p] (.datatype xsdInteger))
    (restrictionEdges "x" (.iri p) owlAllValuesFrom (.iri xsdInteger)) :=
  .dataAllValuesFrom (z := .iri xsdInteger) rfl rfl

example : ClassRule a "x" (.dataAllValuesFrom [p] (.datatype xsdInteger))
    (propertiesEdges "x" (.bnode "l") owlAllValuesFrom (.iri xsdInteger) ∪ singleton (.iri p)) :=
  .dataAllValuesFromList (ys := [.iri p]) (.singleton _ _) (by decide) rfl rfl

example : Assigned a.DPE [.iri p, .iri q, .iri p] [p, q, p] := rfl
example : ¬ Assigned a.DPE [.iri p, .iri q] [q, p] := by unfold Assigned; decide +kernel
example : ¬ Assigned a.DPE [.iri p, .iri p] [p] := by unfold Assigned; decide +kernel

private def pair (x y : Term) : GraphDen :=
  {⟨.bnode "k", rdfFirst, x⟩} ∪ {⟨.bnode "k", rdfRest, .bnode "l"⟩} ∪ singleton y

private theorem two (x y : Term) : Sequence (.bnode "k") [x, y] (pair x y) := by
  have tail : ListFootprint (.bnode "l") (.cons "l" y .empty) (singleton y) := by
    have h := ListFootprint.cons "l" y .nil (by simp [Collection.empty])
    rw [show ∀ g : GraphDen, g ∪ ∅ = g from fun _ => GraphDen.ext fun _ => by simp] at h
    exact h
  exact ⟨["k", "l"], .cons "k" x tail (show "k" ∉ ["l"] by decide)⟩

example : ClassRule a "x" (.dataSomeValuesFrom [q, p] (.datatype xsdInteger))
    (propertiesEdges "x" (.bnode "k") owlSomeValuesFrom (.iri xsdInteger) ∪
      pair (.iri q) (.iri p)) :=
  .dataSomeValuesFromList (ys := [.iri q, .iri p]) (two _ _) (by decide) rfl rfl

-- The graph pattern counts list positions. Whether the resulting
-- unordered association has sufficient distinct members is a later check.
example : ClassRule a "x" (.intersection [.cls i, .cls i])
    (classEdges "x" owlIntersectionOf (.bnode "k") ∪ pair (.iri i) (.iri i)) :=
  .intersection (ys := [.iri i, .iri i]) (two _ _) (by decide) rfl

-- OWL 1 compatibility gives different results for empty conjunction and
-- disjunction. A singleton union or intersection gives its sole member.
example : ClassRule a "x" (.cls owlNothing) (classEdges "x" owlUnionOf (.iri rdfNil) ∪ ∅) :=
  .unionNil .nil
example : ClassRule a "x" (.cls owlThing) (classEdges "x" owlIntersectionOf (.iri rdfNil) ∪ ∅) :=
  .intersectionNil .nil
example : ClassRule a "x" (.cls owlNothing) (classEdges "x" owlOneOf (.iri rdfNil) ∪ ∅) :=
  .oneOfNil .nil
example : ClassRule a "x" (.cls i) (classEdges "x" owlUnionOf (.bnode "l") ∪ singleton (.iri i)) :=
  .unionSingle (y := .iri i) (.singleton _ _) rfl
example : ClassRule a "x" (.cls i)
    (classEdges "x" owlIntersectionOf (.bnode "l") ∪ singleton (.iri i)) :=
  .intersectionSingle (y := .iri i) (.singleton _ _) rfl
example : ClassRule a "x" (.oneOf [.named i])
    (classEdges "x" owlOneOf (.bnode "l") ∪ singleton (.iri i)) :=
  .oneOf (is := [i]) (.singleton _ _) (by decide)

#print axioms cardinality_values
#print axioms no_value
#print axioms nonintegral
#print axioms negative_integer
#print axioms exact_self_literal
#print axioms named_only

end L4Factoidal.OWL.Mapping.ClassTests

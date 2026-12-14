/-
Regression tests for the restriction client of OWL 2 Mapping to RDF Graphs,
Table 13. Each positive check inspects the structural expression and
compares the footprint extensionally with the expected graph.
-/
import L4Factoidal.OWL.MappingRestrictionCheck

namespace L4Factoidal.OWL.Mapping.Match.RestrictionTests
open L4Factoidal.RDF Struct DS.Numeric

private def nni (s : String) : WfLiteral :=
  ⟨⟨s, ⟨"http://www.w3.org/2001/XMLSchema#nonNegativeInteger", rfl⟩, none, none⟩, rfl⟩
private def decimalLit (s : String) : WfLiteral := ⟨⟨s, xsdDecimal, none, none⟩, rfl⟩
private def ratio (s : String) : WfLiteral := ⟨⟨s, rationalIRI, none, none⟩, rfl⟩
private def byte256 : WfLiteral :=
  ⟨⟨"256", ⟨"http://www.w3.org/2001/XMLSchema#unsignedByte", rfl⟩, none, none⟩, rfl⟩
private def doubleTwo : WfLiteral := ⟨⟨"2.0", xsdDouble, none, none⟩, rfl⟩

#guard readNNInt (nni "+002") == some 2
#guard readNNInt (nni "-0") == some 0
#guard readNNInt (decimalLit "2.00") == some 2
#guard readNNInt (ratio "6/3") == some 2
#guard [nni "-1", nni "2.0", decimalLit "2.5", decimalLit "-2", ratio "6/0",
  byte256, Literal.string "2", doubleTwo].all (fun l => (readNNInt l).isNone)

private def i : WfIri := ⟨"urn:i", rfl⟩
private def p : WfIri := ⟨"urn:p", rfl⟩
private def d : WfIri := ⟨"urn:d", rfl⟩
private def q : WfIri := ⟨"urn:q", rfl⟩
private def inv := Subject.bnode "inv"
private def a : Assignments where
  CE x := if x = .iri i then some (.cls i) else none
  DR x := if x = .iri xsdInteger then some (.datatype xsdInteger) else none
  OPE x := if x = inv then some (.inverse p) else if x = .iri p then some (.prop p) else none
  DPE x := if x = .iri d then some d else if x = .iri q then some q else none
  AP _ := none

private def ty := typeTriple (.bnode "x") owlRestriction
private def edge (k : WfIri) (o : Term) : Triple := ⟨.bnode "x", k, o⟩
private def simple (y : Term) (k : WfIri) (o : Term) : List Triple :=
  [ty, edge owlOnProperty y, edge k o]

-- The input also includes a triple for another subject. It must stay
-- outside the matched subgraph. Repeating and reversing the enumeration
-- must not change the matched graph.
private def check (xs : List Triple) (ok : ClassExpr → Bool) : Bool :=
  match restriction a (typeTriple (.bnode "y") owlRestriction :: xs.reverse ++ xs) "x" with
  | none => false
  | some w => ok w.1 && w.2.val.all xs.contains && xs.all w.2.val.contains

private def reject (xs : List Triple) := (restriction a xs "x").isNone

#guard check (simple (.iri p) owlSomeValuesFrom (.iri i))
  (fun | .someValuesFrom (.prop x) (.cls y) => x == p && y == i | _ => false)
#guard check (simple inv.toTerm owlAllValuesFrom (.iri i))
  (fun | .allValuesFrom (.inverse x) (.cls y) => x == p && y == i | _ => false)
#guard check (simple (.iri p) owlHasValue (.iri i))
  (fun | .hasValue (.prop x) (.named y) => x == p && y == i | _ => false)
#guard check (simple inv.toTerm owlHasSelf (.literal trueLiteral))
  (fun | .hasSelf (.inverse x) => x == p | _ => false)

theorem self_rule : ClassRule a "x" (.hasSelf (.inverse p))
    (.ofList (simple inv.toTerm owlHasSelf (.literal trueLiteral))) :=
  restriction_sound (xs := simple inv.toTerm owlHasSelf (.literal trueLiteral)) rfl

private def obj (k : WfIri) := simple inv.toTerm k (.literal (ratio "6/3"))
private def objQ (k : WfIri) := obj k ++ [edge owlOnClass (.iri i)]

#guard check (obj owlMinCardinality)
  (fun | .minCard 2 (.inverse x) none => x == p | _ => false)
#guard check (obj owlMaxCardinality)
  (fun | .maxCard 2 (.inverse x) none => x == p | _ => false)
#guard check (obj owlCardinality)
  (fun | .exactCard 2 (.inverse x) none => x == p | _ => false)
#guard check (objQ owlMinQualifiedCardinality)
  (fun | .minCard 2 (.inverse x) (some (.cls y)) => x == p && y == i | _ => false)
#guard check (objQ owlMaxQualifiedCardinality)
  (fun | .maxCard 2 (.inverse x) (some (.cls y)) => x == p && y == i | _ => false)
#guard check (objQ owlQualifiedCardinality)
  (fun | .exactCard 2 (.inverse x) (some (.cls y)) => x == p && y == i | _ => false)

#guard check (simple (.iri d) owlSomeValuesFrom (.iri xsdInteger))
  (fun | .dataSomeValuesFrom [x] (.datatype y) => x == d && y == xsdInteger | _ => false)
#guard check (simple (.iri d) owlAllValuesFrom (.iri xsdInteger))
  (fun | .dataAllValuesFrom [x] (.datatype y) => x == d && y == xsdInteger | _ => false)
#guard check (simple (.iri d) owlHasValue (.literal (Literal.string "text")))
  (fun | .dataHasValue x y => x == d && y == Literal.string "text" | _ => false)

private def dat (k : WfIri) := simple (.iri d) k (.literal (decimalLit "2.00"))
private def datQ (k : WfIri) := dat k ++ [edge owlOnDataRange (.iri xsdInteger)]

#guard check (dat owlMinCardinality)
  (fun | .dataMinCard 2 x none => x == d | _ => false)
#guard check (dat owlMaxCardinality)
  (fun | .dataMaxCard 2 x none => x == d | _ => false)
#guard check (dat owlCardinality)
  (fun | .dataExactCard 2 x none => x == d | _ => false)
#guard check (datQ owlMinQualifiedCardinality)
  (fun | .dataMinCard 2 x (some (.datatype y)) => x == d && y == xsdInteger | _ => false)
#guard check (datQ owlMaxQualifiedCardinality)
  (fun | .dataMaxCard 2 x (some (.datatype y)) => x == d && y == xsdInteger | _ => false)
#guard check (datQ owlQualifiedCardinality)
  (fun | .dataExactCard 2 x (some (.datatype y)) => x == d && y == xsdInteger | _ => false)

-- These are mapping rules. Structural arity checks belong to a later stage.
private def many (k : WfIri) (second : Term) (tail : Term) : List Triple :=
  [ty, edge owlOnProperties (.bnode "l"), edge k (.iri xsdInteger),
   ⟨.bnode "l", rdfFirst, .iri d⟩, ⟨.bnode "l", rdfRest, .bnode "m"⟩,
   ⟨.bnode "m", rdfFirst, second⟩, ⟨.bnode "m", rdfRest, tail⟩]

#guard check (many owlSomeValuesFrom (.iri q) (.iri rdfNil))
  (fun | .dataSomeValuesFrom xs (.datatype y) => xs == [d,q] && y == xsdInteger | _ => false)
#guard check (many owlAllValuesFrom (.iri q) (.iri rdfNil))
  (fun | .dataAllValuesFrom xs (.datatype y) => xs == [d,q] && y == xsdInteger | _ => false)

private def otherTrue : WfLiteral := ⟨⟨"1", xsdBoolean, none, none⟩, rfl⟩

#guard reject [edge owlOnProperty (.iri p), edge owlHasValue (.iri i)]
#guard reject (simple (.iri i) owlHasValue (.iri i))
#guard reject (simple (.iri p) owlHasValue (.bnode "v"))
#guard reject (simple (.iri d) owlHasValue (.iri i))
#guard reject (simple (.iri p) owlHasSelf (.literal otherTrue))
#guard reject (simple (.iri d) owlHasSelf (.literal trueLiteral))
#guard reject (simple (.iri p) owlSomeValuesFrom (.iri xsdInteger))
#guard reject (simple (.iri d) owlAllValuesFrom (.iri i))
#guard reject (simple (.iri d) owlCardinality (.literal (decimalLit "2.5")))
#guard reject (simple (.iri p) owlMinCardinality (.literal (nni "-1")))
#guard reject (obj owlMinQualifiedCardinality)
#guard reject (dat owlMaxQualifiedCardinality ++ [edge owlOnClass (.iri i)])
#guard reject [ty, edge owlOnProperties (.iri rdfNil), edge owlSomeValuesFrom (.iri xsdInteger)]
#guard reject (many owlAllValuesFrom (.iri p) (.iri rdfNil))
#guard reject (many owlSomeValuesFrom (.iri q) (.bnode "l"))

#print axioms self_rule

end L4Factoidal.OWL.Mapping.Match.RestrictionTests

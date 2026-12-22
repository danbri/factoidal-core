import L4Factoidal.OWL.CardinalBoundsCheck

/-! Object cardinality consequences and limits of this sufficient test.
Each positive result is covered by CardinalBoundsCheck.sound. A negative
result only means that this procedure found no justification. -/
namespace L4Factoidal.OWL.CardinalBoundsCheck.Tests
open L4Factoidal.RDF Struct

private def a : ClassExpr := .cls ⟨"urn:class:a",rfl⟩
private def b : ClassExpr := .cls ⟨"urn:class:b",rfl⟩
private def c : ClassExpr := .cls ⟨"urn:class:c",rfl⟩
private def iri : WfIri := ⟨"urn:property:p",rfl⟩
private def p : ObjPropExpr := .prop iri
private def r : ObjPropExpr := .prop ⟨"urn:property:r",rfl⟩
private def note : Annotation := .mk [] ⟨"urn:annotation",rfl⟩ (.iri iri)
private def sub := Axiom.subClassOf []
private def equiv := Axiom.equivalentClasses []
private def lo (n : Nat) := ClassExpr.minCard n p none
private def hi (n : Nat) := ClassExpr.maxCard n p none
private def count (n : Nat) := ClassExpr.exactCard n p none

-- Separate axioms and intersections in both directions.
#guard check [sub a (count 1)] [sub a (lo 1), sub a (hi 1)]
#guard check [sub a (lo 1), sub a (hi 1)] [sub a (count 1)]
#guard check [sub a (count 2)] [sub a (.intersection [hi 2,lo 2])]
#guard check [sub a (.intersection [hi 2,lo 2])] [sub a (count 2)]
#guard check [sub a (count 0)] [sub a (hi 0), sub a (lo 0)]
#guard check [sub a (count 14)] [sub a (lo 11), sub a (hi 19)]
#guard check [equiv [b,a,count 3]] [sub b (hi 3), sub a (lo 2)]
#guard check [] [sub (.intersection [hi 4,lo 4]) (count 4)]
#guard check [] [equiv [count 5,.intersection [hi 5,lo 5]]]

-- Repeated operands, repeated axioms, order and annotations.
private def xs := [sub a (lo 3),sub a (hi 3)]
private def ys := [sub a (count 3),sub a (lo 2)]
#guard check xs ys
#guard check (xs.reverse ++ xs) (ys ++ ys.reverse)
#guard check [.subClassOf [note] a (.intersection [hi 3,lo 3,hi 3])]
  [.declaration [] .objectProperty iri,sub a (count 3),.subClassOf [note] a (hi 4)]
#guard !check xs [sub a (count 3),sub a (lo 4)]
#guard !check xs [sub a (hi 2)]
#guard !check xs [equiv [a,count 3]]
#guard !check [sub a (lo 2)] [sub a (count 2)]
#guard !check [sub a (hi 2)] [sub a (count 2)]
#guard !check [sub a (lo 1),sub a (hi 2)] [sub a (count 2)]
#guard !check [sub b (lo 2),sub a (hi 2)] [sub a (count 2)]
#guard !check [sub a (lo 2),sub a (.maxCard 2 r none)] [sub a (count 2)]

-- Qualifiers compare by OWL structural identity, including the set of
-- conjuncts. The same property name in inverse position is different.
private def fill := some (ClassExpr.intersection [b,c])
private def swapped := some (ClassExpr.intersection [c,b,b])
private def inv := ObjPropExpr.inverse iri
#guard check [sub a (.minCard 2 inv fill),sub a (.maxCard 2 inv swapped)]
  [sub a (.exactCard 2 inv fill)]
#guard check [sub a (.exactCard 2 p fill)] [sub a (.minCard 1 p swapped)]
#guard !check [sub a (.minCard 2 inv fill),sub a (.maxCard 2 p swapped)]
  [sub a (.exactCard 2 inv fill)]
#guard !check [sub a (.minCard 2 p (some b)),sub a (.maxCard 2 p (some c))]
  [sub a (.exactCard 2 p (some b))]
#guard !check [sub a (.exactCard 2 p fill)] [sub a (hi 2)]

-- A conflict excludes members of a. A different class may still have
-- members and no claim of ontology inconsistency is justified.
private def emptyClass := [sub a (lo 1),sub a (hi 0)]
private def emptyGoal := equiv [a,.cls DS.nothing]
#guard check emptyClass [emptyGoal]
#guard check emptyClass [sub a b]
#guard check [sub a (.intersection [hi 5,lo 7])] [emptyGoal]
#guard check [sub a (.minCard 3 p fill),sub a (.maxCard 2 p swapped)] [emptyGoal]
#guard !check emptyClass [sub b a]
#guard !check emptyClass [equiv [a,.cls DS.nothing,b]]
#guard !check xs [emptyGoal]
#guard !check [sub a (lo 1),sub b (hi 0)] [emptyGoal]
#guard !check [sub a (lo 1),sub a (.maxCard 0 inv none)] [emptyGoal]
#guard !check [sub a (lo 1),sub a (.maxCard 0 p fill)] [emptyGoal]

end L4Factoidal.OWL.CardinalBoundsCheck.Tests

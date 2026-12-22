import L4Factoidal.OWL.FiniteVerification

/-! Controls for search limits, model verification and semantic answers. -/
namespace L4Factoidal.OWL.Verification.Tests
open L4Factoidal.RDF Struct

private def a : WfIri := ⟨"urn:A",rfl⟩
private def b : WfIri := ⟨"urn:B",rfl⟩
private def p : WfIri := ⟨"urn:p",rfl⟩
private def i : WfIri := ⟨"urn:i",rfl⟩
private def j : WfIri := ⟨"urn:j",rfl⟩

private def answer (xs : List Axiom) (goal : Option (List Axiom) := none)
    (limits : Finite.Limits := {}) :=
  (solve limits xs goal).map fun e => (e.answer,e.objects)

private def complements : List Axiom :=
  [.equivalentClasses [] [.cls a,.complement (.cls b)]]
private def pair : List Axiom :=
  [.differentIndividuals [] [.named i,.named j]]
private def functional : List Axiom :=
  [.objectPropertyCharacteristic [] .functional (.prop p),
   .objectPropertyAssertion [] (.prop p) (.named i) (.named i),
   .objectPropertyAssertion [] (.prop p) (.named j) (.named j)]
private def edge := Axiom.objectPropertyAssertion [] (.prop p) (.named i) (.named j)
private def atI := Axiom.classAssertion [] (.cls a) (.named i)
private def atJ := Axiom.classAssertion [] (.cls a) (.named j)
private def unqualified := Axiom.classAssertion []
  (.someValuesFrom (.prop p) (.cls DS.thing)) (.named i)

#guard answer [] == some (true,some 1)
#guard answer [] (some []) == some (true,none)
#guard answer complements == some (true,some 1)
#guard answer complements none {maxAxioms := 0} == none
#guard answer (complements ++ complements) == answer complements
#guard answer pair == some (true,some 2)
#guard answer (functional ++ pair) == some (true,some 2)
#guard answer [atI] (some [atJ]) == some (false,some 2)
#guard answer [atI] (some [atJ]) {maxAssignments := 0} == none
#guard answer [atI] (some [atI]) == some (true,none)
#guard answer [edge] (some [unqualified]) == some (true,none)
#guard answer [unqualified] (some [
  .objectPropertyAssertion [] (.prop p) (.named i) (.anon "fresh")]) == some (true,none)
#guard answer [unqualified] == some (true,some 1)
#guard answer [atI, .classAssertion [] (.complement (.cls a)) (.named i)] == some (false,none)
#guard answer pair (some [.differentIndividuals [] [.named j,.named i]]) == some (true,none)

-- Scalar assignments for the same IRI in different entity positions
-- are independent. All ordinary class and relation bits cannot be equal.
#guard answer [.declaration [] .objectProperty a, atI,
  .negativeObjectPropertyAssertion [] (.prop a) (.named i) (.named i)] == some (true,some 1)

-- Without bit enumeration, the seeded singleton can still account for
-- a nominal, class inclusion and a property with the same IRI.
private def seeded : List Axiom :=
  [.equivalentClasses [] [.oneOf [.named i],.cls a],.subClassOf [] (.cls a) (.cls b),
   .negativeObjectPropertyAssertion [] (.prop a) (.named i) (.named i)]
#guard answer seeded none {maxBits := 0} == some (true,some 1)
#guard answer seeded.reverse none {maxBits := 0} == some (true,some 1)
#guard (Finite.search {maxBits := 0}
  (.classAssertion [] (.complement (.cls b)) (.named i) :: seeded) none).isNone

-- Universal restrictions are true when the proposed property is empty.
-- Propagate their truth through an intersection, then verify from scratch.
private def throughUniversal : List Axiom :=
  [.equivalentClasses [] [.cls a,.allValuesFrom (.prop p) (.cls DS.nothing)],
   .equivalentClasses [] [.cls b,.intersection [.cls a,.cls DS.thing]],
   .negativeObjectPropertyAssertion [] (.prop p) (.named i) (.named j)]
#guard answer throughUniversal none {maxBits := 0} == some (true,some 1)
#guard answer throughUniversal.reverse none {maxBits := 0} == some (true,some 1)
-- Denying one edge leaves room for a self-loop when i and j differ.
-- Excluding all successors instead forces membership of both classes.
private def outside := Axiom.classAssertion [] (.complement (.cls b)) (.named i)
private def noEdges := Axiom.classAssertion [] (.maxCard 0 (.prop p) none) (.named i)
#guard answer (outside :: throughUniversal) none {maxBits := 0} == some (true,some 2)
#guard (Finite.search {maxBits := 0} (noEdges :: outside :: throughUniversal) none).isNone

-- Every supplied witness can be checked without the producer.
private def one : Finite.Model 0 := {}
private def two : Finite.Model 1 where
  named t := if t == i then 0 else 1
#guard (Finite.verify pair none 0 one).isNone
#guard (Finite.verify pair none 0 two).isSome
#guard (Finite.verify [] (some pair) 1 one).isSome
#guard (Finite.verify [] (some pair) 1 two).isNone
#guard (Finite.verify [] (some pair) 0 one).isNone

-- The producer caps the eager bit vector enumeration even when callers
-- request a larger number. A refused candidate leaves the answer open.
#guard ({} : Finite.Limits).bitBudget == 6
#guard ({maxBits := 1000} : Finite.Limits).bitBudget == 12

private def chain := Axiom.subObjectPropertyOf [] (.chain [.prop p,.prop p]) (.prop p)
#guard (Finite.search {maxChainLength := 1} (chain :: pair) none).isNone
#guard (Finite.search {maxChainLength := 2} (chain :: pair) none).isSome
#guard (Finite.search {maxChainLength := 0} [chain] none).isSome

private def nested : Nat → ClassExpr
  | 0 => .cls DS.thing
  | k+1 => .exactCard 5 (.prop p) (some (nested k))
private def deep := Axiom.classAssertion [] (nested 24) (.named i)
private def shallow := Axiom.classAssertion []
  (.complement (.intersection [.cls DS.thing, nested 2])) (.named i)
-- Testing all paths on four objects would require 4^24 leaf visits.
#guard (Finite.search {maxDepth := 1000} [deep] none).isNone
#guard (Finite.search {maxDepth := 1} (shallow :: pair) none).isNone
#guard (Finite.search {maxDepth := 2} (shallow :: pair) none).isSome
#guard (Finite.search {maxDepth := 0} [shallow] none).isSome
-- The restrictions apply to the conclusion as well. Independent
-- verification can still accept a supplied counterinterpretation.
#guard (Finite.search {maxDepth := 1} pair (some [deep])).isNone
#guard (Finite.verify pair (some [deep]) 1 two).isSome

-- Two independent premises force an exact number of successors.
private def lower := Axiom.subClassOf [] (.cls a) (.minCard 2 (.prop p) none)
private def upper := Axiom.subClassOf [] (.cls a) (.maxCard 2 (.prop p) none)
private def exactTwo := Axiom.subClassOf [] (.cls a) (.exactCard 2 (.prop p) none)
#guard answer [upper,lower] (some [exactTwo]) == some (true,none)
#guard ((solve {} [lower,upper,upper] (some [exactTwo])).map (·.description)) ==
    some "L4Factoidal.OWL.CardinalBoundsCheck.check"
#guard answer [upper] (some [exactTwo]) != some (true,none)
#guard answer [lower] (some [exactTwo]) != some (true,none)

private def tautology := Axiom.classAssertion [] (.union [.cls a,.complement (.cls a)]) (.named i)
#guard ((solve {} [] (some [tautology])).map (·.description)) ==
    some "L4Factoidal.OWL.BooleanClassCheck.check"
#guard answer [] (some [atI]) != some (true,none)

end L4Factoidal.OWL.Verification.Tests

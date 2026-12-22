/-
Cardinality diagrams over structural axioms. Positive controls count in
both directions along a map. The contradiction needs the complete set
of constraints. Reordering or repeating axioms cannot affect either test.
-/
import L4Factoidal.OWL.ProductCardinalityCheck

namespace L4Factoidal.OWL.ProductCardinalityCheck.Tests
open L4Factoidal.RDF Struct

private def root : WfIri := ⟨"urn:root", rfl⟩
private def a : WfIri := ⟨"urn:a", rfl⟩
private def b : WfIri := ⟨"urn:b", rfl⟩
private def d : WfIri := ⟨"urn:d", rfl⟩
private def p : WfIri := ⟨"urn:p", rfl⟩
private def pi : WfIri := ⟨"urn:pi", rfl⟩
private def q : WfIri := ⟨"urn:q", rfl⟩
private def qi : WfIri := ⟨"urn:qi", rfl⟩
private def r : WfIri := ⟨"urn:r", rfl⟩
private def ri : WfIri := ⟨"urn:ri", rfl⟩

private def mapFacts (src dst f g : WfIri) (k : Nat) : List Axiom :=
  [.objectPropertyCharacteristic [] .functional (.prop f),
   .inverseObjectProperties [] (.prop g) (.prop f),
   .objectPropertyDomain [] (.prop f) (.cls src),
   .objectPropertyRange [] (.prop f) (.cls dst),
   .equivalentClasses [] [.someValuesFrom (.prop f) (.cls dst), .cls src],
   .equivalentClasses [] [.cls dst, .exactCard k (.prop g) none]]

private def base := Axiom.equivalentClasses [] [.oneOf [.named d], .cls root]
private def diagram (n m k : Nat) : List Axiom :=
  [base, .classAssertion [] (.cls DS.thing) (.named d), .declaration [] .cls a] ++
    mapFacts a root p pi n ++ mapFacts b a q qi m ++ mapFacts b root r ri k

#guard consistent (diagram 2 3 6)
#guard consistent (diagram 20 30 600)
#guard consistent (diagram 200 300 60000)
#guard consistent (diagram (10^20) (10^30) (10^50))
#guard !inconsistent (diagram 2 3 6)
#guard inconsistent (diagram 20 30 601)
#guard inconsistent (diagram 20 30 599)
#guard inconsistent (diagram (10^20) (10^30) (10^50+1))
#guard !consistent (diagram 20 30 601)
#guard consistent ((diagram 2 3 6).reverse ++ diagram 2 3 6)
#guard inconsistent ((diagram 2 3 5).reverse ++ diagram 2 3 5)

-- The size discrepancy does not contradict a graph with no singleton
-- target specified, or one in which a cell may belong to several rows.
#guard !inconsistent (diagram 2 3 5).tail
#guard !inconsistent ([base] ++ mapFacts a root p pi 2 ++
  (mapFacts b a q qi 3).tail ++ mapFacts b root r ri 5)
#guard !inconsistent ([base] ++ mapFacts a root p pi 2 ++
  mapFacts b a q qi 3 ++ mapFacts a root r ri 5)
#guard !inconsistent ([base] ++ mapFacts a root p pi 2 ++
  mapFacts b a q qi 3 ++ (mapFacts b root r ri 5).drop 2)

-- Extra axioms must be checked for a model. A proved contradiction
-- survives extension by arbitrary axioms.
private def extra := Axiom.classAssertion [] (.cls DS.nothing) (.named d)
#guard !consistent (extra :: diagram 2 3 6)
#guard inconsistent (extra :: diagram 2 3 5)

-- Distinct projections and positive factors are hypotheses of this
-- construction. The counting argument for a clash still allows zero.
#guard !consistent ([base] ++ mapFacts a root p pi 2 ++
  mapFacts b a q qi 3 ++ mapFacts b root p ri 6)
#guard !consistent ([base] ++ mapFacts a root p pi 2 ++
  mapFacts b a q qi 3 ++ mapFacts b root DS.topObject ri 6)
#guard !consistent (diagram 0 3 0)
#guard inconsistent (diagram 0 3 1)

end L4Factoidal.OWL.ProductCardinalityCheck.Tests

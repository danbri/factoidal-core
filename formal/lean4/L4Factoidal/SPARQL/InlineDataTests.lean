/-
Checks for VALUES blocks. Rows with UNDEF, repeated rows, empty data
and a block with no columns exercise different cardinality cases.
-/
import L4Factoidal.SPARQL.InlineDataRefinement

namespace L4Factoidal.SPARQL.BagRefinement.InlineDataTests

open L4Factoidal.RDF
open BagSpec
open AlgebraSpec (mult)

private def a : Term := .iri ⟨"urn:a", rfl⟩
private def b : Term := .iri ⟨"urn:b", rfl⟩
private def vars := ["x", "y"]
private def rows : List (List (Option Term)) :=
  [[none, some b], [some a, none], [none, some b], [none, none], [some a, some b]]

/-- UNDEF leaves its own variable absent. A row of all UNDEF contributes
the empty mapping, and the second occurrence of the first row counts. -/
theorem counts (result : Bag) (h : InlineData vars rows result) :
    result.card (mapping [("y", b)]) = 2 ∧
    result.card (mapping [("x", a)]) = 1 ∧
    result.card (mapping []) = 1 ∧
    result.card (mapping [("x", a), ("y", b)]) = 1 ∧
    result.card (mapping [("x", b)]) = 0 := by
  rw [h.unique (values_spec vars rows (by decide) (by simp [rows, vars]))]
  simp only [card_mapping]
  decide

theorem rejects_deduplication :
    ¬ InlineData vars rows (bag [[("y", b)], [("x", a)], [], [("x", a), ("y", b)]]) := by
  intro h
  have bad := (counts _ h).1
  rw [card_mapping] at bad
  exact absurd bad (by decide)

/-- VALUES () {} and VALUES () { () () } are observably different. -/
theorem empty_blocks (x y : Bag) (hx : InlineData [] [] x) (hy : InlineData [] [[], []] y) :
    (∀ μ, x.card μ = 0) ∧ y.card (mapping []) = 2 := by
  refine ⟨fun μ => hx.2.2 μ, ?_⟩
  rw [hy.unique (values_spec _ _ (by decide) (by simp)), card_mapping]
  decide

/-- These blocks violate the conditions of the 1.2 draft §19.7,
even where the raw evaluator could return a list of bindings. -/
theorem rejects_bad_blocks (result : Bag) :
    ¬ InlineData ["x", "x"] [[some a, some b]] result ∧
    ¬ InlineData vars [[some a]] result ∧
    ¬ InlineData vars [[some a, none, some b]] result := by
  simp [InlineData, vars]

#guard mult [] (evalValues ["x"] [[none], [some a], [none]]) == 2
#guard mult [("x", a)] (evalValues ["x"] [[none], [some a], [none]]) == 1
#guard mult [("y", b)] (evalValues vars rows) == 2

#print axioms counts
#print axioms rejects_deduplication
#print axioms empty_blocks
#print axioms rejects_bad_blocks

end L4Factoidal.SPARQL.BagRefinement.InlineDataTests

/-
OWL 2 RDF-Based Semantics (2012), Tables 5.3 and 5.6.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Recover the actual pairs of resources for each finite restriction
predicate. The auxiliary pairs have no matching onProperty source.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed
variable {M : Family} (n : Numbers M)

private theorem unique (x : U M) (k : Point) (nd : dup k = false) :
    tag x = k ↔ x = .base k :=
  ⟨fun e => pin e (e.symm ▸ nd),by rintro rfl; rfl⟩

/-- Witness invariant.
Says: both restrictions select the empty property.
Does not say: restrictions generally select a unique property. -/
theorem link (x y : U M) :
    extension n (prop 15) x y ↔ (x = cls 4 ∨ x = cls 5) ∧ y = prop 24 := by
  have cert : ∀ i j : Point, Rel linkMask i j ↔ (i = cc 4 ∨ i = cc 5) ∧ j = pp 24 := by
    unfold Rel
    decide +kernel
  change Rel linkMask (tag x) (tag y) ↔ _
  rw [cert,unique x (cc 4) (by decide),unique x (cc 5) (by decide),unique y (pp 24) (by decide)]
  rfl

/-- Witness invariant.
Says: just one of these existential edges shares an onProperty source.
Does not say: every such restriction has an instance. -/
theorem someLink (x y : U M) :
    extension n (prop 33) x y ↔
      (x = cls 5 ∧ y = cls 4) ∨ (x = cls 1 ∧ y = cls 6) := by
  have cert : ∀ i j : Point, Rel someMask i j ↔
      (i = cc 5 ∧ j = cc 4) ∨ (i = cc 1 ∧ j = cc 6) := by
    unfold Rel
    decide +kernel
  change Rel someMask (tag x) (tag y) ↔ _
  rw [cert,unique x (cc 5) (by decide),unique y (cc 4) (by decide),
    unique x (cc 1) (by decide),unique y (cc 6) (by decide)]
  rfl

/-- Witness invariant.
Says: just one of these universal edges shares an onProperty source.
Does not say: other interpretations omit further pairs. -/
theorem allLink (x y : U M) :
    extension n (prop 32) x y ↔ (x = cls 4 ∧ y = cls 5) ∨
      (x = cls 0 ∧ (y = cls 0 ∨ y = cls 1)) ∨ (x = cls 1 ∧ y = cls 2) := by
  have cert : ∀ i j : Point, Rel allMask i j ↔ (i = cc 4 ∧ j = cc 5) ∨
      (i = cc 0 ∧ (j = cc 0 ∨ j = cc 1)) ∨ (i = cc 1 ∧ j = cc 2) := by
    unfold Rel
    decide +kernel
  change Rel allMask (tag x) (tag y) ↔ _
  rw [cert,unique x (cc 4) (by decide),unique y (cc 5) (by decide),
    unique x (cc 0) (by decide),unique y (cc 0) (by decide),unique y (cc 1) (by decide),
    unique x (cc 1) (by decide),unique y (cc 2) (by decide)]
  rfl

#print axioms link
#print axioms someLink
#print axioms allLink
end L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed

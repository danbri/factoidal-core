/-
OWL 2 Structural Specification §11.2, 2009 and 2012 Recommendations.
https://www.w3.org/TR/2009/REC-owl2-syntax-20091027/#The_Restrictions_on_the_Axiom_Closure
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#The_Restrictions_on_the_Axiom_Closure

Compare the anonymous-individual restrictions on the same written
axiom closure after standardising anonymous individuals apart.
-/
import L4Factoidal.OWL.RootedExtension

namespace L4Factoidal.OWL.Struct.DL
open Structural Anon2009

/-- Adjacency comes from an assertion in the written axiom set. Its
anonymous endpoints occur there regardless of assertion direction. -/
theorem Anon2009.edge_vertices (written : Axiom → Prop) (x y : String)
    (edge : Anon.Edge (image axiomId written) x y) :
    vertices written x ∧ vertices written y := by
  obtain ⟨_, ⟨a, mem, rfl⟩, joins⟩ := edge
  cases a <;> simp only [axiomId, Anon.Joins] at joins
  exact ⟨⟨_, mem, .inr (joins.imp And.left And.right)⟩,
    ⟨_, mem, .inr (joins.symm.imp And.left And.right)⟩⟩

/-- If any anonymous individual occurs, a single vertex meeting the
named attachment bound suffices for the first edition. Its witness
forest can connect separate components of the asserted graph using
extra parent-child links. The chosen root must itself occur in Ax. -/
theorem anonymous2009_iff (written : Axiom → Prop) :
    Anonymous2009 written ↔
      (∀ a, image axiomId written a → Anon.AxiomPositions a) ∧
      Anon.Forest (image axiomId written) ∧
      Anon.Unique (image axiomId written) ∧
      (∀ x, vertices written x → ∃ y, vertices written y ∧
        Anon.AtMostOne (Anon.Attachment (image axiomId written) y)) := by
  constructor
  · rintro ⟨positions, child, w⟩
    refine ⟨positions, w.asserted_forest, w.asserted_unique, ?_⟩
    intro x hx
    obtain ⟨r, root, _⟩ := w.forest.rooted x hx
    exact ⟨r, root.1, w.bound r root⟩
  · rintro ⟨positions, forest, unique, bound⟩
    refine ⟨positions, ?_⟩
    by_cases used : ∃ x, vertices written x
    · obtain ⟨x, hx⟩ := used
      obtain ⟨r, hr, one⟩ := bound x hx
      obtain ⟨child, rooted, covers, sole⟩ := rooted_extension (edge_vertices written) forest hr
      refine ⟨child, rooted, covers, fun a b _ => unique a b, ?_⟩
      intro y hy
      rw [sole y hy]
      exact one
    · -- No vertex means no edge and no obligation to supply a root.
      refine ⟨fun _ _ => False, ?_, ?_, ?_, ?_⟩
      · exact ⟨fun h => h.elim, fun h => h.elim, fun x hx => (used ⟨x, hx⟩).elim⟩
      · exact fun x y e => (used ⟨x, (edge_vertices written x y e).1⟩).elim
      · exact fun _ _ h => h.elim
      · exact fun x root => (used ⟨x, root.1⟩).elim

/-- The 2012 requirement supplies a suitable vertex in each component.
Starting from an actual occurrence, even a walk of length zero yields
a vertex of the first edition. Its axiom position rules are shared. -/
theorem Anonymous.first_edition {written : Axiom → Prop}
    (ok : Anonymous (image axiomId written)) : Anonymous2009 written := by
  apply (anonymous2009_iff written).mpr
  obtain ⟨positions, forest, unique, bound⟩ := ok
  refine ⟨fun a ha => (positions a ha).1, forest, unique, ?_⟩
  intro x hx
  obtain ⟨y, path, one⟩ := bound x
  refine ⟨y, ?_, one⟩
  cases path with
  | refl => exact hx
  | step _ e => exact (edge_vertices written _ _ e).2

#print axioms Anon2009.edge_vertices
#print axioms anonymous2009_iff
#print axioms Anonymous.first_edition
end L4Factoidal.OWL.Struct.DL

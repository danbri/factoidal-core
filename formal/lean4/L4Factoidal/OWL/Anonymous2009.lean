/-
OWL 2 Structural Specification, 27 October 2009, §11.2,
Restrictions on the Usage of Anonymous Individuals.
https://www.w3.org/TR/2009/REC-owl2-syntax-20091027/#The_Restrictions_on_the_Axiom_Closure

The first edition quantifies over a rooted forest on the anonymous
individuals in Ax. It requires a parent-child edge for each assertion
between anonymous individuals. It does not demand an assertion for
every parent-child edge. The 2012 text instead constructs its graph
from the assertions and adds a restriction on class expressions.
-/
import L4Factoidal.OWL.GlobalAnonymous
import L4Factoidal.OWL.AnonymousScope

namespace L4Factoidal.OWL.Struct.DL
open Structural

namespace Anon2009

/-- All and only the anonymous individuals of the scoped axiom
closure, including occurrences in annotations and class expressions. -/
def vertices (written : Axiom → Prop) (x : String) : Prop :=
  ∃ a, written a ∧ uses a x

/-- The first argument of child is the parent. -/
def Root (V : String → Prop) (child : String → String → Prop) (x : String) : Prop :=
  V x ∧ ∀ y, ¬ child y x

/-- A forest of rooted trees, including singleton trees. Every
vertex has a finite path from a parentless vertex. This excludes
rootless infinite components without bounding the height, branching
or number of trees. -/
structure RootedForest (V : String → Prop) (child : String → String → Prop) : Prop where
  endpoints : ∀ {x y}, child x y → V x ∧ V y
  parent : ∀ {x y z}, child x z → child y z → x = y
  rooted : ∀ x, V x → ∃ r, Root V child r ∧ Anon.Reach child r x

/-- The three conditions on the forest in the 2009 Recommendation.
In the last bullet we read the bare a as a named individual, in
contrast to the blank node notation _:x. Assertions are compared by
structural identity, independently of any semantic interpretation. -/
structure Witness (V : String → Prop) (ax : AxiomId → Prop)
    (child : String → String → Prop) : Prop where
  forest : RootedForest V child
  covers : ∀ x y, Anon.Edge ax x y → child x y ∨ child y x
  unique : ∀ x y, child x y →
    Anon.AtMostOne (fun a => ax a ∧ Anon.Joins (.anon x) (.anon y) a)
  bound : ∀ r, Root V child r → Anon.AtMostOne (Anon.Attachment ax r)

variable {V : String → Prop} {child : String → String → Prop} {ax : AxiomId → Prop}
  {r s x y z : String}

/-- Different roots cannot reach the same vertex. -/
theorem RootedForest.root_unique (F : RootedForest V child)
    (hr : Root V child r) (hs : Root V child s)
    (a : Anon.Reach child r x) (b : Anon.Reach child s x) : r = s := by
  induction a with
  | refl =>
    cases b with
    | refl => rfl
    | step _ e => exact (hr.2 _ e).elim
  | step _ e ih =>
    cases b with
    | refl => exact (hs.2 _ e).elim
    | step prev last =>
      cases F.parent e last
      exact ih prev

private theorem prepend (e : child x y) (path : Anon.Reach child y z) :
    Anon.Reach child x z := by
  induction path with
  | refl => exact .step .refl e
  | step _ h ih => exact .step ih h

/-- A directed cycle would move back along the path to a root,
contradicting absence of a parent there. -/
theorem RootedForest.acyclic (F : RootedForest V child) (e : child x y) :
    ¬ Anon.Reach child y x := by
  obtain ⟨r, root, path⟩ := F.rooted y (F.endpoints e).2
  induction path generalizing x with
  | refl => exact (root.2 _ e).elim
  | step _ last ih =>
    cases F.parent last e
    intro back
    cases back with
    | refl => exact ih last .refl
    | step prev step => exact ih step (prepend last prev)

/-- Below a child y, crossing the parent edge is the only way out
of its subtree. This applies to undirected steps in either direction. -/
private theorem subtree (F : RootedForest V child) (e : child x y) {u w : String}
    (step : child u w) (keep : ¬ (u = x ∧ w = y)) :
    Anon.Reach child y u ↔ Anon.Reach child y w := by
  refine ⟨fun h => .step h step, ?_⟩
  intro h
  cases h with
  | refl => exact (keep ⟨F.parent step e, rfl⟩).elim
  | step prev last =>
    cases F.parent step last
    exact prev

/-- Even with the extra parent-child edges allowed by the first
edition, every asserted anonymous edge is a bridge. -/
theorem Witness.asserted_forest (w : Witness V ax child) : Anon.Forest ax := by
  intro x y asserted path
  have separates {a b : String} (e : child a b)
      (pair : (a = x ∧ b = y) ∨ (a = y ∧ b = x)) :
      Anon.Reach child b x ↔ Anon.Reach child b y := by
    have go {v : String} (p : Anon.Reach (Anon.Cut ax x y) x v) :
        Anon.Reach child b x ↔ Anon.Reach child b v := by
      induction p with
      | refl => rfl
      | step _ cut ih =>
        apply ih.trans
        rcases w.covers _ _ cut.1 with edge | edge
        · apply subtree w.forest e edge
          rintro ⟨rfl, rfl⟩
          exact cut.2 pair
        · symm
          apply subtree w.forest e edge
          rintro ⟨rfl, rfl⟩
          exact cut.2 (pair.elim (fun h => .inr h.symm) (fun h => .inl h.symm))
    exact go path
  rcases w.covers _ _ asserted with e | e
  · exact w.forest.acyclic e ((separates e (.inl ⟨rfl, rfl⟩)).mpr .refl)
  · exact w.forest.acyclic e ((separates e (.inr ⟨rfl, rfl⟩)).mp .refl)

/-- Parent direction cannot distinguish two assertions with the
same unordered pair of anonymous endpoints. -/
theorem Witness.asserted_unique (w : Witness V ax child) : Anon.Unique ax := by
  intro x y a b ha hb
  have flip {t : AxiomId} (h : Anon.Joins (.anon x) (.anon y) t) :
      Anon.Joins (.anon y) (.anon x) t := by
    cases t <;> simp only [Anon.Joins] at h ⊢ <;> exact h.symm
  rcases w.covers x y ⟨a, ha⟩ with e | e
  · exact w.unique _ _ e _ _ ha hb
  · exact w.unique _ _ e _ _ ⟨ha.1, flip ha.2⟩ ⟨hb.1, flip hb.2⟩

end Anon2009

/-- Anonymous individual restrictions of the first edition alone.
The input is the written axiom closure after standardisation apart.
The four prohibited axiom forms coincide with the axiom part of
the second edition. There is no additional class-position clause. -/
def Anonymous2009 (written : Axiom → Prop) : Prop :=
  (∀ a, image axiomId written a → Anon.AxiomPositions a) ∧
  ∃ child, Anon2009.Witness (Anon2009.vertices written) (image axiomId written) child

#print axioms Anon2009.RootedForest.root_unique
#print axioms Anon2009.RootedForest.acyclic
#print axioms Anon2009.Witness.asserted_forest
#print axioms Anon2009.Witness.asserted_unique
end L4Factoidal.OWL.Struct.DL

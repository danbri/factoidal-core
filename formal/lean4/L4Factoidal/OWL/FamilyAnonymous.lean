/-
OWL 2 Structural Specification §§3.4, 5.6.2 and 11.2, second edition.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#The_Restrictions_on_the_Axiom_Closure

Standardising anonymous individuals apart preserves entire connected
components when passing from an importer's axiom closure to an imported
ontology's closure. This matters for the existential witness per tree.
-/
import L4Factoidal.OWL.FamilySyntax

namespace L4Factoidal.OWL.Struct.DL.Family
open Structural Imports Anon

/-- A walk avoiding both orientations of one edge in a subset also
avoids them in the larger graph. No scoping assumption is needed here. -/
private theorem forest_subset {ax bx : AxiomId → Prop} (good : Forest ax)
    (sub : ∀ a, bx a → ax a) : Forest bx := by
  have up {x y : String} (e : Edge bx x y) : Edge ax x y := by
    obtain ⟨a, mem, joins⟩ := e
    exact ⟨a, sub _ mem, joins⟩
  intro x y edge walk
  apply good x y (up edge)
  have lift {z} (h : Anon.Reach (Cut bx x y) x z) : Anon.Reach (Cut ax x y) x z := by
    induction h with
    | refl => exact .refl
    | step _ e ih => exact .step ih ⟨up e.1, e.2⟩
  exact lift walk

private theorem joins_uses {a : Axiom} {x : String} {i : Individual}
    (h : Joins (.anon x) i (axiomId a)) : uses a x := by
  cases a <;> simp only [axiomId, Joins] at h
  exact .inr (h.imp And.left And.right)

variable {Id : Type} {F : Family Id} {root o : Id} {x y : String}

private def present (F : Family Id) (o : Id) (x : String) : Prop :=
  ∃ a, F.axiomSet o a ∧ uses a x

/-- If a label belongs to the smaller closure, every axiom using
the label comes from the same source, hence is present there too. -/
private theorem same_source {a : Axiom} (here : present F o x)
    (fromRoot : F.axiomSet root a) (hit : uses a x) : F.axiomSet o a := by
  obtain ⟨b, ⟨i, path, hb⟩, hx⟩ := here
  obtain ⟨j, _, ha⟩ := fromRoot
  have eq := F.apart i j b a x hb ha hx hit
  exact ⟨j, eq ▸ path, ha⟩

private theorem component (here : present F o x)
    (walk : Anon.Reach (Edge (F.identities root)) x y) :
    Anon.Reach (Edge (F.identities o)) x y ∧ present F o y := by
  induction walk with
  | refl => exact ⟨.refl, here⟩
  | step _ e ih =>
    obtain ⟨_, ⟨a, mem, rfl⟩, joins⟩ := e
    have localMem := same_source ih.2 mem (joins_uses joins)
    have localEdge : Edge (F.identities o) _ _ := ⟨_, ⟨a, localMem, rfl⟩, joins⟩
    obtain ⟨_, ⟨b, hb, rfl⟩, rev⟩ := edge_symm localEdge
    exact ⟨.step ih.1 localEdge, b, hb, joins_uses rev⟩

/-- A witness for a present vertex remains reachable in the imported
closure. A label absent there has no attachments and witnesses itself. -/
private theorem named_imported (path : Closure F.edge root o)
    (good : NamedBound (F.identities root)) : NamedBound (F.identities o) := by
  intro x
  by_cases here : present F o x
  · obtain ⟨y, walk, bound⟩ := good x
    refine ⟨y, (component here walk).1, ?_⟩
    exact fun a b ha hb => bound a b
      ⟨identities_subset path a ha.1, ha.2⟩ ⟨identities_subset path b hb.1, hb.2⟩
  · refine ⟨x, .refl, ?_⟩
    rintro _ _ ⟨⟨a, mem, rfl⟩, _, joins⟩ _
    exact (here ⟨a, mem, joins_uses joins⟩).elim

/-- The anonymous-individual conditions descend along imports, including
cycles. An arbitrary subset of axioms can split a tree and lose its
witness, so the named attachment argument uses the family's apartness. -/
theorem anonymous_imported (path : Closure F.edge root o)
    (good : Anonymous (F.identities root)) : Anonymous (F.identities o) := by
  have sub := identities_subset path
  obtain ⟨positions, forest, unique, bound⟩ := good
  exact ⟨fun a h => positions a (sub a h), forest_subset forest sub,
    fun x y a b ha hb => unique x y a b ⟨sub a ha.1, ha.2⟩ ⟨sub b hb.1, hb.2⟩,
    named_imported path bound⟩

#print axioms anonymous_imported
end L4Factoidal.OWL.Struct.DL.Family

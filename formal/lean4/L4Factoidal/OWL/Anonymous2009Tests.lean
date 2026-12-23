import L4Factoidal.OWL.Anonymous2009

/-! First-edition §11.2 controls. Each comparison uses one written
axiom closure, with the same structural identities in both editions. -/
namespace L4Factoidal.OWL.Struct.DL.Anon2009.Tests
open Structural L4Factoidal.RDF

private def i : WfIri := ⟨"urn:ind", rfl⟩
private def p : ObjPropExpr := .prop ⟨"urn:prop", rfl⟩
private def x := Individual.anon "x"
private def y := Individual.anon "y"

private def singleton (a : Axiom) (b : Axiom) : Prop := b = a
private def assertion (c : ClassExpr) : Axiom := .classAssertion [] c (.named i)

private theorem class_only (c : ClassExpr) :
    Anonymous2009 (singleton (assertion c)) := by
  constructor
  · rintro _ ⟨_, rfl, rfl⟩
    trivial
  refine ⟨fun _ _ => False, ⟨?_, ?_, ?_, ?_⟩⟩
  · exact ⟨fun h => h.elim, fun h => h.elim,
      fun z hz => ⟨z, ⟨hz, fun _ h => h⟩, .refl⟩⟩
  · rintro _ _ ⟨_, ⟨_, rfl, rfl⟩, h⟩
    exact False.elim h
  · exact fun _ _ h => h.elim
  · rintro _ _ _ _ ⟨⟨_, rfl, rfl⟩, _, h⟩ _
    exact False.elim h

theorem one_of :
    let src := singleton (assertion (.oneOf [x]))
    Anonymous2009 src ∧ ¬ Anonymous (image axiomId src) := by
  refine ⟨class_only _, fun h => ?_⟩
  have a := (h.1 _ ⟨assertion (.oneOf [x]), rfl, rfl⟩).2
  exact ((Position.inClass_iff _ _).mp a).1 x List.mem_cons_self

theorem has_value :
    let src := singleton (assertion (.hasValue p x))
    Anonymous2009 src ∧ ¬ Anonymous (image axiomId src) := by
  refine ⟨class_only _, fun h => ?_⟩
  have a := (h.1 _ ⟨assertion (.hasValue p x), rfl, rfl⟩).2
  exact ((Position.inClass_iff _ _).mp a).1

private def left := Axiom.objectPropertyAssertion [] p x (.named i)
private def right := Axiom.objectPropertyAssertion [] p (.named i) x
private def free := Axiom.classAssertion [] (.cls i) y
private def busy (a : Axiom) := a = left ∨ a = right
private def together (a : Axiom) := busy a ∨ a = free

private theorem overloaded {src : Axiom → Prop} (l : src left) (r : src right) :
    ¬ Anon.AtMostOne (Anon.Attachment (image axiomId src) "x") := by
  intro one
  have eq := one _ _ ⟨⟨left, l, rfl⟩, i, .inl ⟨rfl, rfl⟩⟩
    ⟨⟨right, r, rfl⟩, i, .inr ⟨rfl, rfl⟩⟩
  cases eq

private theorem busy_vertex (z : String) : vertices busy z ↔ z = "x" := by
  constructor
  · rintro ⟨_, rfl | rfl, h⟩ <;>
      simpa [left, right, uses, annotationsUse, x, eq_comm] using h
  · rintro rfl
    exact ⟨left, .inl rfl, .inr (.inl rfl)⟩

/-- A parent invented outside Ax would incorrectly admit this case.
With only one vertex the forest has to make it a root. -/
theorem no_fresh_parent : ¬ Anonymous2009 busy := by
  rintro ⟨_, child, w⟩
  obtain ⟨r, root, _⟩ := w.forest.rooted "x" ((busy_vertex _).mpr rfl)
  obtain rfl := (busy_vertex r).mp root.1
  exact overloaded (src := busy) (.inl rfl) (.inr rfl) (w.bound _ root)

private theorem vertices_iff (z : String) :
    vertices together z ↔ z = "x" ∨ z = "y" := by
  constructor
  · rintro ⟨a, b | rfl, h⟩
    · exact .inl ((busy_vertex z).mp ⟨a, b, h⟩)
    · right
      simpa [free, uses, annotationsUse, exprUses, y, eq_comm] using h
  · rintro (rfl | rfl)
    · exact ⟨left, .inl (.inl rfl), .inr (.inl rfl)⟩
    · exact ⟨free, .inr rfl, .inr (.inr rfl)⟩

private theorem isolated (u v : String) :
    ¬ Anon.Edge (image axiomId together) u v := by
  rintro ⟨_, ⟨a, h, rfl⟩, j⟩
  rcases h with (rfl | rfl) | rfl <;>
    simp [left, right, free, axiomId, Anon.Joins] at j

private def child (u v : String) := u = "y" ∧ v = "x"

private theorem rooted : RootedForest (vertices together) child := by
  constructor
  · rintro _ _ ⟨rfl, rfl⟩
    exact ⟨(vertices_iff _).mpr (.inr rfl), (vertices_iff _).mpr (.inl rfl)⟩
  · exact fun h k => h.1.trans k.1.symm
  · intro z hz
    refine ⟨"y", ⟨(vertices_iff _).mpr (.inr rfl), fun _ h => ?_⟩, ?_⟩
    · exact (by decide : "y" ≠ "x") h.2
    rcases (vertices_iff _).mp hz with rfl | rfl
    · exact .step .refl ⟨rfl, rfl⟩
    · exact .refl

/-- The class assertion supplies a second isolated vertex y. In
2009 the witness can place x below y without asserting this link.
In 2012 the graph has two singleton components. No assertion or
semantic identification of the individuals is added. -/
theorem joining_components :
    Anonymous2009 together ∧ ¬ Anonymous (image axiomId together) := by
  constructor
  · constructor
    · rintro _ ⟨a, h, rfl⟩
      rcases h with (rfl | rfl) | rfl <;> trivial
    refine ⟨child, rooted, fun u v e => (isolated u v e).elim, ?_, ?_⟩
    · exact fun u v _ a _ ha _ => (isolated u v ⟨a, ha⟩).elim
    · rintro z root _ _ ⟨⟨a, h, rfl⟩, j, link⟩ _
      have eq : z = "y" := ((vertices_iff _).mp root.1).resolve_left
        (fun e => root.2 "y" ⟨rfl, e⟩)
      subst z
      rcases h with (rfl | rfl) | rfl <;>
        simp [left, right, free, x, axiomId, Anon.Joins] at link
  · intro h
    exact overloaded (src := together) (.inl (.inl rfl)) (.inl (.inr rfl))
      (Anon.isolated_bound h.2.2.2 (isolated "x"))

theorem no_self_loop : ¬ Anonymous2009 (singleton (.objectPropertyAssertion [] p x x)) := by
  rintro ⟨_, _, w⟩
  exact w.asserted_forest "x" "x" ⟨_, ⟨_, rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩ .refl

theorem negative : ¬ Anonymous2009 (singleton (.negativeObjectPropertyAssertion [] p x y)) :=
  fun h => (h.1 _ ⟨_, rfl, rfl⟩).2.1

private def edge := Axiom.objectPropertyAssertion [] p x y
private def back := Axiom.objectPropertyAssertion [] p y x

/-- The witness makes y the parent, even though the assertion has x
as its subject. Parent direction is independent of assertion order. -/
theorem reverse_witness : Anonymous2009 (singleton edge) := by
  have same : vertices (singleton edge) = vertices together := by
    funext z
    apply propext
    rw [vertices_iff]
    simp [vertices, singleton, edge, uses, annotationsUse, x, y, eq_comm]
  constructor
  · rintro _ ⟨_, rfl, rfl⟩
    trivial
  refine ⟨child, same.symm ▸ rooted, ?_, ?_, ?_⟩
  · rintro u v ⟨_, ⟨_, rfl, rfl⟩, joins⟩
    rcases joins with ⟨h, k⟩ | ⟨h, k⟩
    · exact .inr ⟨(Individual.anon.inj k).symm, (Individual.anon.inj h).symm⟩
    · exact .inl ⟨(Individual.anon.inj k).symm, (Individual.anon.inj h).symm⟩
  · rintro _ _ _ _ _ ⟨⟨_, rfl, rfl⟩, _⟩ ⟨⟨_, rfl, rfl⟩, _⟩
    rfl
  · rintro _ _ _ _ ⟨⟨_, rfl, rfl⟩, _, joins⟩ _
    simp [edge, axiomId, Anon.Joins, x, y] at joins

theorem both_directions : ¬ Anonymous2009 (fun a => a = edge ∨ a = back) := by
  rintro ⟨_, _, w⟩
  have eq := w.asserted_unique "x" "y" _ _
    ⟨⟨edge, .inl rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩
    ⟨⟨back, .inr rfl, rfl⟩, .inr ⟨rfl, rfl⟩⟩
  simp [edge, back, axiomId, x, y] at eq

#print axioms one_of
#print axioms has_value
#print axioms no_fresh_parent
#print axioms joining_components
#print axioms no_self_loop
#print axioms negative
#print axioms reverse_witness
#print axioms both_directions
end L4Factoidal.OWL.Struct.DL.Anon2009.Tests

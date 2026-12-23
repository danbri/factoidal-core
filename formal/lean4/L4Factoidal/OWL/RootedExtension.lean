/-
OWL 2 Structural Specification, 27 October 2009, §11.2.
https://www.w3.org/TR/2009/REC-owl2-syntax-20091027/#The_Restrictions_on_the_Axiom_Closure

An asserted forest can be extended to a rooted tree on its given
universe with any specified vertex as root. Additional child links
belong to the 2009 witness alone. No assertions are inserted in Ax.
-/
import L4Factoidal.OWL.Anonymous2009

namespace L4Factoidal.OWL.Struct.DL.Anon2009
open Structural Anon

variable {ax : AxiomId → Prop} {r s x y z : String}

private theorem trans {E : String → String → Prop}
    (a : Reach E x y) (b : Reach E y z) : Reach E x z := by
  induction b with
  | refl => exact a
  | step _ last ih => exact .step ih last

/-- Select on the set of vertices of the component, so the choice
is constant along every edge. Prefer r whenever available. -/
private theorem centers (ax : AxiomId → Prop) (r : String) :
    ∃ f : String → String, f r = r ∧ (∀ u, Reach (Edge ax) (f u) u) ∧
      ∀ u v, Edge ax u v → f u = f v := by
  classical
  let pick := fun C : String → Prop =>
    if C r then r else if h : ∃ u, C u then h.choose else r
  refine ⟨fun v => pick (fun u => Reach (Edge ax) u v), ?_, ?_, ?_⟩
  · exact if_pos Reach.refl
  · intro v
    have existsV : ∃ u, Reach (Edge ax) u v := ⟨v, .refl⟩
    change Reach (Edge ax) (pick (fun u => Reach (Edge ax) u v)) v
    unfold pick
    split
    · assumption
    · exact existsV.choose_spec
  · intro u v edge
    apply congrArg pick
    funext t
    exact propext ⟨fun h => .step h edge, fun h => .step h (edge_symm edge)⟩

private theorem backwards (p : Reach (Cut ax y x) s x) :
    Reach (Cut ax x y) x s := by
  have reverse {v : String} (path : Reach (Cut ax y x) s v) :
      Reach (Cut ax x y) v s := by
    induction path with
    | refl => exact .refl
    | step _ e ih =>
      refine trans (.step .refl ⟨edge_symm e.1, ?_⟩) ih
      exact fun h => e.2 (h.elim (fun k => .inl k.symm) (fun k => .inr k.symm))
  exact reverse p

/-- On a walk from s to z, every edge whose removal makes z
unreachable and which is incident to z must be the edge of first
entry. If x and y differed, both cuts could be avoided until then,
and at least one could also be avoided at that step. -/
private theorem same_parent (path : Reach (Edge ax) s z)
    (hx : ¬ Reach (Cut ax x z) s z) (hy : ¬ Reach (Cut ax y z) s z) : x = y := by
  apply Decidable.byContradiction
  intro ne
  have both {v : String} (p : Reach (Edge ax) s v) :
      Reach (Cut ax x z) s v ∧ Reach (Cut ax y z) s v := by
    induction p with
    | refl => exact ⟨.refl, .refl⟩
    | @step u v _ e ih =>
      have away : u ≠ z := fun eq => hx (eq ▸ ih.1)
      have step {t} (keep : ¬ (u = t ∧ v = z)) : Cut ax t z u v :=
        ⟨e, fun bad => bad.elim keep (fun hit => away hit.1)⟩
      by_cases hit : v = z
      · subst v
        by_cases eq : u = x
        · exact (hy (.step ih.2 (step fun h => ne (eq.symm.trans h.1)))).elim
        · exact (hx (.step ih.1 (step fun h => eq h.1))).elim
      · exact ⟨.step ih.1 (step fun h => hit h.2), .step ih.2 (step fun h => hit h.2)⟩
  exact hx (both path).1

/-- A path from a parentless root can traverse an undirected edge
in either direction. A backward step returns to the unique parent. -/
private theorem follow {V : String → Prop} {child : String → String → Prop}
    (root : Root V child r)
    (parent : ∀ {u v w}, child u w → child v w → u = v)
    (cover : ∀ u v, Edge ax u v → child u v ∨ child v u)
    (start : Reach child r s) (p : Reach (Edge ax) s x) : Reach child r x := by
  induction p with
  | refl => exact start
  | step _ e ih =>
    rcases cover _ _ e with direct | back
    · exact .step ih direct
    cases ih with
    | refl => exact (root.2 _ back).elim
    | step prev last =>
      cases parent last back
      exact prev

/-- Orient each asserted edge toward the side cut off from the
component representative. Join each other representative to r.
The argument also works for infinite sets of axioms and labels. -/
theorem rooted_extension {V : String → Prop} {ax : AxiomId → Prop} {r : String}
    (ends : ∀ x y, Edge ax x y → V x ∧ V y) (forest : Forest ax) (hr : V r) :
    ∃ child, RootedForest V child ∧
      (∀ x y, Edge ax x y → child x y ∨ child y x) ∧
      (∀ x, Root V child x → x = r) := by
  obtain ⟨f, preferred, path, same⟩ := centers ax r
  let child := fun u v =>
    (Edge ax u v ∧ ¬ Reach (Cut ax u v) (f v) v) ∨
    (u = r ∧ V v ∧ v ≠ r ∧ f v = v)
  have root : Root V child r := by
    refine ⟨hr, ?_⟩
    rintro _ (⟨_, no⟩ | ⟨_, _, ne, _⟩)
    · exact no (by rw [preferred]; exact .refl)
    · exact ne rfl
  have parent : ∀ {u v w}, child u w → child v w → u = v := by
    rintro u v w (⟨_, a⟩ | ⟨hu, _, _, hu'⟩) (⟨_, b⟩ | ⟨hv, _, _, hv'⟩)
    · exact same_parent (path w) a b
    · exact (a (by rw [hv']; exact .refl)).elim
    · exact (b (by rw [hu']; exact .refl)).elim
    · exact hu.trans hv.symm
  have cover : ∀ u v, Edge ax u v → child u v ∨ child v u := by
    intro u v e
    by_cases walk : Reach (Cut ax u v) (f v) v
    · refine .inr (.inl ⟨edge_symm e, ?_⟩)
      intro back
      rw [same u v e] at back
      exact forest u v e (trans (backwards back) walk)
    · exact .inl (.inl ⟨e, walk⟩)
  have all (v) (hv : V v) : Reach child r v := by
    have inside {u} (p : Reach (Edge ax) u v) : V u := by
      induction p with
      | refl => exact hv
      | step _ e ih => exact ih (ends _ _ e).1
    have stable {u w} (p : Reach (Edge ax) u w) : f u = f w := by
      induction p with
      | refl => rfl
      | step _ e ih => exact ih.trans (same _ _ e)
    refine follow root parent cover ?_ (path v)
    by_cases eq : f v = r
    · rw [eq]
      exact .refl
    · exact .step .refl (.inr ⟨rfl, inside (path v), eq, stable (path v)⟩)
  refine ⟨child, ⟨?_, parent, fun v hv => ⟨r, root, all v hv⟩⟩, cover, ?_⟩
  · rintro u v (⟨e, _⟩ | ⟨rfl, hv, _, _⟩)
    · exact ends u v e
    · exact ⟨hr, hv⟩
  · intro v h
    cases all v h.1 with
    | refl => rfl
    | step _ last => exact (h.2 _ last).elim

#print axioms rooted_extension
end L4Factoidal.OWL.Struct.DL.Anon2009

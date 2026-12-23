/-
Each pair or triple of resources can be studied on a projection
preserving these particular equalities. On the sample itself, the
lower relation is exact. Outside the sample it provides a sufficient
condition, and the upper relation provides a necessary condition.
-/
import L4Factoidal.OWL.RdfBased.Model.Edges
import L4Factoidal.OWL.RdfBased.Model.Invariance
import L4Factoidal.OWL.RdfBased.Model.MatrixFacts

namespace L4Factoidal.OWL.RdfBased.Model

def SimpleNode : Node → Prop
  | .neg .. => False
  | _ => True

theorem embed_simple (x : Point) : SimpleNode (embed x) := by
  revert x
  unfold embed
  intro x
  repeat' first | split | exact True.intro

theorem unextended {p : Pred} (s : p ≠ 11) (d : p ≠ 12) {x : Node}
    (h : SimpleNode x) (y : Node) : edge p x y ↔ Rel (lo p) (point x) (point y) := by
  rw [edge.eq_def,if_neg s,if_neg d]
  apply or_iff_left
  cases x <;> first | exact id | exact h.elim

/-- All 64 representatives coexist in the infinite domain. -/
theorem sample (p : Pred) (x y : Point) : edge p (embed x) (embed y) ↔ Rel (lo p) x y := by
  have eq : embed x = embed y ↔ x = y := ⟨embed_injective,congrArg embed⟩
  by_cases s : p = 11
  · subst p
    exact (same _ _).trans (eq.trans (diag_iff x y).symm)
  by_cases d : p = 12
  · subst p
    exact (different _ _).trans ((not_congr eq).trans (diff_iff x y).symm)
  rw [unextended s d (embed_simple x),point_embed,point_embed]

private theorem extra {p : Pred} {y a : Node} {q : Pred} {b : Node} {v : Bool} {e : Prop}
    (h : links p y a q b v e) : Rel (hi p) 61 (point y) := by
  rcases h with ⟨rfl,_⟩ | ⟨rfl,rfl⟩ | ⟨rfl,_⟩ | ⟨rfl,_,rfl,_,lit,_⟩
  · exact (by unfold Rel; decide +kernel : ∀ i : Point, Rel (hi 20) 61 i) (point y)
  · rw [point_prop]
    exact (by unfold Rel; decide +kernel : ∀ k : Pred, Rel (hi 23) 61 (pp k)) q
  · exact (by unfold Rel; decide +kernel : ∀ i : Point, Rel (hi 21) 61 i) (point y)
  · exact (by unfold Mem Rel; decide +kernel :
      ∀ i : Point, Mem (ext 2) i → Rel (hi 22) 61 i) (point y) lit

theorem member_project {f : Node → Point} (block : ∀ a, Block (f a) = Block (point a))
    (c : Kind) (x : Node) : member c x ↔ Mem (ext c) (f x) := by
  unfold member ext
  rw [← ext_block c (point x),← ext_block c (f x),block]

theorem bounds {f : Node → Point} {x y : Node}
    (block : ∀ a, Block (f a) = Block (point a)) (sep : f x = f y → x = y) (p : Pred) :
    (Rel (lo p) (f x) (f y) → edge p x y) ∧ (edge p x y → Rel (hi p) (f x) (f y)) := by
  by_cases s : p = 11
  · subst p
    rw [diag_fixed,same]
    exact ⟨fun h => sep ((diag_iff _ _).mp h),fun h => (diag_iff _ _).mpr (congrArg f h)⟩
  by_cases d : p = 12
  · subst p
    rw [diff_fixed,different]
    exact ⟨fun h e => (diff_iff _ _).mp h (congrArg f e),
      fun h => (diff_iff _ _).mpr (fun e => h (sep e))⟩
  have hs : p.val ≠ 11 := fun e => s (Fin.ext e)
  have hd : p.val ≠ 12 := fun e => d (Fin.ext e)
  unfold lo hi
  rw [← lower_block p hs hd,← upper_block p hs hd,block,block,lower_block p hs hd,
    upper_block p hs hd,edge.eq_def,if_neg s,if_neg d]
  refine ⟨Or.inl,?_⟩
  rintro (h | h)
  · exact below_at (includes p) _ h
  · cases x <;> first | contradiction | exact extra h

theorem project (x y z : Node) :
    ∃ f : Node → Point, (f x = f y → x = y) ∧ (f y = f z → y = z) ∧ (f x = f z → x = z) ∧
      ∀ p : Pred, (Rel (lo p) (f x) (f y) → edge p x y) ∧ (edge p x y → Rel (hi p) (f x) (f y)) ∧
        (Rel (lo p) (f y) (f z) → edge p y z) ∧ (edge p y z → Rel (hi p) (f y) (f z)) ∧
        (Rel (lo p) (f x) (f z) → edge p x z) ∧ (edge p x z → Rel (hi p) (f x) (f z)) := by
  obtain ⟨f,b,h,k,j⟩ := project_three x y z
  exact ⟨f,h,k,j,fun p => ⟨(bounds b h p).1,(bounds b h p).2,(bounds b k p).1,
    (bounds b k p).2,bounds b j p⟩⟩

#print axioms sample
#print axioms bounds
#print axioms project
end L4Factoidal.OWL.RdfBased.Model

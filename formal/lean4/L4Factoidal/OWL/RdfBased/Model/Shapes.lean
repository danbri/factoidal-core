/-
Resource sorts and sequence targets in the model of OWL 2 RDF-Based
Semantics §5. The finite checks below concern entire rows or columns.
Their conclusions apply to all nodes, including arbitrarily nested
negative property assertions.
-/
import L4Factoidal.OWL.RdfBased.Model.Edges
import L4Factoidal.OWL.RdfBased.Model.MatrixFacts

namespace L4Factoidal.OWL.RdfBased.Model

/-! ## Relations between properties and classes -/

private theorem as_class {x : Node} (h : member 0 x) : ∃ c, x = cls c := by
  have bounds : ∀ i : Point, (ext 0).testBit i.val = true → 25 ≤ i.val ∧ i.val < 45 := by
    decide +kernel
  have range := bounds (point x) h
  let c : Kind := ⟨(point x).val - 25,by omega⟩
  refine ⟨c,(point_eq_of_lt (by omega)).trans (congrArg Node.fixed ?_)⟩
  apply Fin.ext
  simp only [c]
  omega

private theorem typed_edge (p : Pred) (s t : Kind) (lt : p.val < 11)
    (ok : below (lo p) (rows (cc s).val) = true ∧ below (lo p) (cols (cc t).val) = true)
    {x y : Node} (e : edge p x y) : member s x ∧ member t y := by
  have hit := (ordinary (p := p) (by omega) x y).mp e
  exact ⟨(rows_iff s _ (point y)).mp (below_at ok.1 _ hit),
    (cols_iff t (point x) _).mp (below_at ok.2 _ hit)⟩

/-- Domain and range relate a property to a class. -/
theorem pc (p : Pred) (h : p.val = 1 ∨ p.val = 2) {x y : Node} (e : edge p x y) :
    (∃ r, x = prop r) ∧ ∃ c, y = cls c := by
  obtain ⟨hx,hy⟩ := typed_edge p 1 0 (by omega) (by clear e; revert p; decide +kernel) e
  exact ⟨(member_ip _).mp hx,as_class hy⟩

/-- Subproperty, property equivalence, disjointness and inverse. -/
theorem properties (p : Pred) (h : p.val = 3 ∨ p.val = 5 ∨ p.val = 7 ∨ p.val = 9)
    {x y : Node} (e : edge p x y) : (∃ r, x = prop r) ∧ ∃ q, y = prop q := by
  obtain ⟨hx,hy⟩ := typed_edge p 1 1 (by omega) (by clear e; revert p; decide +kernel) e
  exact ⟨(member_ip _).mp hx,(member_ip _).mp hy⟩

/-- Subclass, class equivalence, disjointness and complement. -/
theorem classes (p : Pred) (h : p.val = 4 ∨ p.val = 6 ∨ p.val = 8 ∨ p.val = 10)
    {x y : Node} (e : edge p x y) : (∃ d, x = cls d) ∧ ∃ c, y = cls c := by
  obtain ⟨hx,hy⟩ := typed_edge p 0 0 (by omega) (by clear e; revert p; decide +kernel) e
  exact ⟨as_class hx,as_class hy⟩

/-! ## Relations with a single possible target -/

private def linkRow (p : Pred) (i : Point) : Nat :=
  (lo p >>> (i.val * width)) % 2 ^ width

private theorem link_bit (p : Pred) (i j : Point) :
    Rel (lo p) i j ↔ (linkRow p i).testBit j.val = true := by
  unfold Rel linkRow
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,decide_eq_true j.isLt,Bool.true_and]

private theorem to_fixed (p : Pred) (hp : 15 ≤ p.val ∧ p.val ≤ 19) (k : Fin 46)
    (select : Point → Prop) [DecidablePred select]
    (shape : ∀ i : Point, linkRow p i = if select i then 2^k.val else 0) (x y : Node) :
    edge p x y ↔ select (point x) ∧ y = .fixed k := by
  rw [ordinary (by omega),link_bit,shape]
  by_cases active : select (point x)
  · rw [if_pos active,Nat.testBit_two_pow,decide_eq_true_eq,and_iff_right active,eq_comm]
    have eq := point_eq_fixed (x := y) (i := k)
    rw [Fin.ext_iff] at eq
    exact eq
  · simp [active]

private theorem is_cls (x : Node) (c : Kind) : point x = cc c ↔ x = cls c :=
  point_eq_fixed (i := ⟨25 + c.val,by omega⟩)

private theorem is_prop (x : Node) (p : Pred) : point x = pp p ↔ x = prop p :=
  point_eq_prop x p

/-- A property whose sole pair connects the universal class and the
universal object property. The default name assignment still uses
the empty relation for owl:onProperty. -/
theorem restriction_link (x y : Node) : edge 15 x y ↔ x = cls 4 ∧ y = prop 13 := by
  rw [to_fixed 15 (by decide) 13 (fun i => i = cc 4) (by decide +kernel),is_cls]
  rfl

theorem empty_link (x : Node) : edge 16 x nil ↔ x = cls 5 := by
  have mask : ∀ i, Rel (lo 16) i 45 ↔ i = cc 5 := by unfold Rel; decide +kernel
  rw [ordinary (by decide)]
  change Rel (lo 16) (point x) 45 ↔ _
  simp only [mask,is_cls]

theorem full_link (x : Node) : edge 27 x nil ↔ x = cls 4 := by
  have mask : ∀ i, Rel (lo 27) i 45 ↔ i = cc 4 := by unfold Rel; decide +kernel
  rw [ordinary (by decide)]
  change Rel (lo 27) (point x) 45 ↔ _
  simp only [mask,is_cls]

theorem chain_link (x : Node) : edge 18 x nil ↔ x = prop 11 ∨ x = prop 13 := by
  have mask : ∀ i, Rel (lo 18) i 45 ↔ i = pp 11 ∨ i = pp 13 := by unfold Rel; decide +kernel
  rw [ordinary (by decide)]
  change Rel (lo 18) (point x) 45 ↔ _
  simp only [mask,is_prop]

theorem key_link (x : Node) : edge 19 x nil ↔ x = cls 5 ∨ x = cls 7 ∨ x = cls 8 := by
  have mask : ∀ i, Rel (lo 19) i 45 ↔ i = cc 5 ∨ i = cc 7 ∨ i = cc 8 := by unfold Rel; decide +kernel
  rw [ordinary (by decide)]
  change Rel (lo 19) (point x) 45 ↔ _
  simp only [mask,is_cls]

#print axioms pc
#print axioms properties
#print axioms classes
#print axioms restriction_link
#print axioms empty_link
#print axioms full_link
#print axioms chain_link
#print axioms key_link

end L4Factoidal.OWL.RdfBased.Model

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

private theorem as_property {x : Node} (h : member 1 x) : ∃ r, x = prop r := by
  have bounds : ∀ i : Point, (ext 1).testBit i.val = true → i.val < 25 := by
    decide +kernel
  have lt := bounds (point x) h
  exact ⟨⟨_,lt⟩,point_eq_of_lt (by omega)⟩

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
  exact ⟨as_property hx,as_class hy⟩

/-- Subproperty, property equivalence, disjointness and inverse. -/
theorem properties (p : Pred) (h : p.val = 3 ∨ p.val = 5 ∨ p.val = 7 ∨ p.val = 9)
    {x y : Node} (e : edge p x y) : (∃ r, x = prop r) ∧ ∃ q, y = prop q := by
  obtain ⟨hx,hy⟩ := typed_edge p 1 1 (by omega) (by clear e; revert p; decide +kernel) e
  exact ⟨as_property hx,as_property hy⟩

/-- Subclass, class equivalence, disjointness and complement. -/
theorem classes (p : Pred) (h : p.val = 4 ∨ p.val = 6 ∨ p.val = 8 ∨ p.val = 10)
    {x y : Node} (e : edge p x y) : (∃ d, x = cls d) ∧ ∃ c, y = cls c := by
  obtain ⟨hx,hy⟩ := typed_edge p 0 0 (by omega) (by clear e; revert p; decide +kernel) e
  exact ⟨as_class hx,as_class hy⟩

/-! ## Relations with sole possible target rdf:nil -/

private def linkRow (p : Pred) (i : Point) : Nat :=
  (lo p >>> (i.val * 64)) % 2 ^ 64

private theorem link_bit (p : Pred) (i j : Point) :
    Rel (lo p) i j ↔ (linkRow p i).testBit j.val = true := by
  unfold Rel linkRow
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,decide_eq_true j.isLt,Bool.true_and]

private theorem to_nil (p : Pred) (hp : 15 ≤ p.val ∧ p.val ≤ 19)
    (select : Point → Prop) [DecidablePred select]
    (shape : ∀ i : Point, linkRow p i = if select i then 2^45 else 0) (x y : Node) :
    edge p x y ↔ select (point x) ∧ y = nil := by
  rw [ordinary (by omega),link_bit,shape]
  by_cases active : select (point x)
  · rw [if_pos active,Nat.testBit_two_pow,decide_eq_true_eq,and_iff_right active,eq_comm]
    have eq : point y = (45 : Point) ↔ y = nil := point_eq_fixed (i := 45)
    rw [Fin.ext_iff] at eq
    exact eq
  · simp [active]

private theorem is_cls (x : Node) (c : Kind) : point x = cc c ↔ x = cls c :=
  point_eq_fixed (i := ⟨25 + c.val,by omega⟩)

private theorem is_prop (x : Node) (p : Pred) : point x = pp p ↔ x = prop p :=
  point_eq_fixed (i := ⟨p.val,by omega⟩)

theorem nil_link (x y : Node) : edge 15 x y ↔ y = nil := by
  rw [to_nil 15 (by decide) (fun _ => True) (by decide +kernel),true_and]

theorem empty_link (x y : Node) : edge 16 x y ↔ x = cls 5 ∧ y = nil := by
  rw [to_nil 16 (by decide) (fun i => i = cc 5) (by decide +kernel),is_cls]

theorem full_link (x y : Node) : edge 17 x y ↔ x = cls 4 ∧ y = nil := by
  rw [to_nil 17 (by decide) (fun i => i = cc 4) (by decide +kernel),is_cls]

theorem chain_link (x y : Node) : edge 18 x y ↔ (x = prop 11 ∨ x = prop 13) ∧ y = nil := by
  rw [to_nil 18 (by decide) (fun i => i = pp 11 ∨ i = pp 13) (by decide +kernel),
    is_prop,is_prop]

theorem key_link (x y : Node) :
    edge 19 x y ↔ (x = cls 5 ∨ x = cls 7 ∨ x = cls 8) ∧ y = nil := by
  rw [to_nil 19 (by decide) (fun i => i = cc 5 ∨ i = cc 7 ∨ i = cc 8) (by decide +kernel),
    is_cls,is_cls,is_cls]

#print axioms pc
#print axioms properties
#print axioms classes
#print axioms nil_link
#print axioms empty_link
#print axioms full_link
#print axioms chain_link
#print axioms key_link

end L4Factoidal.OWL.RdfBased.Model

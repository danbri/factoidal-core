/-
OWL 2 Structural Specification (2012), §11.2, Restriction on the
Property Hierarchy.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#The_Restrictions_on_the_Axiom_Closure

The order is a relation on the occurring expressions. The first
condition in the Recommendation says OP1 and OP2 (object properties)
where the other conditions use OPE (object property expressions).
We keep that quantification, including the direction of each expression.
No traversal order, enumeration, bound or decision procedure is needed.
-/
import L4Factoidal.OWL.GlobalRoles
import L4Factoidal.OWL.GlobalChains

namespace L4Factoidal.OWL.Struct.DL
open Structural

/-- An order on AllOPE is represented by its graph, extended by
false outside that set. The first condition equates the two left
orientations with a named right operand. -/
structure PropertyOrder (ax : AxiomId → Prop) (lt : RoleRelation) : Prop where
  endpoints : ∀ {p q}, lt p q → AllOPE ax p ∧ AllOPE ax q
  irrefl : ∀ p, ¬ lt p p
  trans : ∀ {p q r}, lt p q → lt q r → lt p r
  inverse : ∀ p q, lt (.prop p) (.prop q) ↔ lt (.inverse p) (.prop q)
  compatible : ∀ {p q}, lt p q → ¬ Reach ax q p
  chains : Chains ax lt

def Regular (ax : AxiomId → Prop) : Prop := ∃ lt, PropertyOrder ax lt

/-- The least relation containing the comparisons needed by every
chain and closed under the inverse condition and transitivity. -/
inductive Forced (ax : AxiomId → Prop) : RoleRelation where
  | chain {p q} : Comparison ax p q → Forced ax p q
  | forward {p q} : Forced ax (.prop p) (.prop q) → Forced ax (.inverse p) (.prop q)
  | backward {p q} : Forced ax (.inverse p) (.prop q) → Forced ax (.prop p) (.prop q)
  | trans {p q r} : Forced ax p q → Forced ax q r → Forced ax p r

variable {ax : AxiomId → Prop} {p q : ObjPropExpr} {lt : RoleRelation}

theorem Forced.ends (h : Forced ax p q) : AllOPE ax p ∧ AllOPE ax q := by
  induction h with
  | chain cmp =>
    obtain ⟨_, _, ha, _, _, _, mem, _⟩ := cmp
    exact ⟨AllOPE.chain_member ha mem, AllOPE.chain_target ha⟩
  | forward _ ih | backward _ ih => exact ⟨ih.1.inv_mem, ih.2⟩
  | trans _ _ a b => exact ⟨a.1, b.2⟩

theorem Forced.least (h : Forced ax p q) (order : PropertyOrder ax lt) : lt p q := by
  induction h with
  | chain cmp => exact (chains_iff ax lt).mp order.chains _ _ cmp
  | forward _ ih => exact (order.inverse _ _).mp ih
  | backward _ ih => exact (order.inverse _ _).mpr ih
  | trans _ _ a b => exact order.trans a b

/-- A clash with the reflexive part of the hierarchy already
excludes a cycle of strict comparisons. -/
theorem regular_iff (ax : AxiomId → Prop) :
    Regular ax ↔ ∀ p q, Forced ax p q → ¬ Reach ax q p := by
  constructor
  · rintro ⟨_, order⟩ _ _ forced
    exact order.compatible (forced.least order)
  · intro ok
    exact ⟨Forced ax, {
      endpoints := Forced.ends
      irrefl := fun p h => ok p p h (.refl h.ends.1)
      trans := Forced.trans
      inverse := fun _ _ => ⟨Forced.forward, Forced.backward⟩
      compatible := fun {_ _} => ok _ _
      chains := (chains_iff ax _).mpr fun _ _ => Forced.chain
    }⟩

theorem Forced.no_cycle (h : Forced ax p p) : ¬ Regular ax :=
  fun ok => (regular_iff ax).mp ok _ _ h (.refl h.ends.1)

theorem Forced.conflict (h : Forced ax p q) (back : Reach ax q p) : ¬ Regular ax :=
  fun ok => (regular_iff ax).mp ok _ _ h back

theorem Forced.mono {other : AxiomId → Prop} (h : Forced ax p q)
    (sub : ∀ a, ax a → other a) : Forced other p q := by
  induction h with
  | chain cmp =>
    obtain ⟨anns, ps, ha, n, req⟩ := cmp
    exact .chain ⟨anns, ps, sub _ ha, n, req⟩
  | forward _ ih => exact ih.forward
  | backward _ ih => exact ih.backward
  | trans _ _ a b => exact a.trans b

theorem Regular.subset {other : AxiomId → Prop} (ok : Regular ax)
    (sub : ∀ a, other a → ax a) : Regular other :=
  (regular_iff other).mpr fun p q f r => (regular_iff ax).mp ok p q (f.mono sub) (r.mono sub)

/-- No comparisons are required for an ontology without chains
or one in which every chain is exempt. -/
theorem regular_of_no_comparisons (no : ∀ p q, ¬ Comparison ax p q) : Regular ax := by
  have absent {p q} (h : Forced ax p q) : False := by
    induction h with
    | chain c => exact no _ _ c
    | forward _ ih | backward _ ih | trans _ _ ih _ => exact ih
  exact (regular_iff ax).mpr fun _ _ h => (absent h).elim

/-- A sufficient certificate. A ranking of this kind is convenient
for examples. Regularity itself requires neither a natural-number
ranking nor a total order. -/
theorem regular_of_rank (rank : ObjPropExpr → Nat)
    (inverse : ∀ i, rank (.prop i) = rank (.inverse i))
    (mono : ∀ p q, Step ax p q → rank p ≤ rank q)
    (small : Chains ax (fun p q => rank p < rank q)) : Regular ax := by
  have strict {p q} (f : Forced ax p q) : rank p < rank q := by
    induction f with
    | chain cmp => exact (chains_iff ax _).mp small _ _ cmp
    | forward _ ih => rwa [← inverse]
    | backward _ ih => rwa [inverse]
    | trans _ _ a b => exact Nat.lt_trans a b
  have weak {p q} (r : Reach ax p q) : rank p ≤ rank q := by
    induction r with
    | refl => exact Nat.le_refl _
    | step _ step ih => exact Nat.le_trans ih (mono _ _ step)
  exact (regular_iff ax).mpr fun _ _ f r => Nat.not_le_of_gt (strict f) (weak r)

#print axioms Regular.subset
#print axioms regular_of_rank
#print axioms Forced.least
#print axioms regular_iff
#print axioms Forced.no_cycle
#print axioms Forced.conflict
#print axioms regular_of_no_comparisons
end L4Factoidal.OWL.Struct.DL

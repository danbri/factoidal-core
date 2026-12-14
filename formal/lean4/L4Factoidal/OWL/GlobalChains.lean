/-
OWL 2 Structural Specification (2012), §11.2, Restriction on the
Property Hierarchy, third condition.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#The_Restrictions_on_the_Axiom_Closure

The input to this clause is an ordered chain of at least two
expressions. It is important to compare expressions, including
their direction, when deciding whether a position is recursive.
-/
import L4Factoidal.OWL.StructuralEquivalence

namespace L4Factoidal.OWL.Struct.DL
open Structural

abbrev RoleRelation := ObjPropExpr → ObjPropExpr → Prop

/-- The five alternatives, in the order of the Recommendation. -/
def ChainCondition (lt : RoleRelation) (ps : List ObjPropExpr) (target : ObjPropExpr) : Prop :=
  target = .prop DS.topObject ∨
  ps = [target, target] ∨
  (∀ p ∈ ps, lt p target) ∨
  (∃ rest, ps = target :: rest ∧ ∀ p ∈ rest, lt p target) ∨
  (∃ init, ps = init ++ [target] ∧ ∀ p ∈ init, lt p target)

/-- A comparison must hold if the operand occurs in the chain
and survives every applicable exception. The two recursive cases
can overlap. Removing one end of a longer chain with the target
at both ends still leaves an occurrence of the target. -/
def Required (ps : List ObjPropExpr) (target p : ObjPropExpr) : Prop :=
  target ≠ .prop DS.topObject ∧ ps ≠ [target, target] ∧ p ∈ ps ∧
  (∀ rest, ps = target :: rest → p ∈ rest) ∧
  (∀ init, ps = init ++ [target] → p ∈ init)

private theorem overlap {p q : ObjPropExpr} {tail init : List ObjPropExpr}
    (h : p :: tail = init ++ [p]) (mem : q ∈ tail) : q ∈ init := by
  cases init with
  | nil =>
    have e : tail = [] := (List.cons.inj h).2
    simp [e] at mem
  | cons a front =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    simpa [or_comm] using mem

theorem chain_iff_required (lt : RoleRelation) (ps : List ObjPropExpr) (target : ObjPropExpr) :
    ChainCondition lt ps target ↔ ∀ p, Required ps target p → lt p target := by
  constructor
  · intro ok p
    rintro ⟨ordinary, nontrans, mem, left, right⟩
    rcases ok with top | trans | all | ⟨rest, first, smaller⟩ | ⟨init, last, smaller⟩
    · exact absurd top ordinary
    · exact absurd trans nontrans
    · exact all p mem
    · exact smaller p (left rest first)
    · exact smaller p (right init last)
  · intro required
    by_cases top : target = .prop DS.topObject
    · exact .inl top
    right
    by_cases self : ps = [target, target]
    · exact .inl self
    right
    by_cases first : ∃ rest, ps = target :: rest
    · obtain ⟨rest, rfl⟩ := first
      refine .inr (.inl ⟨rest, rfl, fun p mem => required p
        ⟨top, self, List.mem_cons_of_mem _ mem, ?_, fun _ h => overlap h mem⟩⟩)
      intro tail h
      rw [← (List.cons.inj h).2]
      exact mem
    by_cases last : ∃ init, ps = init ++ [target]
    · obtain ⟨init, rfl⟩ := last
      refine .inr (.inr ⟨init, rfl, fun p mem => required p
        ⟨top, self, List.mem_append_left _ mem, fun rest h => (first ⟨rest, h⟩).elim, ?_⟩⟩)
      intro other h
      rw [← List.append_cancel_right h]
      exact mem
    exact .inl fun p mem => required p ⟨top, self, mem,
      fun rest h => (first ⟨rest, h⟩).elim, fun init h => (last ⟨init, h⟩).elim⟩

/-- Only chains impose order constraints. A single subproperty
contributes to the hierarchy relation in §11.1 instead. -/
def Comparison (ax : AxiomId → Prop) (p q : ObjPropExpr) : Prop :=
  ∃ anns ps, ax (.subObjectPropertyOf anns ps q) ∧ 2 ≤ ps.length ∧ Required ps q p

def Chains (ax : AxiomId → Prop) (lt : RoleRelation) : Prop :=
  ∀ anns ps q, ax (.subObjectPropertyOf anns ps q) → 2 ≤ ps.length →
    ChainCondition lt ps q

theorem chains_iff (ax : AxiomId → Prop) (lt : RoleRelation) :
    Chains ax lt ↔ ∀ p q, Comparison ax p q → lt p q := by
  constructor
  · rintro h p q ⟨anns, ps, ha, n, hp⟩
    exact (chain_iff_required lt ps q).mp (h anns ps q ha n) p hp
  · intro h anns ps q ha n
    exact (chain_iff_required lt ps q).mpr fun p hp => h p q ⟨anns, ps, ha, n, hp⟩

#print axioms chain_iff_required
#print axioms chains_iff
end L4Factoidal.OWL.Struct.DL

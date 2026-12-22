/-
A candidate interpretation for OWL 2 RDF-Based Semantics §§5.8–5.15.
The new facet properties sit strictly below topDataProperty. Omitting a
different source for each one distinguishes the extensions while preserving
all old pairs. Negative assertions can deny any property, including one of
these facets, and can themselves occur at either endpoint.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.Resources

namespace L4Factoidal.OWL.RdfBased.Model.Expanded
open L4Factoidal.RDF
variable {M : Family}

def subP (x y : U M) := Rel (lo 3) (tag x) (tag y) ∧
  (tag x = 14 → tag y = 14 → y = prop 14 ∨ x = y)

def eqP (x y : U M) := member 1 x ∧ x = y

def facetEdge (f : WfIri) (x y : U M) := x ≠ .facet f ∧ member 2 y

def links (p : Pred) (y a : U M) (q : Property) (b : U M) (v : Bool) (present : Prop) :=
  (p = 20 ∧ y = a) ∨ (p = 23 ∧ y = property q) ∨
  (p = 21 ∧ v = false ∧ y = b ∧ ¬ present) ∨
  (p = 22 ∧ v = true ∧ y = b ∧ member 6 (property (M := M) q) ∧ member 2 b ∧ ¬ present)

def edge (p : Pred) (x y : U M) : Prop :=
  if p = 0 then typ x y else if p = 3 then subP x y else
  if p = 4 then subC x y else if p = 5 then eqP x y else
  if p = 6 then eqC x y else if p = 8 then disC x y else
  if p = 11 then x = y else if p = 12 then x ≠ y else
    Rel (lo p) (tag x) (tag y) ∨
      match x with
      | .neg a q b v => links p y a q b v (match q with
        | .inl r => edge r a b
        | .inr f => facetEdge f a b)
      | _ => False
termination_by structural x

def rel (q : Property) (x y : U M) : Prop :=
  match q with
  | .inl p => edge p x y
  | .inr f => facetEdge f x y

def Regular (p : Pred) := p ≠ 0 ∧ p ≠ 3 ∧ p ≠ 4 ∧ p ≠ 5 ∧ p ≠ 6 ∧ p ≠ 8 ∧ p ≠ 11 ∧ p ≠ 12
instance (p : Pred) : Decidable (Regular p) := by unfold Regular; infer_instance

theorem regular {p : Pred} (h : Regular p) (x y : U M) :
    edge p x y ↔ Rel (lo p) (tag x) (tag y) ∨
      match x with
      | .neg a q b v => links p y a q b v (rel q a b)
      | _ => False := by
  obtain ⟨a,b,c,d,e,f,g,i⟩ := h
  rw [edge.eq_def,if_neg a,if_neg b,if_neg c,if_neg d,if_neg e,if_neg f,if_neg g,if_neg i]
  cases x <;> rfl

theorem ordinary {p : Pred} (h : Regular p ∧ (p.val < 20 ∨ 23 < p.val))
    (x y : U M) : edge p x y ↔ Rel (lo p) (tag x) (tag y) := by
  rw [regular h.1]
  apply or_iff_left
  cases x <;> try exact id
  rintro (⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩) <;> revert h <;> decide

theorem type_edge (x y : U M) : edge 0 x y ↔ typ x y := by
  rw [edge.eq_def]
  simp

theorem subP_edge (x y : U M) : edge 3 x y ↔ subP x y := by
  rw [edge.eq_def]
  simp

theorem subC_edge (x y : U M) : edge 4 x y ↔ subC x y := by
  rw [edge.eq_def]
  simp

theorem eqP_edge (x y : U M) : edge 5 x y ↔ eqP x y := by
  rw [edge.eq_def]
  simp

theorem eqC_edge (x y : U M) : edge 6 x y ↔ eqC x y := by
  rw [edge.eq_def]
  simp

theorem disC_edge (x y : U M) : edge 8 x y ↔ disC x y := by
  rw [edge.eq_def]
  simp

theorem same (x y : U M) : edge 11 x y ↔ x = y := by
  rw [edge.eq_def]
  simp

theorem different (x y : U M) : edge 12 x y ↔ x ≠ y := by
  rw [edge.eq_def]
  simp

theorem at_negative {p : Pred} (h : 20 ≤ p.val ∧ p.val ≤ 23)
    (a : U M) (q : Property) (b : U M) (v : Bool) (y : U M) :
    edge p (.neg a q b v) y ↔ links p y a q b v (rel q a b) := by
  have reg : Regular p := by revert h p; decide
  rw [regular reg]
  exact or_iff_right (no_ground_links p h (tag y))

theorem at_source (a : U M) (q : Property) (b : U M) (v : Bool) (y : U M) :
    edge 20 (.neg a q b v) y ↔ y = a := by
  rw [at_negative (by decide)]
  simp [links]

theorem at_property (a : U M) (q : Property) (b : U M) (v : Bool) (y : U M) :
    edge 23 (.neg a q b v) y ↔ y = property q := by
  rw [at_negative (by decide)]
  simp [links]

theorem at_individual (a : U M) (q : Property) (b : U M) (v : Bool) (y : U M) :
    edge 21 (.neg a q b v) y ↔ v = false ∧ y = b ∧ ¬ rel q a b := by
  rw [at_negative (by decide)]
  simp [links]

theorem at_value (a : U M) (q : Property) (b : U M) (v : Bool) (y : U M) :
    edge 22 (.neg a q b v) y ↔ v = true ∧ y = b ∧ member 6 (property (M := M) q) ∧ member 2 b ∧ ¬ rel q a b := by
  rw [at_negative (by decide)]
  simp [links]

#print axioms at_value
#print axioms ordinary
end L4Factoidal.OWL.RdfBased.Model.Expanded

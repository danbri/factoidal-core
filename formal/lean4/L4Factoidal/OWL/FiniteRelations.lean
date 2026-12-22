/-
Checking OWL 2 Direct Semantics (2012), Tables 6 and 10.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

These tests use the proposed interpretation and its fixed assignment of
anonymous individuals. A false result refutes satisfaction under this
assignment. Modelhood quantifies over assignments separately.
-/
import L4Factoidal.OWL.FiniteInterpretation

namespace L4Factoidal.OWL.Finite.Model
open L4Factoidal.RDF Struct

variable {n : Nat} {V : Type} {D : DS.DatatypeMap V}
    (m : Model n) (v : DS.Vocabulary D)

-- The structural distinction of two individual or property expressions
-- is independent of the values assigned to them in the candidate.
local instance : DecidableEq Individual := by
  intro a b
  cases a <;> cases b <;> simp <;> infer_instance

local instance : DecidableEq ObjPropExpr := by
  intro p q
  cases p <;> cases q <;> simp <;> infer_instance

/-- Work backwards from the target. Each suffix has at most n + 1
possible starting points, even if many paths reach the same target.
Repeated links in a chain retain their original positions. -/
private def sources : List ObjPropExpr → Point n → List (Point n)
  | [], y => [y]
  | p :: ps, y =>
    let rest := sources ps y
    (points n).filter fun x => rest.any fun z => m.op p x z

private theorem sources_iff (ps : List ObjPropExpr) (x y : Point n) :
    x ∈ m.sources ps y ↔ (m.interpret v).chain ps x y := by
  induction ps generalizing x with
  | nil => simp only [sources, List.mem_singleton, DS.Interpretation.chain]
  | cons p ps ih =>
    simp only [sources, List.mem_filter, mem_points, true_and, List.any_eq_true,
      ih, m.op_iff v, DS.Interpretation.chain]
    exact exists_congr fun _ => and_comm

private def included (ps : List ObjPropExpr) (q : ObjPropExpr) : Bool :=
  every fun y => (m.sources ps y).all fun x => m.op q x y

private theorem included_iff (ps : List ObjPropExpr) (q : ObjPropExpr) :
    m.included ps q = true ↔
      ∀ x y, (m.interpret v).chain ps x y → (m.interpret v).op q x y := by
  simp only [included, every_iff, List.all_eq_true, m.sources_iff v, m.op_iff v]
  exact ⟨fun h x y => h y x, fun h y x => h x y⟩

private def characteristic (ch : ObjPropChar) (p : ObjPropExpr) : Bool :=
  match ch with
  | .functional => every fun x => every fun y => every fun z =>
    decide (m.op p x y = true → m.op p x z = true → y = z)
  | .inverseFunctional => every fun x => every fun y => every fun z =>
    decide (m.op p x z = true → m.op p y z = true → x = y)
  | .reflexive => every fun x => m.op p x x
  | .irreflexive => every fun x => decide (¬ m.op p x x = true)
  | .symmetric => every fun x => every fun y =>
    decide (m.op p x y = true → m.op p y x = true)
  | .asymmetric => every fun x => every fun y =>
    decide (m.op p x y = true → ¬ m.op p y x = true)
  | .transitive => every fun x => every fun y => every fun z =>
    decide (m.op p x y = true → m.op p y z = true → m.op p x z = true)

private theorem characteristic_iff (ch : ObjPropChar) (p : ObjPropExpr) :
    m.characteristic ch p = true ↔ (m.interpret v).characteristic ch p := by
  cases ch <;> simp only [characteristic, every_iff, decide_eq_true_eq,
    m.op_iff v, DS.Interpretation.characteristic]

/-- The class-dependent clauses (domain, range and class assertions)
and all data-dependent clauses are delegated to other checks. -/
def relations : Axiom → Option Bool
  | .subObjectPropertyOf _ sub sup => some (m.included (Structural.subOperands sub) sup)
  | .equivalentObjectProperties _ ps => some (ps.all fun p => ps.all fun q =>
    every fun x => every fun y => decide (m.op p x y = true ↔ m.op q x y = true))
  | .disjointObjectProperties _ ps => some (ps.all fun p => ps.all fun q =>
    decide (p ≠ q → (every fun x => every fun y =>
      decide (¬ (m.op p x y = true ∧ m.op q x y = true))) = true))
  | .inverseObjectProperties _ p q => some (every fun x => every fun y =>
    decide (m.op p x y = true ↔ m.op q y x = true))
  | .objectPropertyCharacteristic _ ch p => some (m.characteristic ch p)
  | .sameIndividual _ is => some (is.all fun a => is.all fun b => decide (m.ind a = m.ind b))
  | .differentIndividuals _ is =>
    some (is.all fun a => is.all fun b => decide (a ≠ b → m.ind a ≠ m.ind b))
  | .objectPropertyAssertion _ p a b => some (m.op p (m.ind a) (m.ind b))
  | .negativeObjectPropertyAssertion _ p a b =>
    some (decide (¬ m.op p (m.ind a) (m.ind b) = true))
  | _ => none

theorem relations_iff {a : Axiom} {b : Bool} (ok : m.relations a = some b) :
    b = true ↔ (m.interpret v).holds a := by
  unfold relations at ok
  split at ok <;> cases ok
  all_goals simp only [DS.Interpretation.holds, m.included_iff v, m.characteristic_iff v,
    every_iff, List.all_eq_true, decide_eq_true_eq, m.op_iff v, m.ind_eq v]

#print axioms relations_iff

end L4Factoidal.OWL.Finite.Model

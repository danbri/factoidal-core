/-
The collection interpretation uses twenty-four resources for list cells.
This description of their first and rest links is checked against the
actual masks. It gives no bound on the sequences in the specification.
-/
import L4Factoidal.OWL.RdfBased.Model.Diagram

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.ClassList

def position (i : Point) := 34 ≤ i.val ∧ i.val ≤ 39
instance (i : Point) : Decidable (position i) := by unfold position; infer_instance

/-- The list entries represented by each cell. The empty value on
other points does not make those points denote rdf:nil. -/
def contents (i : Point) : List Point :=
  match i.val with
  | 25 => [45,45,45]
  | 26 => [45,45]
  | 27 => [45]
  | 28 => [29,30]
  | 29 => [30,26,29,45]
  | 30 => [26,29,45]
  | 31 => [13,13]
  | 32 => [13]
  | 33 => [29,45]
  | 40 => [30]
  | 42 => [17]
  | 43 => [25,26,30]
  | 44 => [26,30]
  | 55 => [pp 17,pp 0,pp 31]
  | 56 => [pp 0,pp 31]
  | 57 => [pp 31]
  | 58 => [pp 34,pp 35,pp 17]
  | 59 => [pp 35,pp 17]
  | _ => if position i then List.replicate (40 - i.val) 29 else []

def next (i : Point) : Point :=
  match i.val with
  | 25 => 26
  | 26 => 27
  | 28 => 40
  | 29 => 30
  | 30 => 33
  | 31 => 32
  | 33 => 27
  | 34 => 35
  | 35 => 36
  | 36 => 37
  | 37 => 38
  | 38 => 39
  | 43 => 44
  | 44 => 40
  | 55 => 56
  | 56 => 57
  | 58 => 59
  | 59 => 42
  | _ => 45

theorem head_mask : ∀ i j, Rel (lo 25) i j ↔ (contents i).head? = some j := by
  unfold Rel
  decide +kernel

theorem rest_mask : ∀ i j, Rel (lo 26) i j ↔ contents i ≠ [] ∧ j = next i := by
  unfold Rel
  decide +kernel

theorem inter_mask : ∀ i j, Rel (lo 27) i j ↔
    (i = cc 4 ∧ (j = 45 ∨ position j)) ∨ (i = cc 5 ∧ (j = cc 15 ∨ j = cc 3 ∨ j = cc 18 ∨ j = cc 19)) := by
  unfold Rel
  decide +kernel

theorem union_mask : ∀ i j, Rel (lo 28) i j ↔
    (i = cc 5 ∧ (j = 45 ∨ j = cc 15)) ∨ (i = cc 4 ∧ (position j ∨ j = cc 3)) ∨
    (i = cc 1 ∧ j = cc 19) := by
  unfold Rel
  decide +kernel

theorem disjoint_mask : ∀ i j, Rel (lo 29) i j ↔
    (i = cc 5 ∧ (j = 45 ∨ j = cc 15)) ∨ (i = cc 4 ∧ (j = cc 14 ∨ j = cc 3)) ∨
    (i = cc 1 ∧ j = cc 19) := by
  unfold Rel
  decide +kernel

theorem members_mask : ∀ i j, Rel (lo 30) i j ↔
    (i = pp 24 ∧ (j = 45 ∨ j = cc 7 ∨ j = cc 17 ∨ j = 55 ∨ j = 56 ∨ j = 57 ∨
      j = 58 ∨ j = 59)) ∨
    (i = cc 4 ∧ (j = 45 ∨ j = cc 14 ∨ j = cc 15 ∨ j = cc 3 ∨ j = cc 18 ∨ j = cc 19)) ∨
    (i = 45 ∧ (j = cc 2 ∨ j = cc 4 ∨ j = cc 5 ∨ j = cc 8)) := by
  unfold Rel
  decide +kernel

#print axioms head_mask
#print axioms rest_mask
#print axioms inter_mask
#print axioms union_mask
#print axioms disjoint_mask
#print axioms members_mask
end L4Factoidal.OWL.RdfBased.Model.Expanded.ClassList

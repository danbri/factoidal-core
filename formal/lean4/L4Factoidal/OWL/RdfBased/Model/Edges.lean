/-
OWL 2 RDF-Based Semantics §5.15. The carrier includes potential
negative assertions of arbitrary finite depth. A negative assertion
can itself be the source or target of another negative assertion.
No fresh resource is requested from an external generator.
-/
import L4Factoidal.OWL.RdfBased.Model.Diagram
import L4Factoidal.OWL.RdfBased.Model.Universe

namespace L4Factoidal.OWL.RdfBased.Model

def prop (p : Pred) := embed (pp p)
def cls (c : Kind) := Node.fixed ⟨25+c.val,by omega⟩
def nil := Node.fixed 45

def member (c : Kind) (x : Node) := Mem (ext c) (point x)

@[simp] theorem point_prop (p : Pred) : point (prop p) = pp p := point_embed _
@[simp] theorem point_cls (c : Kind) : point (cls c) = cc c := rfl
@[simp] theorem embed_prop (p : Pred) : embed (pp p) = prop p := rfl
@[simp] theorem embed_cls (c : Kind) : embed (cc c) = cls c :=
  embed_fixed ⟨25+c.val,by omega⟩
@[simp] theorem member_embed (c : Kind) (x : Point) : member c (embed x) ↔ Mem (ext c) x := by
  simp [member]

theorem point_eq_prop (x : Node) (p : Pred) : point x = pp p ↔ x = prop p := by
  constructor
  · intro e
    have v : (point x).val = (pp p).val := congrArg Fin.val e
    rw [pp_val] at v
    rw [prop,← e]
    by_cases lt : p.val < 25
    · rw [if_pos lt] at v
      have h : (point x).val < 46 := by omega
      rw [embed,dif_pos h]
      exact point_eq_of_lt h
    · rw [if_neg lt] at v
      have h : 55 ≤ (point x).val ∧ (point x).val < 61 := by omega
      rw [embed,dif_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
        dif_pos h.2]
      cases x <;> simp [point] at h ⊢ <;> omega
  · rintro rfl
    exact point_prop _

theorem member_ip (x : Node) : member 1 x ↔ ∃ p : Pred, x = prop p := by
  have bits : ∀ a : Point, (ext 1).testBit a.val = true ↔ ∃ p : Pred, a = pp p := by
    decide +kernel
  exact (bits (point x)).trans (exists_congr (point_eq_prop x))

/-- Only the target links depend on the edge being denied. The source
and assertion property alone entail no denial. -/
def links (p : Pred) (y a : Node) (q : Pred) (b : Node) (value : Bool) (present : Prop) : Prop :=
  (p = 20 ∧ y = a) ∨ (p = 23 ∧ y = prop q) ∨
  (p = 21 ∧ value = false ∧ y = b ∧ ¬ present) ∨
  (p = 22 ∧ value = true ∧ y = b ∧ member 6 (prop q) ∧ member 2 b ∧ ¬ present)

/-- The structural recursion is on the source of an edge. Even for
a denial about a target link, a is a proper subtree of neg a q b v. -/
def edge (p : Pred) (x y : Node) : Prop :=
  if p = 11 then x = y else if p = 12 then x ≠ y else
    Rel (lo p) (point x) (point y) ∨
      match x with
      | .neg a q b v => links p y a q b v (edge q a b)
      | _ => False
termination_by structural x

theorem same (x y : Node) : edge 11 x y ↔ x = y := by rw [edge.eq_def,if_pos rfl]
theorem different (x y : Node) : edge 12 x y ↔ x ≠ y := by
  rw [edge.eq_def,if_neg (by decide : (12 : Pred) ≠ 11),if_pos rfl]

theorem ordinary {p : Pred} (h : p.val ≠ 11 ∧ p.val ≠ 12 ∧ (p.val < 20 ∨ 23 < p.val))
    (x y : Node) : edge p x y ↔ Rel (lo p) (point x) (point y) := by
  rw [edge.eq_def,if_neg (show p ≠ 11 by intro e; subst p; exact h.1 rfl),
    if_neg (show p ≠ 12 by intro e; subst p; exact h.2.1 rfl)]
  apply or_iff_left
  cases x <;> try exact id
  rintro (⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩) <;> revert h <;> decide

theorem no_ground_links (p : Pred) (h : 20 ≤ p.val ∧ p.val ≤ 23) (y : Point) :
    ¬ Rel (lo p) 61 y := by
  unfold Rel
  revert y h p
  decide +kernel

theorem at_negative {p : Pred} (h : 20 ≤ p.val ∧ p.val ≤ 23)
    (a : Node) (q : Pred) (b : Node) (v : Bool) (y : Node) :
    edge p (.neg a q b v) y ↔ links p y a q b v (edge q a b) := by
  have s : p ≠ 11 := by intro e; subst p; exact (by decide : ¬ (20 ≤ (11 : Pred).val)) h.1
  have d : p ≠ 12 := by intro e; subst p; exact (by decide : ¬ (20 ≤ (12 : Pred).val)) h.1
  rw [edge.eq_def,if_neg s,if_neg d]
  exact or_iff_right (no_ground_links p h (point y))

theorem at_source (a : Node) (q : Pred) (b : Node) (v : Bool) (y : Node) :
    edge 20 (.neg a q b v) y ↔ y = a := by
  rw [at_negative (by decide)]
  simp [links]

theorem at_property (a : Node) (q : Pred) (b : Node) (v : Bool) (y : Node) :
    edge 23 (.neg a q b v) y ↔ y = prop q := by
  rw [at_negative (by decide)]
  simp [links]

theorem at_individual (a : Node) (q : Pred) (b : Node) (v : Bool) (y : Node) :
    edge 21 (.neg a q b v) y ↔ v = false ∧ y = b ∧ ¬ edge q a b := by
  rw [at_negative (by decide)]
  simp [links]

theorem at_value (a : Node) (q : Pred) (b : Node) (v : Bool) (y : Node) :
    edge 22 (.neg a q b v) y ↔ v = true ∧ y = b ∧ member 6 (prop q) ∧ member 2 b ∧ ¬ edge q a b := by
  rw [at_negative (by decide)]
  simp [links]

#print axioms point_eq_prop
#print axioms member_ip
#print axioms at_value
#print axioms ordinary
end L4Factoidal.OWL.RdfBased.Model

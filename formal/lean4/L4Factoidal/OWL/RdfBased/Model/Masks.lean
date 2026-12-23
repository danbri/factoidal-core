/-
Witness for OWL 2 RDF-Based Semantics §5. The representation by
natural numbers belongs to this particular model. Membership, subset
and disjointness of extensions in the specification remain predicates.
-/
import L4Factoidal.OWL.RdfBased.Model.BitRelation

namespace L4Factoidal.OWL.RdfBased.Model

abbrev Pred := Fin 36
abbrev Kind := Fin 20

/-- The original properties use points 0–24. The additional eleven
occupy the fixed points 55–65, leaving all class indices intact. -/
def pp (p : Pred) : Point :=
  ⟨if p.val < 25 then p.val else p.val + 30,by split <;> omega⟩

theorem pp_val (p : Pred) : (pp p).val = if p.val < 25 then p.val else p.val + 30 := rfl

theorem pp_injective {p q : Pred} (eq : pp p = pp q) : p = q := by
  rw [Fin.ext_iff,pp_val,pp_val] at eq
  apply Fin.ext
  split at eq <;> split at eq <;> omega

def cc (c : Kind) : Point := ⟨25 + c.val,by omega⟩

def Mem (m : Nat) (x : Point) : Prop := m.testBit x.val = true

def below (m n : Nat) := (m &&& n) == m
def apart (m n : Nat) := (m &&& n) == 0

theorem below_at {m n : Nat} (h : below m n = true) (i : Nat) :
    m.testBit i = true → n.testBit i = true := by
  have eq := congrArg (fun x : Nat => x.testBit i) (eq_of_beq h)
  intro bit
  simpa [bit] using eq

theorem apart_at {m n : Nat} (h : apart m n = true) (i : Nat) :
    m.testBit i = true → n.testBit i = true → False := by
  have eq := congrArg (fun x : Nat => x.testBit i) (eq_of_beq h)
  intro bit bit'
  simp [bit,bit'] at eq

theorem outside {m w : Nat} (fit : m >>> w = 0) {i : Nat} (h : w ≤ i) :
    m.testBit i = false := by
  have eq := congrArg (fun x : Nat => x.testBit (i - w)) fit
  simpa [Nat.add_sub_of_le h] using eq

theorem below_iff {m n w : Nat} (fit : m >>> w = 0) :
    below m n = true ↔ ∀ i, i < w → m.testBit i = true → n.testBit i = true := by
  refine ⟨fun h i _ => below_at h i,fun h => beq_iff_eq.mpr ?_⟩
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < w
  · cases hm : m.testBit i
    · rfl
    · simp [h i hi hm]
  · simp [outside fit (Nat.le_of_not_lt hi)]

theorem apart_iff {m n w : Nat} (fit : m >>> w = 0) :
    apart m n = true ↔ ∀ i, i < w → m.testBit i = true → n.testBit i = true → False := by
  refine ⟨fun h i _ => apart_at h i,fun h => beq_iff_eq.mpr ?_⟩
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.zero_testBit]
  by_cases hi : i < w
  · cases hm : m.testBit i
    · rfl
    · cases hn : n.testBit i
      · rfl
      · exact (h i hi hm hn).elim
  · simp [outside fit (Nat.le_of_not_lt hi)]

theorem below_mem {m n : Nat} (fit : m >>> width = 0) :
    below m n = true ↔ ∀ x, Mem m x → Mem n x :=
  (below_iff fit).trans ⟨fun h x => h x.val x.isLt,fun h i hi => h ⟨i,hi⟩⟩

theorem apart_mem {m n : Nat} (fit : m >>> width = 0) :
    apart m n = true ↔ ∀ x, Mem m x → Mem n x → False :=
  (apart_iff fit).trans ⟨fun h x => h x.val x.isLt,fun h i hi => h ⟨i,hi⟩⟩

private theorem cells (P : Nat → Prop) :
    (∀ i, i < area → P i) ↔ ∀ x y : Point, P (x.val * width + y.val) := by
  constructor
  · exact fun h x y => h _ (by unfold area width; omega)
  · intro h i hi
    unfold area width at hi
    have hit := h ⟨i/width,by unfold width; omega⟩ ⟨i%width,by unfold width; omega⟩
    change P (i/width * width + i%width) at hit
    rwa [show i/width * width + i%width = i by unfold width; omega] at hit

theorem below_rel {m n : Nat} (fit : m >>> area = 0) :
    below m n = true ↔ ∀ x y, Rel m x y → Rel n x y :=
  (below_iff fit).trans (cells _)

theorem apart_rel {m n : Nat} (fit : m >>> area = 0) :
    apart m n = true ↔ ∀ x y, Rel m x y → Rel n x y → False :=
  (apart_iff fit).trans (cells _)

theorem row_iff (m : Nat) (x y : Point) :
    Rel m x y ↔ Mem (m >>> (x.val * width)) y := by simp [Rel,Mem]

#print axioms below_rel
#print axioms apart_rel
end L4Factoidal.OWL.RdfBased.Model

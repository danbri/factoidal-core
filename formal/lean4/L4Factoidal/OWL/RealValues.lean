/-
OWL 2 Structural Specification §4.1, second edition.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Real_Numbers.2C_Decimal_Numbers.2C_and_Integers

Real numbers are Dedekind cuts of the exact rationals. Only order
and the inclusion of the rationals are needed for the datatype map.
No representation of a cut by a literal or a machine float is assumed.
-/
import Init.Data.Rat

namespace L4Factoidal.OWL.DS.Numeric

structure RealValue where
  lower : Rat → Prop
  inhabited : ∃ x, lower x
  proper : ∃ x, ¬ lower x
  downward : ∀ {x y}, x < y → lower y → lower x
  openAbove : ∀ {x}, lower x → ∃ y, x < y ∧ lower y

namespace RealValue

instance : LE RealValue := ⟨fun a b => ∀ x, a.lower x → b.lower x⟩
instance : LT RealValue := ⟨fun a b => a ≤ b ∧ ¬ b ≤ a⟩

theorem le_refl (a : RealValue) : a ≤ a := fun _ h => h

theorem le_trans {a b c : RealValue} (h : a ≤ b) (k : b ≤ c) : a ≤ c :=
  fun x u => k x (h x u)

theorem le_antisymm {a b : RealValue} (h : a ≤ b) (k : b ≤ a) : a = b := by
  have e : a.lower = b.lower := funext fun x => propext ⟨h x, k x⟩
  cases a; cases b; cases e
  rfl

theorem le_total (a b : RealValue) : a ≤ b ∨ b ≤ a := by
  classical
  by_cases h : a ≤ b
  · exact .inl h
  · right
    change ¬ ∀ x, a.lower x → b.lower x at h
    obtain ⟨x, hx⟩ := Classical.not_forall.mp h
    have ha : a.lower x := Classical.byContradiction fun hn => hx (fun p => False.elim (hn p))
    intro y hy
    apply a.downward _ ha
    apply Rat.not_le.mp
    intro k
    rcases Rat.le_iff_lt_or_eq.mp k with lt | rfl
    · exact hx (fun _ => b.downward lt hy)
    · exact hx (fun _ => hy)

private theorem twice (x : Rat) : x * 2 = x + x := by
  rw [show (2 : Rat) = 1 + 1 by decide +kernel, Rat.mul_add, Rat.mul_one]

private theorem midpoint {x y : Rat} (h : x < y) :
    x < (x + y) / 2 ∧ (x + y) / 2 < y := by
  have pos : (0 : Rat) < 2 := by decide
  rw [Rat.lt_div_iff pos, Rat.div_lt_iff pos, twice, twice]
  exact ⟨Rat.add_lt_add_left.mpr h, Rat.add_lt_add_right.mpr h⟩

def ofRat (q : Rat) : RealValue where
  lower x := x < q
  inhabited := by
    refine ⟨q - 1, Rat.sub_lt_iff.mpr ?_⟩
    have h : q + 0 < q + 1 := Rat.add_lt_add_left.mpr (by decide)
    rwa [Rat.add_zero] at h
  proper := ⟨q, Rat.lt_irrefl⟩
  downward := fun {_ _} h k => Rat.not_le.mp fun e =>
    (Rat.lt_iff_le_and_not_ge.mp h).2 (Rat.le_trans (Rat.le_of_lt k) e)
  openAbove := fun {x} h => ⟨(x + q) / 2, midpoint h⟩

@[simp] theorem ofRat_le {a b : Rat} : ofRat a ≤ ofRat b ↔ a ≤ b := by
  constructor
  · intro h
    exact Classical.byContradiction fun n => Rat.lt_irrefl (h b (Rat.not_le.mp n))
  · intro h x hx
    exact Rat.not_le.mp fun h' =>
      (Rat.lt_iff_le_and_not_ge.mp hx).2 (Rat.le_trans h h')

@[simp] theorem ofRat_lt {a b : Rat} : ofRat a < ofRat b ↔ a < b := by
  change ofRat a ≤ ofRat b ∧ ¬ ofRat b ≤ ofRat a ↔ _
  rw [ofRat_le, ofRat_le, Rat.lt_iff_le_and_not_ge]

@[simp] theorem ofRat_eq {a b : Rat} : ofRat a = ofRat b ↔ a = b :=
  ⟨fun h => Rat.le_antisymm (ofRat_le.mp (h ▸ le_refl _)) (ofRat_le.mp (h ▸ le_refl _)),
   congrArg ofRat⟩

#print axioms le_total
#print axioms ofRat_eq
#print axioms ofRat_lt

end RealValue
end L4Factoidal.OWL.DS.Numeric

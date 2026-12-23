/-
Resources for a model of OWL 2 RDF-Based Semantics §5.

The fixed atoms are distinct in this construction. The semantics does
not impose a unique-name assumption. The numerical, XML and string
tags represent disjoint countable families for the example. Nothing
here specifies the standard datatype maps or a lexical validator.

Three representatives per variable block suffice for comparing the
endpoints of two successive edges. The projection can depend on the
three resources in question. There is no global finite injection.
-/
import L4Factoidal.OWL.RdfBased.Model.BitRelation

namespace L4Factoidal.OWL.RdfBased.Model

/-- The last constructor supplies arbitrarily nested resources for the
existential conditions on negative property assertions (Table 5.15).
The two endpoints are strict subterms of the assertion resource. -/
inductive Node where
  | fixed (i : Fin 46)
  | number (n : Nat)
  | xml (n : Nat)
  | string (n : Nat)
  | dummy (n : Fin 11)
  | spare (n : Fin 3)
  | neg (a : Node) (p : Fin 36) (b : Node) (value : Bool)
  deriving DecidableEq

/-- Distinguished resources for all 69 points of the finite diagram. -/
def embed (i : Point) : Node :=
  if h : i.val < 46 then .fixed ⟨i.val,h⟩
  else if i.val < 49 then .number (i.val - 46)
  else if i.val < 52 then .xml (i.val - 49)
  else if i.val < 55 then .string (i.val - 52)
  else if h : i.val < 66 then .dummy ⟨i.val - 55,by omega⟩
  else .spare ⟨i.val - 66,by omega⟩

/-- The default representative. This map can identify distinct resources. -/
def point : Node → Point
  | .fixed i => ⟨i.val, by omega⟩
  | .number n => ⟨46 + n % 3, by omega⟩
  | .xml n => ⟨49 + n % 3, by omega⟩
  | .string n => ⟨52 + n % 3, by omega⟩
  | .dummy i => ⟨55 + i.val, by omega⟩
  | .spare i => ⟨66 + i.val, by omega⟩
  | .neg .. => 66

/-- Each three-point block is identified by its first point. Every
fixed or dummy resource occupies its own singleton block. -/
def Block (i : Point) : Point :=
  if i.val < 46 then i
  else if i.val < 49 then 46
  else if i.val < 52 then 49
  else if i.val < 55 then 52
  else if i.val < 66 then i
  else 66

@[simp] theorem point_embed (i : Point) : point (embed i) = i := by
  revert i
  decide +kernel

theorem embed_injective {i j : Point} (h : embed i = embed j) : i = j := by
  simpa using congrArg point h

@[simp] theorem embed_fixed (i : Fin 46) :
    embed ⟨i.val,by omega⟩ = .fixed i := by
  rw [embed, dif_pos i.isLt]

@[simp] theorem Block_idem (i : Point) : Block (Block i) = Block i := by
  revert i
  decide +kernel

theorem Block_of_lt {i : Point} (h : i.val < 46) : Block i = i := if_pos h

theorem point_eq_of_lt {x : Node} (h : (point x).val < 46) :
    x = .fixed ⟨(point x).val,h⟩ := by
  cases x <;> simp [point] at h ⊢ <;> omega

@[simp] theorem point_eq_fixed {x : Node} {i : Fin 46} :
    point x = ⟨i.val,by omega⟩ ↔ x = .fixed i := by
  constructor
  · intro eq
    have val := congrArg Fin.val eq
    change (point x).val = i.val at val
    have lt : (point x).val < 46 := by omega
    exact (point_eq_of_lt lt).trans (congrArg Node.fixed (Fin.ext val))
  · rintro rfl
    rfl

theorem block_lt_iff (i : Point) : (Block i).val < 46 ↔ i.val < 46 := by
  revert i
  decide +kernel

theorem block_eq_of_lt {x : Node} (h : (Block (point x)).val < 46) :
    x = .fixed ⟨(Block (point x)).val,h⟩ := by
  have lt := (block_lt_iff _).mp h
  have val := congrArg Fin.val (Block_of_lt lt).symm
  exact (point_eq_of_lt lt).trans (congrArg Node.fixed (Fin.ext val))

@[simp] theorem block_eq_fixed {x : Node} {i : Fin 46} :
    Block (point x) = ⟨i.val,by omega⟩ ↔ x = .fixed i := by
  constructor
  · intro eq
    have val := congrArg Fin.val eq
    change (Block (point x)).val = i.val at val
    have lt : (Block (point x)).val < 46 := by omega
    exact (block_eq_of_lt lt).trans (congrArg Node.fixed (Fin.ext val))
  · rintro rfl
    exact Block_of_lt i.isLt

/-! ## Projections separating up to three resources -/

private def slot (a : Node) (j : Fin 3) : Point :=
  match a with
  | .fixed i => ⟨i.val, by omega⟩
  | .number _ => ⟨46 + j.val, by omega⟩
  | .xml _ => ⟨49 + j.val, by omega⟩
  | .string _ => ⟨52 + j.val, by omega⟩
  | .dummy i => ⟨55 + i.val, by omega⟩
  | .spare _ | .neg .. => ⟨66 + j.val, by omega⟩

private theorem number_block (j : Fin 3) : Block ⟨46 + j.val,by omega⟩ = 46 := by
  revert j
  decide +kernel

private theorem xml_block (j : Fin 3) : Block ⟨49 + j.val,by omega⟩ = 49 := by
  revert j
  decide +kernel

private theorem string_block (j : Fin 3) : Block ⟨52 + j.val,by omega⟩ = 52 := by
  revert j
  decide +kernel

private theorem spare_block (j : Fin 3) : Block ⟨66 + j.val,by omega⟩ = 66 := by
  revert j
  decide +kernel

@[simp] theorem block_fixed (i : Fin 46) :
    Block (point (.fixed i)) = ⟨i.val,by omega⟩ := Block_of_lt i.isLt

@[simp] theorem block_number (n : Nat) : Block (point (.number n)) = 46 :=
  number_block ⟨n%3,by omega⟩

@[simp] theorem block_xml (n : Nat) : Block (point (.xml n)) = 49 :=
  xml_block ⟨n%3,by omega⟩

@[simp] theorem block_string (n : Nat) : Block (point (.string n)) = 52 :=
  string_block ⟨n%3,by omega⟩

@[simp] theorem block_dummy (i : Fin 11) :
    Block (point (.dummy i)) = ⟨55 + i.val,by omega⟩ := by
  revert i
  decide +kernel

@[simp] theorem block_spare (i : Fin 3) : Block (point (.spare i)) = 66 := spare_block i

@[simp] theorem block_neg (a : Node) (p : Fin 36) (b : Node) (v : Bool) :
    Block (point (.neg a p b v)) = 66 := rfl

private theorem slot_block (a : Node) (j : Fin 3) :
    Block (slot a j) = Block (point a) := by
  cases a with
  | fixed | dummy => rfl
  | number n => exact (number_block j).trans (block_number n).symm
  | xml n => exact (xml_block j).trans (block_xml n).symm
  | string n => exact (string_block j).trans (block_string n).symm
  | spare k => exact (spare_block j).trans (block_spare k).symm
  | neg => exact spare_block j

private theorem slot_separates {a b : Node} {j k : Fin 3}
    (ne : j ≠ k) (eq : slot a j = slot b k) : a = b := by
  cases a <;> cases b <;>
    simp only [slot,Fin.ext_iff,Node.fixed.injEq,Node.dummy.injEq] at eq ⊢ <;> omega

/-- Singleton blocks keep their unique point. Within a variable block
x gets priority for the first slot, then y for the second. Every other
resource gets the third slot, including z if different from both. -/
theorem project_three (x y z : Node) :
    ∃ f : Node → Point, (∀ a, Block (f a) = Block (point a)) ∧
      (f x = f y → x = y) ∧ (f y = f z → y = z) ∧ (f x = f z → x = z) := by
  let index (a : Node) : Fin 3 := if a = x then 0 else if a = y then 1 else 2
  refine ⟨fun a => slot a (index a), fun a => slot_block a _, ?_, ?_, ?_⟩
  · intro eq
    by_cases h : x = y
    · exact h
    · exact slot_separates (by simp [index,Ne.symm h]) eq
  · intro eq
    by_cases h : y = z
    · exact h
    · apply slot_separates _ eq
      by_cases yx : y = x
      · subst x
        simp [index,Ne.symm h]
      · by_cases zx : z = x <;> simp [index,yx,zx,Ne.symm h]
  · intro eq
    by_cases h : x = z
    · exact h
    · apply slot_separates _ eq
      by_cases zy : z = y
      · subst y
        simp [index,Ne.symm h]
      · simp [index,Ne.symm h,zy]

#print axioms point_embed
#print axioms block_eq_of_lt
#print axioms project_three

end L4Factoidal.OWL.RdfBased.Model

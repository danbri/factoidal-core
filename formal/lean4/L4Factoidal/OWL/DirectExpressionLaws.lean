/-
OWL 2 Structural Specification §2.1 and Direct Semantics Tables 3 and 4.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Structural_Specification
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

A structural identity determines the extension in each interpretation.
Only the forward implication holds. For example, a union of a class and
its complement denotes the whole object domain, yet its structural
identity differs from that of owl:Thing.
-/
import L4Factoidal.OWL.DirectExpressions
import L4Factoidal.OWL.StructuralEquivalence

namespace L4Factoidal.OWL.DS
open Struct Struct.Structural
open L4Factoidal.RDF

section Association
variable {α β γ : Type}

/-- A matching child in the opposite set has the same structural
identity. The induction hypothesis transfers this to equal denotations. -/
private theorem image_congr {f : α → β} {s t : α → Prop} {g : α → γ}
    (h : image f s = image f t)
    (respects : ∀ x, s x → ∀ y, f x = f y → g x = g y) :
    image g s = image g t := by
  obtain ⟨left, right⟩ := (image_eq_iff f s t).mp h
  apply (image_eq_iff g s t).mpr
  constructor
  · intro x hx
    obtain ⟨y, hy, eq⟩ := left x hx
    exact ⟨y, hy, respects x hx y eq⟩
  · intro y hy
    obtain ⟨x, hx, eq⟩ := right y hy
    exact ⟨x, hx, respects x hx y eq⟩

private theorem view_congr [SizeOf α] (v : α → View α β) (denote : α → γ)
    (smaller : ∀ a x, (v a).children x → sizeOf x < sizeOf a)
    (step : ∀ a b, (v a).label = (v b).label →
      image denote (v a).children = image denote (v b).children →
      denote a = denote b)
    {a b : α} (h : View.identity v a = View.identity v b) : denote a = denote b := by
  obtain ⟨head, children⟩ := (View.identity_eq_iff v a b).mp h
  apply step a b head
  refine image_congr children ?_
  intro x hx y he
  exact view_congr v denote smaller step he
termination_by sizeOf a
decreasing_by exact smaller a x hx

private theorem singleton_eq {f : α → β} {x y : α}
    (h : image f (fun a => a = x) = image f (fun b => b = y)) : f x = f y := by
  obtain ⟨_, rfl, e⟩ := ((image_eq_iff _ _ _).mp h).1 x rfl
  exact e

private theorem all_iff {f : α → β} {s t : α → Prop}
    (h : image f s = image f t) (P : β → Prop) :
    (∀ x, s x → P (f x)) ↔ ∀ y, t y → P (f y) := by
  have via (xs : α → Prop) : (∀ x, xs x → P (f x)) ↔ ∀ u, image f xs u → P u := by
    constructor
    · rintro p _ ⟨x, hx, rfl⟩
      exact p x hx
    · exact fun p x hx => p (f x) ⟨x, hx, rfl⟩
  rw [via s, h, ← via t]

private theorem some_iff {f : α → β} {s t : α → Prop}
    (h : image f s = image f t) (P : β → Prop) :
    (∃ x, s x ∧ P (f x)) ↔ ∃ y, t y ∧ P (f y) := by
  have via (xs : α → Prop) : (∃ x, xs x ∧ P (f x)) ↔ ∃ u, image f xs u ∧ P u := by
    constructor
    · rintro ⟨x, hx, px⟩
      exact ⟨_, ⟨x, hx, rfl⟩, px⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, px⟩
      exact ⟨x, hx, px⟩
  rw [via s, h, ← via t]

end Association

namespace Interpretation
variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
variable (I : Interpretation v Obj Data)

private theorem range_smaller (a x : DataRange) (h : (rangeView a).children x) :
    sizeOf x < sizeOf a := by
  cases a <;> simp [rangeView, members] at h ⊢
  · have := List.sizeOf_lt_of_mem h
    omega
  · have := List.sizeOf_lt_of_mem h
    omega
  · subst x; omega

private theorem class_smaller (a x : ClassExpr) (h : (classView a).children x) :
    sizeOf x < sizeOf a := by
  cases a <;> simp [classView, members] at h ⊢
  · have := List.sizeOf_lt_of_mem h
    omega
  · have := List.sizeOf_lt_of_mem h
    omega
  all_goals subst_vars; simp <;> omega

private theorem facet_eq (dt : WfIri) {x y : WfIri × WfLiteral} (h : facetId x = facetId y) :
    I.facet dt x.1 x.2 = I.facet dt y.1 y.2 := by
  have keys : (facetId x).1 = (facetId y).1 := congrArg Prod.fst h
  change x.1 = y.1 at keys
  rw [keys]
  exact I.facet_congr _ _ (congrArg (fun p => p.2.1) h)

private theorem range_step (a b : DataRange) (head : (rangeView a).label = (rangeView b).label)
    (children : image I.range (rangeView a).children = image I.range (rangeView b).children) :
    I.range a = I.range b := by
  cases a <;> cases b <;> simp [rangeView] at head
  all_goals simp only [rangeView] at children
  · rw [head]
  · funext y
    rw [range, range]
    exact propext (all_iff children (· y))
  · funext y
    simp only [range, exists_prop]
    exact propext (some_iff children (· y))
  · funext y
    simp only [range, singleton_eq children]
  · have lits := image_congr (g := I.literal) head
      (fun _ _ _ h => I.literal_congr (congrArg Prod.fst h))
    funext y
    rw [range, range]
    exact propext (some_iff lits (· = y))
  · rename_i dt₁ xs dt₂ ys
    obtain ⟨rfl, ids⟩ := head
    have faces := image_congr (g := fun p => I.facet dt₁ p.1 p.2) ids
      (fun _ _ _ h => I.facet_eq _ h)
    funext y
    rw [range, range]
    exact propext (and_congr_right fun _ => all_iff faces (· y))

/-- Direct Semantics §2.2.2, Table 3. Structurally equivalent data
ranges denote the same set of data values. -/
theorem range_congr {a b : DataRange} (h : rangeId a = rangeId b) :
    I.range a = I.range b :=
  view_congr rangeView I.range range_smaller I.range_step h


private theorem dataFillers_eq {r s : Option DataRange} (h : r.map rangeId = s.map rangeId)
    (x : Obj) (p : WfIri) : I.dataFillers x p r = I.dataFillers x p s := by
  cases r <;> cases s <;> simp at h
  · rfl
  · funext y
    simp only [dataFillers, Option.mem_def, Option.some.injEq, forall_eq', I.range_congr h]

private theorem optional_eq {r s : Option ClassExpr}
    (h : image I.expr (fun d => r = some d) = image I.expr (fun d => s = some d))
    (y : Obj) : (∀ d ∈ r, I.expr d y) = (∀ d ∈ s, I.expr d y) :=
  propext (all_iff h (· y))

private theorem expr_step (a b : ClassExpr) (head : (classView a).label = (classView b).label)
    (children : image I.expr (classView a).children = image I.expr (classView b).children) :
    I.expr a = I.expr b := by
  cases a <;> cases b <;> simp [classView] at head
  all_goals simp only [classView] at children
  · rw [head]
  · funext x
    rw [expr, expr]
    exact propext (all_iff children (· x))
  · funext x
    simp only [expr, exists_prop]
    exact propext (some_iff children (· x))
  · funext x
    simp only [expr, singleton_eq children]
  · funext x
    rw [expr, expr]
    have eq (a : Individual) := congrFun head a
    simp only [members] at eq
    simp only [eq]
  · funext x
    simp only [expr, head, singleton_eq children]
  · funext x
    simp only [expr, head, singleton_eq children]
  · rw [head.1, head.2]
  · rw [head]
  · funext x
    simp only [expr, head.1, head.2, I.optional_eq children]
  · funext x
    simp only [expr, head.1, head.2, I.optional_eq children]
  · funext x
    simp only [expr, head.1, head.2, I.optional_eq children]
  · funext x
    simp only [expr, head.1, I.range_congr head.2]
  · funext x
    simp only [expr, head.1, I.range_congr head.2]
  · funext x
    simp only [expr, head.1, I.literal_congr (congrArg Prod.fst head.2)]
  · funext x
    simp only [expr, head.1, head.2.1, I.dataFillers_eq head.2.2]
  · funext x
    simp only [expr, head.1, head.2.1, I.dataFillers_eq head.2.2]
  · funext x
    simp only [expr, head.1, head.2.1, I.dataFillers_eq head.2.2]

/-- Direct Semantics §2.2.3, Table 4. Structural equivalence suffices
for equality of class extensions without any restriction on domain size. -/
theorem expr_congr {a b : ClassExpr} (h : classId a = classId b) :
    I.expr a = I.expr b :=
  view_congr classView I.expr class_smaller I.expr_step h

/-- Direct Semantics Table 3 on the structural data ranges of §2.1. -/
def rangeExtension : RangeId → Data → Prop :=
  Quotient.lift I.range (fun _ _ h => I.range_congr (Quotient.sound h))

/-- Direct Semantics Table 4 on the structural class expressions of §2.1. -/
def classExtension : ClassId → Obj → Prop :=
  Quotient.lift I.expr (fun _ _ h => I.expr_congr (Quotient.sound h))

@[simp] theorem rangeExtension_rangeId (a : DataRange) :
    I.rangeExtension (rangeId a) = I.range a := rfl

@[simp] theorem classExtension_classId (a : ClassExpr) :
    I.classExtension (classId a) = I.expr a := rfl

/-- The counterexample from Structural Specification §2.1 works for
every class expression and every interpretation. -/
theorem union_complement (a : ClassExpr) :
    classId (.union [a, .complement a]) ≠ classId (.cls DS.thing) ∧
    I.expr (.union [a, .complement a]) = I.expr (.cls DS.thing) := by
  constructor
  · intro h
    have head := ((classId_eq_iff _ _).mp h).1
    cases head
  · funext x
    simp [expr, I.thing, Classical.em]

#print axioms range_congr
#print axioms expr_congr
#print axioms union_complement

end Interpretation
end L4Factoidal.OWL.DS

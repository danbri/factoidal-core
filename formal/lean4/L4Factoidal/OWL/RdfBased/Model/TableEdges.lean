/-
Application of the extensional comparisons to Tables 5.4, 5.8,
5.9 and 5.12 of the OWL 2 RDF-Based Semantics.
-/
import L4Factoidal.OWL.RdfBased.Model.Comparisons
import L4Factoidal.OWL.RdfBased.Model.Shapes
import L4Factoidal.OWL.RdfBased.Model.Interpretation
import L4Factoidal.OWL.RdfBased.Model.Transpose

namespace L4Factoidal.OWL.RdfBased.Model
open L4Factoidal.RDF

theorem inverse_prop (p q : Pred) :
    edge 9 (prop p) (prop q) ↔ ∀ x y, edge p x y ↔ edge q y x := by
  rw [ordinary (by decide),point_prop,point_prop]
  change bit (lower 9) (pp p) (pp q) = true ↔ _
  constructor
  · intro hit x y
    obtain ⟨f,b,s,t,_⟩ := project_three x y x
    obtain ⟨left,right⟩ := (inv p q).2 hit
    exact ⟨fun h => (bounds b t q).1 ((reversed_iff q (f x) (f y)).mp
        (below_at left _ ((bounds b s p).2 h))),
      fun h => (bounds b s p).1 ((reversed_iff p (f y) (f x)).mp
        (below_at right _ ((bounds b t q).2 h)))⟩
  · intro eq
    rw [(inv p q).1,Bool.and_eq_true,below_rel (fits p),below_rel (fits q)]
    constructor
    · intro x y h
      exact (reversed_iff q x y).mpr ((sample q y x).mp
        ((eq _ _).mp ((sample p x y).mpr h)))
    · intro x y h
      exact (reversed_iff p x y).mpr ((sample p y x).mp
        ((eq _ _).mpr ((sample q x y).mpr h)))

def IP (x : Node) := icext model x (model.iIri RDFS.rdfProperty)
def IC (x : Node) := icext model x (model.iIri RDFS.rdfsClass)

/-- Membership of the endpoints must hold in the forward direction.
The reverse implication compares the extensions of typed endpoints. -/
theorem typed_pair {A B : Type} {a : A → Node} {b : B → Node}
    {P Q : Node → Prop} {p : Pred} {test : Node → Node → Prop}
    (left : ∀ x, P x ↔ ∃ u, x = a u) (right : ∀ y, Q y ↔ ∃ v, y = b v)
    (shape : ∀ {x y}, edge p x y → (∃ u, x = a u) ∧ ∃ v, y = b v)
    (compare : ∀ u v, edge p (a u) (b v) ↔ test (a u) (b v)) (x y : Node) :
    model.iext (prop p) x y ↔ P x ∧ Q y ∧ test x y := by
  rw [prop_edge,left,right]
  constructor
  · intro h
    obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := shape h
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩,(compare u v).mp h⟩
  · rintro ⟨⟨u,rfl⟩,⟨v,rfl⟩,h⟩
    exact (compare u v).mpr h

theorem cc_pair (p : Pred) (h : p.val = 4 ∨ p.val = 6 ∨ p.val = 8 ∨ p.val = 10)
    (test : Node → Node → Prop)
    (law : ∀ c d, edge p (cls c) (cls d) ↔ test (cls c) (cls d)) (x y : Node) :
    model.iext (prop p) x y ↔ IC x ∧ IC y ∧ test x y :=
  typed_pair ic ic (classes p h) law x y

theorem pp_pair (p : Pred) (h : p.val = 3 ∨ p.val = 5 ∨ p.val = 7 ∨ p.val = 9)
    (test : Node → Node → Prop)
    (law : ∀ r s, edge p (prop r) (prop s) ↔ test (prop r) (prop s)) (x y : Node) :
    model.iext (prop p) x y ↔ IP x ∧ IP y ∧ test x y :=
  typed_pair ip ip (properties p h) law x y

theorem pc_pair (p : Pred) (h : p.val = 1 ∨ p.val = 2)
    (test : Node → Node → Prop)
    (law : ∀ q c, edge p (prop q) (cls c) ↔ test (prop q) (cls c)) (x y : Node) :
    model.iext (prop p) x y ↔ IP x ∧ IC y ∧ test x y :=
  typed_pair ip ic (pc p h) law x y

theorem no_link (x y : Node) : ¬ model.iext (prop 24) x y := by
  rw [prop_edge,ordinary (by decide)]
  exact empty _ _

theorem only_nil {s : Node} {xs : List Node} (seq : SeqIs model s xs) :
    s = nil ∧ xs = [] := by
  cases xs with
  | nil => exact ⟨seq,rfl⟩
  | cons a as =>
    obtain ⟨_,e,_⟩ := seq
    exact (no_link _ _ e).elim

theorem all_members (x : Node) : member 4 x := by
  exact (by unfold Mem; decide +kernel : ∀ i : Point, Mem (ext 4) i) (point x)

theorem no_members (x : Node) : ¬ member 5 x := by
  exact (by unfold Mem; decide +kernel : ∀ i : Point, ¬ Mem (ext 5) i) (point x)

theorem empty_class (z : Node) :
    z = cls 5 ↔ IC z ∧ ∀ x, ¬ icext model x z := by
  constructor
  · rintro rfl
    exact ⟨(ic _).mpr ⟨_,rfl⟩,fun x h => no_members x ((classOf 5 x).mp h)⟩
  · rintro ⟨hz,h⟩
    obtain ⟨c,rfl⟩ := (ic _).mp hz
    have cert : ∀ k : Kind, (∀ i : Point, ¬ Mem (ext k) i) → k = 5 := by
      unfold Mem
      decide +kernel
    exact congrArg cls (cert c (fun i a =>
      h (embed i) ((classOf c _).mpr ((member_embed c i).mpr a))))

theorem full_class (z : Node) :
    z = cls 4 ↔ IC z ∧ ∀ x, icext model x z := by
  constructor
  · rintro rfl
    exact ⟨(ic _).mpr ⟨_,rfl⟩,fun x => (classOf 4 x).mpr (all_members x)⟩
  · rintro ⟨hz,h⟩
    obtain ⟨c,rfl⟩ := (ic _).mp hz
    have cert : ∀ k : Kind, (∀ i : Point, Mem (ext k) i) → k = 4 := by
      unfold Mem
      decide +kernel
    exact congrArg cls (cert c (fun i =>
      (member_embed c i).mp ((classOf c _).mp (h (embed i)))))

#print axioms inverse_prop
#print axioms typed_pair
#print axioms only_nil
end L4Factoidal.OWL.RdfBased.Model

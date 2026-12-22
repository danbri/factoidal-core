/-
Resource domain for an expansion of the 64-point sample. The sample
is retained as an induced substructure. Its three groups of literal
representatives stay anonymous. Every new datatype can have any
extension with at least two distinct members. In particular we do
not require a finite enumeration of the carrier or disjoint datatypes.
-/
import L4Factoidal.OWL.RdfBased.Model.TableEdges

namespace L4Factoidal.OWL.RdfBased.Model.Expanded
open L4Factoidal.RDF

structure Family where
  A : Type
  space : WfIri → A → Prop
  two : ∀ t, ∃ x y, space t x ∧ space t y ∧ x ≠ y

abbrev Property := Pred ⊕ WfIri

inductive U (M : Family) where
  | base (i : Point)
  | value (x : M.A)
  | dt (t : WfIri)
  | facet (f : WfIri)
  | neg (a : U M) (q : Property) (b : U M) (v : Bool)

variable {M : Family}

/-- A colour describes the old class memberships. For example the
fresh values all belong to the old class of colour 41. Its extension
has additional members at 46–48, outside all new datatypes. -/
def tag : U M → Point
  | .base i => i
  | .value _ => 46
  | .dt _ => 41
  | .facet _ => 14
  | .neg .. => 61

def prop (p : Pred) : U M := .base (pp p)
def cls (c : Kind) : U M := .base (cc c)
def nil : U M := .base 45
def member (c : Kind) (x : U M) := Mem (ext c) (tag x)

def property : Property → U M
  | .inl p => prop p
  | .inr f => .facet f

def index : Property → Pred
  | .inl p => p
  | .inr _ => 14

@[simp] theorem tag_base (i : Point) : tag (M := M) (.base i) = i := rfl
@[simp] theorem tag_prop (p : Pred) : tag (M := M) (prop p) = pp p := rfl
@[simp] theorem tag_cls (c : Kind) : tag (M := M) (cls c) = cc c := rfl
@[simp] theorem tag_property (q : Property) : tag (M := M) (property q) = pp (index q) := by
  cases q <;> rfl

theorem property_injective {p q : Property} (h : property (M := M) p = property q) : p = q := by
  cases p <;> cases q <;> simp [property,prop,pp] at h ⊢ <;> first | exact h | exact Fin.ext h

def typ (x y : U M) : Prop :=
  match y with
  | .dt t => ∃ a, x = .value a ∧ M.space t a
  | _ => Rel (lo 0) (tag x) (tag y)

theorem type_cls (c : Kind) (x : U M) : typ x (cls c) ↔ member c x := by
  change Rel (lo 0) (tag x) (cc c) ↔ Mem (ext c) (tag x)
  rw [← sample,embed_cls]
  exact (Model.prop_edge 0 _ _).symm.trans
    ((Model.classOf c _).trans (Model.member_embed _ _))

theorem old_ip (i : Point) : Mem (ext 1) i ↔ ∃ p, i = pp p := by
  rw [← Model.member_embed,Model.member_ip]
  exact exists_congr fun p => ⟨fun e => by simpa using congrArg point e,
    fun e => by rw [e,embed_prop]⟩

theorem old_ic (i : Point) : Mem (ext 0) i ↔ ∃ c, i = cc c := by
  rw [← Model.member_embed,Model.member_ic]
  exact exists_congr fun c => ⟨fun e => by simpa using congrArg point e,
    fun e => by rw [e,embed_cls]⟩

theorem member_ip (x : U M) : member 1 x ↔ ∃ p, x = property p := by
  constructor
  · intro h
    cases x with
    | base i =>
      obtain ⟨p,rfl⟩ := (old_ip i).mp h
      exact ⟨.inl p,rfl⟩
    | facet f => exact ⟨.inr f,rfl⟩
    | _ => simp only [member,tag] at h; exfalso; revert h; unfold Mem; decide +kernel
  · rintro ⟨p,rfl⟩
    rw [member,tag_property,old_ip]
    exact ⟨_,rfl⟩

theorem member_ic (x : U M) : member 0 x ↔ (∃ c, x = cls c) ∨ ∃ t, x = .dt t := by
  constructor
  · intro h
    cases x with
    | base i =>
      obtain ⟨c,rfl⟩ := (old_ic i).mp h
      exact .inl ⟨c,rfl⟩
    | dt t => exact .inr ⟨t,rfl⟩
    | _ => simp only [member,tag] at h; exfalso; revert h; unfold Mem; decide +kernel
  · rintro (⟨c,rfl⟩ | ⟨t,rfl⟩)
    · exact (old_ic _).mpr ⟨c,rfl⟩
    · exact (old_ic _).mpr ⟨16,rfl⟩

def subC (x y : U M) := member 0 x ∧ member 0 y ∧ ∀ a, typ a x → typ a y
def eqC (x y : U M) := member 0 x ∧ member 0 y ∧ ∀ a, typ a x ↔ typ a y
def disC (x y : U M) := member 0 x ∧ member 0 y ∧ ∀ a, typ a x → typ a y → False
def complC (x y : U M) := member 0 x ∧ member 0 y ∧ ∀ a, typ a x ↔ ¬ typ a y

#print axioms type_cls
#print axioms member_ip
#print axioms member_ic
end L4Factoidal.OWL.RdfBased.Model.Expanded

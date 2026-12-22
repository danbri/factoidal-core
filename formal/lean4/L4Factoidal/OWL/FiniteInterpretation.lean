/-
Finite candidates for OWL 2 Direct Semantics §2.2 (2012).
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

The client chooses a nonempty finite object domain. The data domain
can be infinite. No finite model property is assumed.
-/
import L4Factoidal.OWL.DirectModels
import L4Factoidal.OWL.FiniteCardinality

namespace L4Factoidal.OWL.Finite
open L4Factoidal.RDF Struct

abbrev Point (n : Nat) := Fin (n+1)
def points (n : Nat) : List (Point n) := List.finRange (n+1)

variable {n : Nat}

@[simp] theorem mem_points (x : Point n) : x ∈ points n := by simp [points]

theorem points_nodup (n : Nat) : (points n).Nodup := List.nodup_finRange _

def every (f : Point n → Bool) : Bool := (points n).all f
def somePoint (f : Point n → Bool) : Bool := (points n).any f

@[simp] theorem every_iff (f : Point n → Bool) :
    every f = true ↔ ∀ x, f x = true := by simp [every]

@[simp] theorem somePoint_iff (f : Point n → Bool) :
    somePoint f = true ↔ ∃ x, f x = true := by simp [somePoint]

/-- The interpretation fixes distinguished names regardless of their
proposed extensions. Named individuals can coincide. NAMED contains
all objects in this client. Each data property at a point is either
empty or the full data domain. -/
structure Model (n : Nat) where
  classesAt : WfIri → Point n → Bool := fun _ _ => false
  edges : WfIri → Point n → Point n → Bool := fun _ _ _ => false
  dataAt : WfIri → Point n → Bool := fun _ _ => false
  named : WfIri → Point n := fun _ => 0
  anonymous : String → Point n := fun _ => 0

namespace Model
variable {V : Type} {D : DS.DatatypeMap V} (m : Model n) (v : DS.Vocabulary D)

def cls (c : WfIri) (x : Point n) : Bool :=
  c == DS.thing || (c != DS.nothing && m.classesAt c x)

def obj (p : WfIri) (x y : Point n) : Bool :=
  p == DS.topObject || (p != DS.bottomObject && m.edges p x y)

def data (p : WfIri) (x : Point n) : Bool :=
  p == DS.topData || (p != DS.bottomData && m.dataAt p x)

def op : ObjPropExpr → Point n → Point n → Bool
  | .prop p => m.obj p
  | .inverse p => fun x y => m.obj p y x

def ind : Individual → Point n
  | .named i => m.named i
  | .anon a => m.anonymous a

/-- The extra data element ensures nonemptiness even for a datatype
map with no values. Every datatype in the map gets exactly its image. -/
def interpret : DS.Interpretation v (Point n) (Option V) where
  objNonempty := ⟨0⟩
  defaultData := none
  embed := some
  injective _ _ := Option.some.inj
  cls c x := m.cls c x = true
  obj p x y := m.obj p x y = true
  dp p x _ := m.data p x = true
  named := m.named
  anonymous := m.anonymous
  datatype t y := t = DS.rdfsLiteral ∨ ∃ a, D.space t a ∧ some a = y
  isNamed _ := True
  thing _ := by simp [cls]
  nothing _ := by simp [cls]; decide
  topObject _ _ := by simp [obj]
  bottomObject _ _ := by simp [obj]; decide
  topData _ _ := by simp [data]
  bottomData _ _ := by simp [data]; decide
  literalTop _ := .inl rfl
  agrees t ht _ := by
    have hn : t ≠ DS.rdfsLiteral := fun e => D.excludesLiteral (e ▸ ht)
    simp [hn]
  named_mem _ _ := trivial

@[simp] theorem ind_eq (a : Individual) : (m.interpret v).individual a = m.ind a := by
  cases a <;> rfl

theorem op_iff (p : ObjPropExpr) (x y : Point n) :
    m.op p x y = true ↔ (m.interpret v).op p x y := by cases p <;> rfl

theorem cls_iff (c : WfIri) (x : Point n) :
    m.cls c x = true ↔ (m.interpret v).cls c x := Iff.rfl

#print axioms interpret
end Model
end L4Factoidal.OWL.Finite

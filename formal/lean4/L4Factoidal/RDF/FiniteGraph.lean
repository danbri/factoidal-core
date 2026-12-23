/-
A finite interface to RDF graph denotations for executable clients.
RDF 1.1 Concepts §3. Equality is equality of triple sets in one
blank-node scope. Renaming across scopes is a separate operation.
-/
import L4Factoidal.RDF.GraphDenotation

namespace L4Factoidal.RDF

/-- Finite input whose consumers must respect graph equality. In
particular, no consumer can observe triple order or multiplicity. -/
def FiniteGraph := Quot (fun xs ys => GraphDen.ofList xs = .ofList ys)

namespace FiniteGraph

def ofList (xs : List Triple) : FiniteGraph := Quot.mk _ xs

/-- Lift an implementation on presentations, given its invariance
proof. The unrestricted mathematical graph remains `GraphDen`. -/
def lift {α : Sort u} (f : List Triple → α)
    (respects : ∀ {xs ys}, GraphDen.ofList xs = .ofList ys → f xs = f ys) :
    FiniteGraph → α :=
  Quot.lift f (fun _ _ h => respects h)

def denote : FiniteGraph → GraphDen := lift GraphDen.ofList id

@[simp] theorem denote_ofList (xs : List Triple) : (ofList xs).denote = .ofList xs := rfl

theorem induction {P : FiniteGraph → Prop} (g : FiniteGraph)
    (each : ∀ xs, P (ofList xs)) : P g := Quot.ind each g

/-- Binary operations must be invariant under independent changes of
presentation on both sides. In particular a conclusion and a premise
need not share a blank-node assignment. -/
def lift₂ {α : Sort u} (f : List Triple → List Triple → α)
    (respects : ∀ {xs xs' ys ys'}, GraphDen.ofList xs = .ofList xs' →
      GraphDen.ofList ys = .ofList ys' → f xs ys = f xs' ys') :
    FiniteGraph → FiniteGraph → α :=
  lift (fun xs => lift (f xs) (fun eq => respects rfl eq)) (by
    intro xs xs' eq
    funext h
    induction h using induction with
    | each ys => exact respects (ys := ys) eq rfl)

/-- Computation.
Says: the lifted operation computes by the original function on any
presentations of the two inputs.
Does not say: every binary operation on lists respects graph equality. -/
@[simp] theorem lift₂_ofList {α : Sort u} (f : List Triple → List Triple → α)
    (respects : ∀ {xs xs' ys ys'}, GraphDen.ofList xs = .ofList xs' →
      GraphDen.ofList ys = .ofList ys' → f xs ys = f xs' ys')
    (xs ys : List Triple) : lift₂ f respects (ofList xs) (ofList ys) = f xs ys := rfl

@[ext] theorem ext {g h : FiniteGraph} (same : g.denote = h.denote) : g = h := by
  induction g using induction with
  | each xs =>
    induction h using induction with
    | each ys => exact Quot.sound same

theorem ofList_eq_iff {xs ys : List Triple} :
    ofList xs = ofList ys ↔ ∀ t, t ∈ xs ↔ t ∈ ys :=
  ⟨fun h => GraphDen.ofList_eq_iff.mp (congrArg denote h),
    fun h => ext (GraphDen.ofList_eq_iff.mpr h)⟩

theorem perm {xs ys : List Triple} (same : xs.Perm ys) : ofList xs = ofList ys :=
  ext (GraphDen.ofList_perm same)

@[simp] theorem duplicate (t : Triple) (xs : List Triple) :
    ofList (t :: t :: xs) = ofList (t :: xs) := ext (GraphDen.ofList_duplicate t xs)

#print axioms lift₂_ofList
#print axioms ext
#print axioms ofList_eq_iff

end FiniteGraph
end L4Factoidal.RDF

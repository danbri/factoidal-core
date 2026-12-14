/-
OWL 2 Direct Semantics, second edition, §§2.2–2.5, Tables 4–6.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

A range that is also defined by an upper bound on the inverse
property covers the entire object domain. A singleton nominal for
that range therefore forces the object domain to be a singleton.
There is no corresponding bound on the separate data domain.
-/
import L4Factoidal.OWL.DirectModels
import L4Factoidal.OWL.FiniteCardinality

namespace L4Factoidal.OWL.DS
open Struct

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
    {α β γ δ : List Annotation} {p q : ObjPropExpr} {c : ClassExpr}
    {k : Nat} {filler : Option ClassExpr} {d : Individual} {O : Ontology}

namespace Interpretation
variable (I : Interpretation v Obj Data)

/-- Outside the range of p an object has no q-successors, so it
satisfies every nonnegative upper bound, including a qualified one.
Functionality and finiteness of the property are unnecessary. -/
theorem inverseBound_all
    (hinv : I.holds (.inverseObjectProperties α p q))
    (hrange : I.holds (.objectPropertyRange β p c))
    (hmax : I.holds (.equivalentClasses γ [c, .maxCard k q filler]))
    (x : Obj) : I.expr c x := by
  apply Classical.byContradiction
  intro outside
  apply outside
  apply (hmax c (by simp) (.maxCard k q filler) (by simp) x).mpr
  rw [expr]
  rintro ⟨f, _, good⟩
  let i : Fin (k+1) := ⟨0, Nat.zero_lt_succ k⟩
  exact outside (hrange (f i) x ((hinv (f i) x).mpr (good i).1))

/-- All objects are denoted by one of the listed individuals. The
names need not be distinct and their denotations may coincide. -/
theorem inverseBound_cover {ds : List Individual}
    (hinv : I.holds (.inverseObjectProperties α p q))
    (hrange : I.holds (.objectPropertyRange β p c))
    (hmax : I.holds (.equivalentClasses γ [c, .maxCard k q filler]))
    (hone : I.holds (.equivalentClasses δ [c, .oneOf ds]))
    (x : Obj) : ∃ a ∈ ds, I.individual a = x := by
  have hx := (hone c (by simp) (.oneOf ds) (by simp) x).mp
    (I.inverseBound_all hinv hrange hmax x)
  rwa [expr] at hx

/-- An interpretation already requires a nonempty object domain.
The singleton conclusion includes unnamed objects. -/
theorem inverseBound_singleton
    (hinv : I.holds (.inverseObjectProperties α p q))
    (hrange : I.holds (.objectPropertyRange β p c))
    (hmax : I.holds (.equivalentClasses γ [c, .maxCard k q filler]))
    (hone : I.holds (.equivalentClasses δ [c, .oneOf [d]])) :
    Subsingleton Obj := by
  have eq (x : Obj) : I.individual d = x := by
    simpa using I.inverseBound_cover hinv hrange hmax hone x
  exact ⟨fun x y => (eq x).symm.trans (eq y)⟩

/-- §2.4 allows one assignment of anonymous individuals witnessing
all four axioms. This assignment leaves the object domain fixed. -/
theorem model_inverseBound_singleton (model : I.Model O)
    (hinv : O (.inverseObjectProperties α p q))
    (hrange : O (.objectPropertyRange β p c))
    (hmax : O (.equivalentClasses γ [c, .maxCard k q filler]))
    (hone : O (.equivalentClasses δ [c, .oneOf [d]])) :
    Subsingleton Obj := by
  obtain ⟨σ, h⟩ := model
  exact (I.reassign σ).inverseBound_singleton (h _ hinv) (h _ hrange) (h _ hmax) (h _ hone)

/-- A singleton object domain bounds every set of object successors.
An empty exact cardinality class alone does not imply inconsistency. -/
theorem exact_empty_of_subsingleton (h : Subsingleton Obj)
    {n : Nat} {r : ObjPropExpr} {filter : Option ClassExpr}
    (hn : 2 ≤ n) (x : Obj) : ¬ I.expr (.exactCard n r filter) x := by
  rw [expr]
  intro hx
  have bound := Direct.atLeast_le_length [x]
    (fun y _ => List.mem_singleton.mpr (h.elim y x)) hx.1
  exact Nat.not_le_of_lt hn bound

end Interpretation

/-- §2.5. Such a theory cannot have a model containing a member
of a class defined by an exact object cardinality of at least two.
A new assignment of anonymous individuals cannot change that result. -/
theorem inverseBound_class_unsatisfiable (v : Vocabulary D)
    {ε : List Annotation} {a : ClassExpr} {n : Nat} {r : ObjPropExpr}
    {filter : Option ClassExpr}
    (hinv : O (.inverseObjectProperties α p q))
    (hrange : O (.objectPropertyRange β p c))
    (hmax : O (.equivalentClasses γ [c, .maxCard k q filler]))
    (hone : O (.equivalentClasses δ [c, .oneOf [d]]))
    (hexact : O (.equivalentClasses ε [a, .exactCard n r filter]))
    (hn : 2 ≤ n) : ¬ ClassSatisfiable v O a := by
  rintro ⟨Obj, Data, I, model, x, hx⟩
  have single := I.model_inverseBound_singleton model hinv hrange hmax hone
  obtain ⟨σ, h⟩ := model
  have same : σ = I.anonymous := funext fun _ => single.elim _ _
  rw [same, I.reassign_self] at h
  exact I.exact_empty_of_subsingleton single hn x
    ((h _ hexact a (by simp) (.exactCard n r filter) (by simp) x).mp hx)

#print axioms Interpretation.inverseBound_all
#print axioms Interpretation.inverseBound_cover
#print axioms Interpretation.inverseBound_singleton
#print axioms Interpretation.model_inverseBound_singleton
#print axioms Interpretation.exact_empty_of_subsingleton
#print axioms inverseBound_class_unsatisfiable

end L4Factoidal.OWL.DS

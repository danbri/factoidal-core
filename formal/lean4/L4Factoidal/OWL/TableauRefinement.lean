/-
OWL 2 Direct Semantics, second edition (11 December 2012), Tables 4 and 10.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Refinement of class interpretation and individual assertions for the
fragment shared by Tableau and DirectSpec. Cardinalities count distinct
elements of the interpretation domain. Repeated assertions or multiple
individual names denoting one object do not supply extra witnesses.
-/
import L4Factoidal.OWL.Tableau

namespace L4Factoidal.OWL

variable {δ : Type}

/-- A duplicate-free list of length n witnesses n distinct members of
a predicate exactly when an injective family indexed by Fin n does.
Neither the predicate nor equality on its domain needs a decision procedure. -/
theorem Direct.list_iff_atLeast (n : Nat) (P : δ → Prop) :
    (∃ l : List δ, l.length = n ∧ l.Pairwise (· ≠ ·) ∧ ∀ y ∈ l, P y) ↔
    Direct.AtLeast n P := by
  constructor
  · rintro ⟨l, rfl, distinct, valid⟩
    refine ⟨l.get, ?_, fun i => valid _ (l.get_mem i)⟩
    intro i j same
    have sep := List.pairwise_iff_getElem.mp distinct
    rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
    · exact False.elim (sep _ _ i.isLt j.isLt lt same)
    · exact Fin.ext eq
    · exact False.elim (sep _ _ j.isLt i.isLt gt same.symm)
  · rintro ⟨f, inj, valid⟩
    refine ⟨List.ofFn f, List.length_ofFn, List.pairwise_iff_getElem.mpr ?_, ?_⟩
    · intro i j hi hj lt same
      rw [List.getElem_ofFn hi, List.getElem_ofFn hj] at same
      exact Nat.ne_of_lt lt (congrArg Fin.val (inj _ _ same))
    · intro y hy
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
      exact valid i

/-- The tableau interpretation agrees with OWL 2 Direct Semantics Table 4
on every class expression in the shared fragment, including nested qualified
cardinalities. The statement also covers infinite domains. -/
theorem Interp.sem_iff_extension (I : Interp δ) (c : Concept) (x : δ) :
    I.sem c x ↔ Direct.extension I c x := by
  induction c generalizing x with
  | atom | top | bot => rfl
  | neg c ih | all _ c ih | ex _ c ih =>
    simp only [Interp.sem, Direct.extension, ih]
  | conj _ _ ih₁ ih₂ | disj _ _ ih₁ ih₂ =>
    simp only [Interp.sem, Direct.extension, ih₁, ih₂]
  | atLeast n r => exact Direct.list_iff_atLeast n (I.role r x)
  | atMost n r => exact not_congr (Direct.list_iff_atLeast (n + 1) (I.role r x))
  | atLeastQ n r c ih =>
    simp only [Interp.sem, Direct.extension, ih]
    exact Direct.list_iff_atLeast n (fun y => I.role r x y ∧ Direct.extension I c y)
  | atMostQ n r c ih =>
    simp only [Interp.sem, Direct.extension, ih]
    exact not_congr (Direct.list_iff_atLeast (n + 1)
      (fun y => I.role r x y ∧ Direct.extension I c y))

/-- Replace the tableau semantics by the specification under binders. -/
theorem Interp.sem_eq_extension (I : Interp δ) : I.sem = Direct.extension I :=
  funext fun c => funext fun x => propext (I.sem_iff_extension c x)

/-- Each assertion in a tableau ABox denotes a Table 10 axiom. -/
def Assertion.toDirect : Assertion → Direct.Axiom
  | .inst a c => .classAssertion a c
  | .rel r a b => .propertyAssertion r a b
  | .diff a b => .different a b

/-- A tableau assertion has exactly its Direct Semantics truth condition
under the same interpretation and individual assignment. -/
theorem satisfies_iff_direct (I : Interp δ) (σ : Ind → δ) (φ : Assertion) :
    Satisfies I σ φ ↔ Direct.holds I σ φ.toDirect := by
  cases φ with
  | inst a c => exact I.sem_iff_extension c (σ a)
  | rel | diff => rfl

#print axioms Direct.list_iff_atLeast
#print axioms Interp.sem_iff_extension
#print axioms Interp.sem_eq_extension
#print axioms satisfies_iff_direct

end L4Factoidal.OWL

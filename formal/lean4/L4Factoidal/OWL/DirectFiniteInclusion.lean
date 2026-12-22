/-
OWL 2 Direct Semantics, Tables 4–6, second edition (2012).
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Only the extension shown to have a finite bound must be finite.
An inverse-functional property need not be functional. For each finite
family of sources, select one target per source. Inverse functionality
makes these targets distinct.
-/
import L4Factoidal.OWL.DirectDisjointBounds
import L4Factoidal.OWL.FiniteCardinality

namespace L4Factoidal.OWL
open Struct

namespace Direct

/-- A finite upper bound on the extension of a predicate. -/
def FiniteBound {δ : Type} (P : δ → Prop) : Prop := ∃ n, ¬ AtLeast n P

/-- Every finite lower bound on P is also a lower bound on Q.
For infinite predicates this need not compare infinite cardinalities. -/
def PreservesBounds {δ : Type} (P Q : δ → Prop) : Prop :=
  ∀ n, AtLeast n P → AtLeast n Q

variable {δ : Type} {P Q R : δ → Prop}

theorem PreservesBounds.trans (left : PreservesBounds P Q) (right : PreservesBounds Q R) :
    PreservesBounds P R := fun n h => right n (left n h)

theorem PreservesBounds.of_subset (le : ∀ x, P x → Q x) : PreservesBounds P Q :=
  fun _ h => h.weaken (Nat.le_refl _) le

theorem PreservesBounds.finite (h : PreservesBounds P Q) (bound : FiniteBound Q) :
    FiniteBound P := by
  obtain ⟨n,b⟩ := bound
  exact ⟨n,fun large => b (h n large)⟩

theorem PreservesBounds.empty (h : PreservesBounds P Q) (none : ∀ y, ¬ Q y) :
    ∀ x, ¬ P x := by
  intro x px
  obtain ⟨f,_,mem⟩ := h 1 ⟨fun _ => x,fun i j _ => Subsingleton.elim i j,fun _ => px⟩
  exact none _ (mem 0)

/-- If Q is a finite subset of P and P transfers all its lower bounds
back to Q, then Q exhausts P. Otherwise a single extra member of P
would raise any lower bound on Q by one. -/
theorem PreservesBounds.exhausts (h : PreservesBounds P Q) (bound : FiniteBound Q)
    (sub : ∀ x, Q x → P x) : ∀ x, P x → Q x := by
  intro x px
  apply Classical.byContradiction
  intro miss
  have single : AtLeast 1 (fun y => y = x) :=
    ⟨fun _ => x,fun i j _ => Subsingleton.elim i j,fun _ => rfl⟩
  have all (n : Nat) : AtLeast n Q := by
    induction n with
    | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    | succ n ih =>
      have extra := ih.add_of_disjoint single (fun _ q eq => miss (eq ▸ q))
      exact h _ (extra.weaken (Nat.le_refl _) fun y hy =>
        hy.elim (sub y) (fun eq => eq.symm ▸ px))
  obtain ⟨n,limit⟩ := bound
  exact limit (all n)

theorem PreservesBounds.disjoint_empty (h : PreservesBounds P Q) (bound : FiniteBound Q)
    (left : ∀ x, Q x → P x) (right : ∀ x, R x → P x)
    (apart : ∀ x, Q x → R x → False) : ∀ x, ¬ R x :=
  fun x rx => apart x (h.exhausts bound left x (right x rx)) rx

end Direct

namespace DS.Interpretation
open Direct

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
    (I : Interpretation v Obj Data) {a b : ClassExpr} {p : ObjPropExpr}

/-- Different sources must have different chosen witnesses. -/
theorem preservesBounds_of_inverseFunctional
    (req : ∀ x, I.expr a x → I.expr (.someValuesFrom p b) x)
    (unique : I.characteristic .inverseFunctional p) :
    PreservesBounds (I.expr a) (I.expr b) := by
  rintro n ⟨f,inj,mem⟩
  have step (i : Fin n) : ∃ y, I.op p (f i) y ∧ I.expr b y := by
    simpa only [expr] using req _ (mem i)
  let g (i : Fin n) := Classical.choose (step i)
  have edge (i : Fin n) : I.op p (f i) (g i) ∧ I.expr b (g i) := Classical.choose_spec (step i)
  exact ⟨g,fun i j eq => inj i j (unique _ _ _ (edge i).1 (eq.symm ▸ (edge j).1)),
    fun i => (edge i).2⟩

/-- An enumeration gives an upper bound, even with co-denoting names. -/
theorem finite_of_enumeration (is : List Individual)
    (cover : ∀ x, I.expr a x → I.expr (.oneOf is) x) : FiniteBound (I.expr a) := by
  refine ⟨(is.map I.individual).length + 1,fun many => Nat.lt_irrefl _
    (atLeast_le_length (is.map I.individual) ?_ many)⟩
  intro x hx
  have mem := cover x hx
  rw [expr] at mem
  exact List.mem_map.mpr mem

end DS.Interpretation

#print axioms Direct.PreservesBounds.disjoint_empty
#print axioms DS.Interpretation.preservesBounds_of_inverseFunctional
#print axioms DS.Interpretation.finite_of_enumeration
end L4Factoidal.OWL

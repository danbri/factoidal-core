/-
OWL 2 Direct Semantics §§2.2–2.4 and Structural Specification §§3.4, 5.6.2.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/

Locality of anonymous assignments. An axiom can observe the values
assigned to its own anonymous individuals. Changing the values assigned to
other sources leaves its satisfaction unchanged. All named individuals
retain the same interpretation across sources.
-/
import L4Factoidal.OWL.DirectModels

namespace L4Factoidal.OWL.DS
open Struct

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}

/-- Restrict the anonymous individuals of a vocabulary to the given set
of node identifiers. The vocabulary of named individuals is unchanged. -/
def Scope.localVocab (v : Vocabulary D) (S : String → Prop) : Vocabulary D :=
  { v with individuals := fun i => v.individuals i ∧ ∀ b, i = .anon b → S b }

namespace Interpretation
variable (I : Interpretation v Obj Data)

/-- Tables 1 and 6. Relational composition depends only on the object
property interpretations. -/
theorem chain_reassign (σ : String → Obj) : (I.reassign σ).chain = I.chain := by
  funext ps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    funext x y
    rw [chain, chain, ih]
    rfl

/-- Table 3. Data ranges have no individual occurrences. -/
theorem range_reassign (σ : String → Obj) : (I.reassign σ).range = I.range := by
  funext r y
  induction r, y using Interpretation.range.induct with
  | case2 rs y ih =>
    rw [range, range]
    exact propext (forall_congr' fun r => forall_congr' fun h => iff_of_eq (ih r h))
  | case3 rs y ih =>
    rw [range, range]
    exact propext (exists_congr fun r => exists_congr fun h => iff_of_eq (ih r h))
  | case4 r y ih => rw [range, range, ih]
  | _ => rw [range, range]; rfl

private theorem dataFillers_reassign (σ : String → Obj) :
    (I.reassign σ).dataFillers = I.dataFillers := by
  funext x p r y
  rw [dataFillers, dataFillers, I.range_reassign]
  rfl

variable {S : String → Prop} {σ τ : String → Obj}

theorem individual_local {i : Individual} (hi : (Scope.localVocab v S).individuals i)
    (agree : ∀ b, S b → σ b = τ b) :
    (I.reassign σ).individual i = (I.reassign τ).individual i := by
  cases i with
  | named => rfl
  | anon b => exact agree b (hi.2 b rfl)

/-- Table 4. Matching values for the anonymous individuals that can
occur in an expression determine the same class extension. -/
theorem expr_local {c : ClassExpr} (hc : Scope.expr (Scope.localVocab v S) c)
    (agree : ∀ b, S b → σ b = τ b) :
    (I.reassign σ).expr c = (I.reassign τ).expr c := by
  funext x
  induction c, x using Interpretation.expr.induct I with
  | case2 cs x ih =>
    rw [Scope.expr] at hc
    rw [expr, expr]
    exact propext (forall_congr' fun d => forall_congr' fun h => iff_of_eq (ih d h (hc d h)))
  | case3 cs x ih =>
    rw [Scope.expr] at hc
    rw [expr, expr]
    exact propext (exists_congr fun d => exists_congr fun h => iff_of_eq (ih d h (hc d h)))
  | case4 c x ih =>
    rw [Scope.expr] at hc
    rw [expr, expr, ih hc]
  | case5 is x =>
    rw [Scope.expr] at hc
    rw [expr, expr]
    apply propext
    apply exists_congr
    intro i
    exact and_congr_right fun h => by rw [I.individual_local (hc i h) agree]
  | case6 p c x ih | case7 p c x ih =>
    rw [Scope.expr] at hc
    have eq (y : Obj) := ih y hc.2
    simp only [expr, eq]
    rfl
  | case8 p i x =>
    rw [Scope.expr] at hc
    rw [expr, expr, I.individual_local hc.2 agree]
    rfl
  | case10 n p c x ih | case11 n p c x ih | case12 n p c x ih =>
    rw [Scope.expr] at hc
    have eq (y : Obj) : (∀ d ∈ c, (I.reassign σ).expr d y) =
        (∀ d ∈ c, (I.reassign τ).expr d y) := by
      exact propext (forall_congr' fun d => forall_congr' fun h =>
        iff_of_eq (ih y d h (hc.2 d h)))
    simp only [expr, eq]
    rfl
  | case13 | case14 => rw [expr, expr, I.range_reassign, I.range_reassign]; rfl
  | case16 | case17 | case18 => rw [expr, expr, I.dataFillers_reassign, I.dataFillers_reassign]
  | _ => rw [expr, expr]; rfl

private theorem disjoint_local {cs : List ClassExpr}
    (hc : ∀ c ∈ cs, Scope.expr (Scope.localVocab v S) c) (agree : ∀ b, S b → σ b = τ b) :
    (I.reassign σ).disjoint cs ↔ (I.reassign τ).disjoint cs := by
  unfold disjoint
  refine forall_congr' fun a => forall_congr' fun ha =>
    forall_congr' fun b => forall_congr' fun hb => ?_
  rw [I.expr_local (hc a ha) agree, I.expr_local (hc b hb) agree]

/-- Tables 5–10. The same anonymous assignment is used throughout each
axiom. The conclusion concerns satisfaction under this fixed assignment,
before the existential quantification of §2.4. -/
theorem holds_local {a : Axiom} (ha : Scope.axiom (Scope.localVocab v S) a)
    (agree : ∀ b, S b → σ b = τ b) :
    (I.reassign σ).holds a ↔ (I.reassign τ).holds a := by
  cases a with
  | subClassOf =>
    rw [Scope.axiom] at ha
    rw [holds, holds, I.expr_local ha.1 agree, I.expr_local ha.2 agree]
  | equivalentClasses =>
    rw [Scope.axiom] at ha
    rw [holds, holds]
    refine forall_congr' fun a => forall_congr' fun hx =>
      forall_congr' fun b => forall_congr' fun hy => ?_
    rw [I.expr_local (ha a hx) agree, I.expr_local (ha b hy) agree]
  | disjointClasses =>
    rw [Scope.axiom] at ha
    exact I.disjoint_local ha agree
  | disjointUnion =>
    rw [Scope.axiom] at ha
    rw [holds, holds]
    apply and_congr _ (I.disjoint_local ha.2 agree)
    refine forall_congr' fun x => iff_congr Iff.rfl (exists_congr fun a => ?_)
    exact and_congr_right fun h => by rw [I.expr_local (ha.2 a h) agree]
  | subObjectPropertyOf =>
    rw [holds, holds, I.chain_reassign, I.chain_reassign]
    rfl
  | objectPropertyDomain | objectPropertyRange | dataPropertyDomain =>
    rw [Scope.axiom] at ha
    rw [holds, holds, I.expr_local ha.2 agree]
    rfl
  | dataPropertyRange | datatypeDefinition =>
    rw [holds, holds, I.range_reassign, I.range_reassign]
    rfl
  | hasKey =>
    rw [Scope.axiom] at ha
    rw [holds, holds, key, key, I.expr_local ha.1 agree]
    rfl
  | sameIndividual | differentIndividuals =>
    rw [Scope.axiom] at ha
    rw [holds, holds]
    refine forall_congr' fun a => forall_congr' fun hx =>
      forall_congr' fun b => forall_congr' fun hy => ?_
    rw [I.individual_local (ha a hx) agree, I.individual_local (ha b hy) agree]
  | classAssertion =>
    rw [Scope.axiom] at ha
    rw [holds, holds, I.expr_local ha.1 agree, I.individual_local ha.2 agree]
  | objectPropertyAssertion | negativeObjectPropertyAssertion =>
    rw [Scope.axiom] at ha
    rw [holds, holds, I.individual_local ha.2.1 agree, I.individual_local ha.2.2 agree]
    rfl
  | dataPropertyAssertion | negativeDataPropertyAssertion =>
    rw [Scope.axiom] at ha
    rw [holds, holds, I.individual_local ha.2.1 agree]
    rfl
  | _ => rfl

#print axioms expr_local
#print axioms holds_local

end Interpretation
end L4Factoidal.OWL.DS

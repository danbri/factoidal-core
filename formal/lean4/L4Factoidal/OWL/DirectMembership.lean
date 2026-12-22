/-
OWL 2 Direct Semantics, second edition (11 December 2012), Tables 4, 5, 10.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Sufficient class membership rules over an arbitrary set of axioms.
A derivation refers to one assignment of all individuals. The assertions
may mention the same anonymous individual in several different places.
-/
import L4Factoidal.OWL.DirectImplications

namespace L4Factoidal.OWL.DS
open Struct

/-- A derivation in the axiom closure. The final rule uses an explicit
exclusion from d. If all other conjuncts hold, adding the complement
of c would imply membership in d, so the individual must belong to c. -/
inductive MemberOf (O : Ontology) : Individual → ClassExpr → Prop where
  | given {anns a c} : O (.classAssertion anns c a) → MemberOf O a c
  | top (a) : MemberOf O a (.cls thing)
  | apply {a c d} : Implies O c d → MemberOf O a c → MemberOf O a d
  | meet {a cs} : (∀ c ∈ cs, MemberOf O a c) → MemberOf O a (.intersection cs)
  | witness {anns a b p c} :
      O (.objectPropertyAssertion anns p a b) → MemberOf O b c →
      MemberOf O a (.someValuesFrom p c)
  | exclude {a cs c d} :
      Implies O (.intersection cs) d → MemberOf O a (.complement d) →
      (∀ b ∈ cs, b ≠ .complement c → MemberOf O a b) → MemberOf O a c

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
    {I : Interpretation v Obj Data} {O : Ontology} {a : Individual} {c : ClassExpr}

/-- Soundness requires no assumption that different individuals denote
different objects, or that every object is denoted by an individual. -/
theorem MemberOf.holds (h : MemberOf O a c) (sat : I.Satisfies O) :
    I.expr c (I.individual a) := by
  induction h with
  | given ax => exact sat _ ax
  | top => rw [Interpretation.expr]; exact I.thing _
  | apply rule _ ih => exact rule.preserves sat ih
  | meet _ ih => rw [Interpretation.expr]; exact ih
  | witness ax _ ih =>
    rw [Interpretation.expr]
    exact ⟨_, sat _ ax, ih⟩
  | @exclude i cs t d rule _ _ neg rest =>
    rw [Interpretation.expr] at neg
    apply Classical.byContradiction
    intro absent
    apply neg
    apply rule.preserves sat
    rw [Interpretation.expr]
    intro b hb
    by_cases eq : b = .complement t
    · rw [eq, Interpretation.expr]
      exact absent
    · exact rest b hb eq

#print axioms MemberOf.holds

end L4Factoidal.OWL.DS

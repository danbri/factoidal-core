/-
OWL 2 Direct Semantics (2012), Tables 4, 5 and 10.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Pointwise class membership laws in arbitrary interpretations. All
occurrences of an individual use the same assignment. Different names
may denote the same object.
-/
import L4Factoidal.OWL.DirectModels

namespace L4Factoidal.OWL.DS.Interpretation
open Struct

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
    (I : Interpretation v Obj Data)

/-- At every object all the equivalent classes contain it, or all omit it. -/
theorem equivalentClasses_iff_uniform (ann : List Annotation) (cs : List ClassExpr) :
    I.holds (.equivalentClasses ann cs) ↔
      ∀ x, (∀ c ∈ cs, I.expr c x) ∨ (∀ c ∈ cs, ¬ I.expr c x) := by
  constructor
  · intro h x
    by_cases has : ∃ c ∈ cs, I.expr c x
    · obtain ⟨c, hc, mem⟩ := has
      exact .inl fun d hd => (h c hc d hd x).mp mem
    · exact .inr fun c hc mem => has ⟨c, hc, mem⟩
  · intro h c hc d hd x
    rcases h x with all | none
    · exact ⟨fun _ => all d hd, fun _ => all c hc⟩
    · exact ⟨fun mem => absurd mem (none c hc), fun mem => absurd mem (none d hd)⟩

/-- An assertion checks inclusion of the singleton denoted by its subject. -/
theorem classAssertion_iff_pointwise (ann : List Annotation) (c : ClassExpr) (i : Individual) :
    I.holds (.classAssertion ann c i) ↔ ∀ x, I.individual i = x → I.expr c x :=
  ⟨by rintro h _ rfl; exact h, fun h => h _ rfl⟩

/-- An enumeration is a union of singleton extensions. Repeating the
same individual, even under another name, does not change the union. -/
theorem oneOf_iff_union (is : List Individual) (x : Obj) :
    I.expr (.oneOf is) x ↔ I.expr (.union (is.map fun i => .oneOf [i])) x := by
  rw [expr, expr]
  constructor
  · rintro ⟨i, hi, eq⟩
    refine ⟨.oneOf [i], List.mem_map_of_mem hi, ?_⟩
    simpa [expr] using eq
  · rintro ⟨c, hc, mem⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    exact ⟨i, hi, by simpa [expr] using mem⟩

/-- Complement of a union, for any number of operands. -/
theorem complement_union_iff (cs : List ClassExpr) (x : Obj) :
    I.expr (.complement (.union cs)) x ↔
      I.expr (.intersection (cs.map ClassExpr.complement)) x := by
  simp [expr]

#print axioms equivalentClasses_iff_uniform
#print axioms classAssertion_iff_pointwise
#print axioms oneOf_iff_union
#print axioms complement_union_iff

end L4Factoidal.OWL.DS.Interpretation

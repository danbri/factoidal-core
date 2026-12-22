/-
OWL 2 Direct Semantics, second edition, Tables 3, 4, 7, 10 and §§2.4–2.5.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Two enumerations can have several spellings of the same value. A
positive lower bound supplies a witness when their intersection has
at most one value. No finiteness of the data domain is assumed.
-/
import L4Factoidal.OWL.DirectModels
import L4Factoidal.OWL.NumericSemantics

namespace L4Factoidal.OWL.DS
open L4Factoidal.RDF Struct

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}

namespace Interpretation

variable (I : Interpretation v Obj Data) {p : WfIri} {x : Obj}
    {n : Nat} {r : Option DataRange} {ls rs : List WfLiteral} {target : WfLiteral}

/-- All fillers of p at x belong to both enumerations. These may
come from global property ranges or local universal restrictions.
Repetitions and lexical aliases affect neither premise. -/
theorem data_of_overlap (pos : 0 < n) (need : I.expr (.dataMinCard n p r) x)
    (left : ∀ y, I.dp p x y → I.range (.oneOf ls) y)
    (right : ∀ y, I.dp p x y → I.range (.oneOf rs) y)
    (only : ∀ l ∈ ls, ∀ m ∈ rs, I.literal l = I.literal m → I.literal l = I.literal target) :
    I.dp p x (I.literal target) := by
  rw [expr] at need
  obtain ⟨f, _, ok⟩ := need
  have edge := (ok ⟨0,pos⟩).1
  have lhs := left _ edge
  have rhs := right _ edge
  rw [range] at lhs rhs
  obtain ⟨l,hl,le⟩ := lhs
  obtain ⟨m,hm,me⟩ := rhs
  exact (le.symm.trans (only l hl m hm (le.trans me.symm))) ▸ edge

/-- An exact numeric criterion for the same inference. Every compared
literal must have an identified denotation under the supplied map. -/
theorem data_of_numeric_overlap {e : Numeric.RealValue → V} (laws : Numeric.Agrees D e)
    (pos : 0 < n) (need : I.expr (.dataMinCard n p r) x)
    (left : ∀ y, I.dp p x y → I.range (.oneOf ls) y)
    (right : ∀ y, I.dp p x y → I.range (.oneOf rs) y)
    {q : Rat} (value : Numeric.code target = some q)
    (only : ∀ l ∈ ls, ∀ m ∈ rs, ∃ a b, Numeric.code l = some a ∧
      Numeric.code m = some b ∧ (a = b → a = q)) :
    I.dp p x (I.literal target) := by
  apply I.data_of_overlap pos need left right
  intro l hl m hm eq
  obtain ⟨a,b,la,mb,unique⟩ := only l hl m hm
  exact (laws.same_value I la value).mpr (unique ((laws.same_value I la mb).mp eq))

end Interpretation

/-- More generally, the missing edge can be tested against *all*
constraints at once. The subject is named, so its denotation is fixed
when changing anonymous assignments between premise and conclusion. -/
theorem data_forced_iff (v : Vocabulary D) (O : Ontology) (p a : WfIri) (l : WfLiteral) :
    (∀ Obj Data (I : Interpretation v Obj Data), I.Satisfies O → I.dp p (I.named a) (I.literal l)) ↔
    ¬ Satisfiable v (fun f => f = .negativeDataPropertyAssertion [] p (.named a) l ∨ O f) := by
  rw [satisfiable_iff_satisfied]
  constructor
  · rintro forced ⟨U,W,I,sat⟩
    have edge := forced U W I (fun f h => sat f (.inr h))
    exact sat _ (.inl rfl) edge
  · intro impossible U W I sat
    apply Classical.byContradiction
    intro missing
    refine impossible ⟨U,W,I,?_⟩
    rintro f (rfl | h)
    · exact missing
    · exact sat f h

/-- A negative data assertion follows when adding the positive edge
makes the ontology inconsistent. -/
theorem data_excluded_iff (v : Vocabulary D) (O : Ontology) (p a : WfIri) (l : WfLiteral) :
    (∀ Obj Data (I : Interpretation v Obj Data), I.Satisfies O → ¬ I.dp p (I.named a) (I.literal l)) ↔
    ¬ Satisfiable v (fun f => f = .dataPropertyAssertion [] p (.named a) l ∨ O f) := by
  rw [satisfiable_iff_satisfied]
  constructor
  · rintro excluded ⟨U,W,I,sat⟩
    exact excluded U W I (fun f h => sat f (.inr h)) (sat _ (.inl rfl))
  · intro impossible U W I sat edge
    refine impossible ⟨U,W,I,?_⟩
    rintro f (rfl | h)
    · exact edge
    · exact sat f h

#print axioms Interpretation.data_of_overlap
#print axioms Interpretation.data_of_numeric_overlap
#print axioms data_forced_iff
#print axioms data_excluded_iff
end L4Factoidal.OWL.DS

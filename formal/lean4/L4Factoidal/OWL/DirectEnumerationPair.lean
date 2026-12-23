/-
OWL 2 Direct Semantics, Tables 3, 4 and 10, §§2.4–2.5.
https://www.w3.org/TR/2009/REC-owl2-direct-semantics-20091027/
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

The minimum counts data values. A universal restriction bounds them
by the image of the enumeration, even when the lexical forms differ.
As in DirectModels, vocabulary scope and structural checks are separate.
-/
import L4Factoidal.OWL.DirectEditions
import L4Factoidal.OWL.FiniteCardinality

namespace L4Factoidal.OWL.DS.EnumerationPair
open L4Factoidal.RDF Struct

def theory (p x : WfIri) (l r : WfLiteral) : Ontology :=
  fun f => f = .declaration [] .dataProperty p ∨
    f = .classAssertion [] (.dataAllValuesFrom [p] (.oneOf [l,r])) (.named x) ∨
    f = .classAssertion [] (.dataMinCard 2 p none) (.named x)

variable {V : Type} {D : DatatypeMap V} (v : Vocabulary D)

/-- A singleton object domain suffices. The data domain embeds every
value in the map, including those outside the extension of p. -/
private def witness (p : WfIri) (a b : V) : Interpretation v Unit (Option V) where
  objNonempty := ⟨()⟩
  defaultData := none
  embed := some
  injective _ _ := Option.some.inj
  cls c _ := c = thing
  obj q _ _ := q = topObject
  dp q _ y := q = topData ∨ q = p ∧ q ≠ bottomData ∧ y ∈ [some a,some b]
  named _ := ()
  anonymous _ := ()
  datatype d y := d = rdfsLiteral ∨ ∃ c, D.space d c ∧ some c = y
  isNamed _ := True
  thing _ := rfl
  nothing _ := by decide
  topObject _ _ := rfl
  bottomObject _ _ := by decide
  topData _ _ := .inl rfl
  bottomData _ _ := by simp [show bottomData ≠ topData by decide]
  literalTop _ := .inl rfl
  agrees _ ht _ := or_iff_right (fun eq => D.excludesLiteral (eq ▸ ht))
  named_mem _ _ := trivial

/-- Characterisation.
Says: for an ordinary property and two defined literals the two
restrictions are jointly satisfiable exactly when the values differ.
Does not say: adding arbitrary further axioms preserves satisfiability. -/
theorem satisfiable_iff (x : WfIri) {p : WfIri} {l r : WfLiteral} {a b : V}
    (top : p ≠ topData) (bottom : p ≠ bottomData)
    (left : D.value l = some a) (right : D.value r = some b) :
    Satisfiable v (theory p x l r) ↔ a ≠ b := by
  rw [satisfiable_iff_satisfied]
  constructor
  · rintro ⟨_,_,I,sat⟩ rfl
    have all : ∀ y, I.dp p (I.named x) y → I.range (.oneOf [l,r]) y := by
      have restriction := sat _ (.inr (.inl rfl))
      simpa [Interpretation.holds, Interpretation.expr, Interpretation.individual] using restriction
    have two : Direct.AtLeast 2 (I.dataFillers (I.named x) p none) := by
      simpa [Interpretation.holds, Interpretation.expr, Interpretation.individual]
        using sat _ (.inr (.inr rfl))
    have bound := Direct.atLeast_le_length [I.embed a] (fun y hy => ?_) two
    · exact (by decide : ¬ 2 ≤ 1) bound
    · have entry := all y hy.1
      simpa [Interpretation.range, or_and_right, exists_or, I.literal_of_value left,
        I.literal_of_value right, eq_comm] using entry
  · intro ne
    let I := witness v p a b
    refine ⟨_,_,I,?_⟩
    rintro f (rfl | rfl | rfl)
    · exact True.intro
    · rw [Interpretation.holds, Interpretation.expr]
      refine ⟨p,rfl,fun y h => ?_⟩
      have entry : y ∈ [some a,some b] := ((h.resolve_left top).2).2
      rw [Interpretation.range]
      rcases List.mem_cons.mp entry with rfl | hb
      · exact ⟨l, by simp, I.literal_of_value left⟩
      · obtain rfl := List.mem_singleton.mp hb
        exact ⟨r, by simp, I.literal_of_value right⟩
    · rw [Interpretation.holds, Interpretation.expr]
      refine (Direct.atLeast_iff_length [some a,some b] (by simp [ne]) ?_ 2).mpr (by simp)
      intro y
      simp [Interpretation.dataFillers, I, witness, top, bottom]

/-- Characterisation.
Says: the 2009 condition yields the same result for these key-free
axioms with the same datatype map and vocabulary.
Does not say: datatype requirements coincide across editions. -/
theorem first_satisfiable_iff (x : WfIri) {p : WfIri} {l r : WfLiteral} {a b : V}
    (top : p ≠ topData) (bottom : p ≠ bottomData)
    (left : D.value l = some a) (right : D.value r = some b) :
    FirstEdition.Satisfiable v (theory p x l r) ↔ a ≠ b := by
  rw [← satisfiable_iff v x top bottom left right]
  have free : FirstEdition.KeyFree (theory p x l r) := by
    simp [FirstEdition.KeyFree, theory]
  unfold FirstEdition.Satisfiable Satisfiable
  simp only [FirstEdition.keyFree_model _ free]

#print axioms satisfiable_iff
#print axioms first_satisfiable_iff
end L4Factoidal.OWL.DS.EnumerationPair

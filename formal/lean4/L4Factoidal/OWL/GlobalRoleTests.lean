/-
OWL 2 Structural Specification §11.1 (11 December 2012).
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Property_Hierarchy_and_Simple_Object_Property_Expressions
-/
import L4Factoidal.OWL.GlobalRoles

namespace L4Factoidal.OWL.Struct.DL.Tests
open L4Factoidal.RDF Structural

private def anns : Annotations := fun _ => False
private def f : WfIri := ⟨"urn:hasFather", rfl⟩
private def b : WfIri := ⟨"urn:hasBiologicalFather", rfl⟩
private def u : WfIri := ⟨"urn:hasUncle", rfl⟩
private def r : WfIri := ⟨"urn:hasRelative", rfl⟩
private def s : WfIri := ⟨"urn:hasBrother", rfl⟩

/-- The three axioms in the example following the §11.1 definition. -/
private inductive Family : AxiomId → Prop where
  | chain : Family (.subObjectPropertyOf anns [.prop f, .prop s] (.prop u))
  | uncle : Family (.subObjectPropertyOf anns [.prop u] (.prop r))
  | father : Family (.subObjectPropertyOf anns [.prop b] (.prop f))

/-- An invariant for the upward closure of the composite properties. -/
private def upper : ObjPropExpr → Prop
  | .prop p | .inverse p => p = u ∨ p = r ∨ p = DS.topObject ∨ p = DS.bottomObject

private theorem upper_inv (p : ObjPropExpr) : upper (inv p) ↔ upper p := by cases p <;> rfl

private theorem generated_upper {p} (h : Generated Family p) : upper p := by
  obtain ⟨_, h | ⟨_, n, h⟩⟩ := h
  · cases h
  · cases h
    · exact .inl rfl
    · simp at n
    · simp at n

private theorem step_upper {p q} (h : Step Family p q) : upper p → upper q := by
  induction h with
  | sub h =>
    cases h
    · exact fun _ => .inr (.inl rfl)
    · intro hb
      simp [upper] at hb
      exact absurd hb (by decide)
  | equiv h | inverse₁ h | inverse₂ h | symmetric h => cases h
  | invert _ ih => simpa only [upper_inv] using ih

private theorem not_upper_simple {p} (out : ¬ upper p) : Simple Family p := by
  intro q reached composite
  have high : upper q := by
    rcases composite with rfl | rfl | h | h
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))
    · exact generated_upper h
    · exact (upper_inv q).mp (generated_upper h)
  apply out
  clear out composite
  induction reached with
  | refl => exact high
  | step _ s ih => exact step_upper s ih

theorem family_example :
    ¬ Simple Family (.prop u) ∧ ¬ Simple Family (.prop r) ∧
    Simple Family (.prop f) ∧ Simple Family (.prop b) := by
  have c : Composite Family (.prop u) :=
    .inr (.inr (.inl ⟨anns, .inr ⟨_, by decide, Family.chain⟩⟩))
  have bad : ¬ Simple Family (.prop u) :=
    fun h => h.not_composite (AllOPE.chain_target Family.chain) c
  refine ⟨bad, fun h => bad (h.inherited (Step.sub Family.uncle).reach), ?_, ?_⟩
  · exact not_upper_simple (by unfold upper; decide)
  · exact not_upper_simple (by unfold upper; decide)

private def builtins (a : AxiomId) : Prop :=
  a = .declaration anns .objectProperty DS.topObject ∨
  a = .declaration anns .objectProperty DS.bottomObject

/-- The distinction between a built-in and its inverse is syntactic.
The inverse occurs in AllOPE and has a reflexive edge, but the built-in
bullet in Composite does not close under inversion. -/
theorem builtin_example (i : WfIri) (h : i = DS.topObject ∨ i = DS.bottomObject) :
    AllOPE builtins (.inverse i) ∧ Composite builtins (.prop i) ∧
    ¬ Composite builtins (.inverse i) := by
  have present : builtins (.declaration anns .objectProperty i) := by
    rcases h with rfl | rfl <;> simp [builtins]
  refine ⟨AllOPE.inv_mem (p := .prop i) ⟨_, present, .inl ⟨rfl, rfl⟩⟩, ?_, ?_⟩
  · rcases h with rfl | rfl <;> simp [Composite]
  · simp [Composite, Generated, builtins]

/-- Class fillers under negation still contribute both orientations,
even when the containing axiom is about a data property. -/
theorem nested_occurrence :
    let c := classId (.complement (.someValuesFrom (.inverse f) (.cls DS.thing)))
    let ax : AxiomId → Prop := fun a => a = .dataPropertyDomain anns b c
    AllOPE ax (.prop f) ∧ AllOPE ax (.inverse f) := by
  intro c ax
  have h : AllOPE ax (.inverse f) := by
    refine ⟨.dataPropertyDomain anns b c, rfl, .inl ?_⟩
    apply ClassUses.child (d := classId (.someValuesFrom (.inverse f) (.cls DS.thing)))
    · exact ⟨_, rfl, rfl⟩
    · exact .here rfl
  exact ⟨h.inv_mem, h⟩

theorem no_punning :
    ¬ AllOPE (fun a => a = .declaration anns .dataProperty f) (.prop f) := by
  simp [AllOPE, Uses]

private inductive Links : AxiomId → Prop where
  | eqv : Links (.equivalentObjectProperties anns (members [.prop b, .prop f, .prop s]))
  | sym : Links (.objectPropertyCharacteristic anns .symmetric (.prop b))
  | inverse : Links (.inverseObjectProperties anns (.prop s) (.prop r))
  | trans : Links (.objectPropertyCharacteristic anns .transitive (.inverse r))

/-- The third operand of an equivalence and both directions of an
inverse-property axiom participate in the hierarchy. -/
theorem nary_inverse :
    Reach Links (.inverse b) (.inverse r) ∧ ¬ Simple Links (.prop b) := by
  have ne : ObjPropExpr.prop b ≠ .prop s := by
    intro h
    exact (by decide : b ≠ s) (ObjPropExpr.prop.inj h)
  have bs : Step Links (.prop b) (.prop s) :=
    .equiv Links.eqv (by simp [members]) (by simp [members]) ne
  have ib : Step Links (.inverse b) (.prop b) := (Step.symmetric Links.sym).invert
  have back := (Step.inverse₂ Links.inverse).reach.trans
    (Step.equiv Links.eqv (by simp [members]) (by simp [members]) (Ne.symm ne)).reach
  exact ⟨.step (.step ib.reach bs) (.inverse₁ Links.inverse),
    fun h => h _ back (.inr (.inr (.inl ⟨anns, .inl Links.trans⟩)))⟩

#print axioms family_example
#print axioms builtin_example
#print axioms nested_occurrence
#print axioms no_punning
#print axioms nary_inverse

end L4Factoidal.OWL.Struct.DL.Tests

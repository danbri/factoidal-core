/-
OWL 2 Direct Semantics §§2.3–2.5. An exact consistency test for one
individual and a functional data property with a set of XML fillers.
The index set may be infinite. It contains lexical forms, and their
denotation in the datatype map is an explicit premise.
-/
import L4Factoidal.OWL.DirectXmlLiteral

namespace L4Factoidal.OWL.DS.XmlLiteral
open L4Factoidal.RDF Struct

def xml (s : String) : WfLiteral := ⟨⟨s,rdfXMLLiteral,none,none⟩,rfl⟩

def functional (f : WfIri) (i : Individual) (ss : String → Prop) : DS.Ontology :=
  fun a => a = .declaration [] .dataProperty f ∨ a = .functionalDataProperty [] f ∨
    a = .classAssertion [] (.cls thing) i ∨
    ∃ s, ss s ∧ a = .dataPropertyAssertion [] f i (xml s)

/-- The property relates each object to precisely the supplied values.
The other ordinary data properties have empty extensions. -/
private def witness {A Obj Data : Type} {D : DatatypeMap A} {v : Vocabulary D}
    (I : Interpretation v Obj Data) (f : WfIri) (hb : f ≠ bottomData) (ss : String → Prop) :
    Interpretation v Obj Data :=
  { I with
    dp := fun q _ y => q = topData ∨ q = f ∧ ∃ s, ss s ∧ y = I.literal (xml s)
    topData := fun _ _ => .inl rfl
    bottomData := fun _ _ h =>
      h.elim (by decide : bottomData ≠ topData) (fun edge => hb edge.1.symm) }

/-- Any starting interpretation suffices. Its object and data domains
are retained when constructing a model in the reverse direction. -/
theorem functional_iff {A Obj Data : Type} {D : DatatypeMap A} {v : Vocabulary D}
    (I₀ : Interpretation v Obj Data)
    (inj : XmlLiteral.Injective D) {f : WfIri} (ht : f ≠ topData) (hb : f ≠ bottomData)
    (i : Individual) {ss : String → Prop} (scope : ∀ s, ss s → v.literals (xml s)) :
    Satisfiable v (functional f i ss) ↔ ∀ x, ss x → ∀ y, ss y → x = y := by
  rw [satisfiable_iff_satisfied]
  constructor
  · rintro ⟨_,_,I,sat⟩ x hx y hy
    have func : ∀ u z w, I.dp f u z → I.dp f u w → z = w :=
      sat _ (.inr (.inl rfl))
    have edge (s : String) (hs : ss s) :
        I.dp f (I.individual i) (I.literal (xml s)) :=
      sat _ (.inr (.inr (.inr ⟨s,hs,rfl⟩)))
    exact (XmlLiteral.literal_iff I inj (scope x hx) (scope y hy) rfl rfl).mp
      (func _ _ _ (edge x hx) (edge y hy))
  · intro unique
    refine ⟨_,_,witness I₀ f hb ss,?_⟩
    intro a ha
    rcases ha with rfl | rfl | rfl | ⟨s,hs,rfl⟩
    · exact True.intro
    · intro u x y hx hy
      obtain ⟨_,s,hs,rfl⟩ := hx.resolve_left ht
      obtain ⟨_,t,ht',rfl⟩ := hy.resolve_left ht
      rw [unique s hs t ht']
    · rw [Interpretation.holds,Interpretation.expr]
      exact (witness I₀ f hb ss).thing _
    · exact Or.inr ⟨rfl,s,hs,rfl⟩

#print axioms functional_iff
end L4Factoidal.OWL.DS.XmlLiteral

/-
OWL 2 Conformance §§3.2.4, 3.2.8 and 3.4, both Recommendations.
https://www.w3.org/TR/2009/REC-owl2-conformance-20091027/#Applicable_Semantics
https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/#Applicable_Semantics

A reduct to the test, semantics, alternative and status vocabulary.
The two semantics and four status values are distinct within each range.
I is a set of denotations. Names may first be identified by any chosen
interpretation. A fresh witness for the existential need not be a test
in the published suite. No assertion about the tested ontology follows.
-/
import L4Factoidal.OWL.ConformanceSpec

namespace L4Factoidal.OWL.Conformance.TestMetadata

inductive Status where
  | proposed | approved | rejected | extracredit
  deriving DecidableEq, Repr

/-- §3.4. Extra credit is a form of approval. Approval does not
imply that a checker is expected to run the test successfully. -/
def Status.wgApproved (s : Status) : Prop := s = .approved ∨ s = .extracredit

variable {I D : Type}

def Functional {A B : Type} (r : A → B → Prop) : Prop :=
  ∀ ⦃x y z⦄, r x y → r x z → y = z

structure Interpretation (D : Type) where
  test : D → Prop
  applies : D → Semantics → Prop
  alternative : D → D → Prop
  status : D → Status → Prop

/-- The object property restrictions and two subclass axioms. The
range of alternativeSemanticsTest is not restricted to TestCase by
these axioms. The editorial instruction to supply a test is separate. -/
structure Laws (m : Interpretation D) : Prop where
  functional : Functional m.alternative
  symmetric : ∀ ⦃x y⦄, m.alternative x y → m.alternative y x
  cover : ∀ x s, m.test x → ¬ m.applies x s → ∃ y, m.alternative x y ∧ m.applies y s
  status : Functional m.status

theorem Laws.partner {m : Interpretation D} (h : Laws m) {x y : D} (test : m.test x)
    (edge : m.alternative x y) (s : Semantics) (no : ¬ m.applies x s) :
    m.applies y s := by
  obtain ⟨z,alt,ok⟩ := h.cover x s test no
  exact h.functional alt edge ▸ ok

theorem Laws.same_partner {m : Interpretation D} (h : Laws m) {x : D} (test : m.test x)
    (d : ¬ m.applies x .direct) (r : ¬ m.applies x .rdfBased) :
    ∃ y, m.alternative x y ∧ y ≠ x ∧ m.applies y .direct ∧ m.applies y .rdfBased := by
  obtain ⟨y,alt,ok⟩ := h.cover x .direct test d
  exact ⟨y, alt, fun e => d (e ▸ ok), ok, h.partner test alt _ r⟩

/-- Sets of stated facts. No closed-world assumption on missing facts. -/
structure Assertions (I : Type) where
  test : I → Prop
  positive : I → Semantics → Prop
  negative : I → Semantics → Prop
  link : I → I → Prop
  status : I → Status → Prop

namespace Assertions
variable (a : Assertions I)

def Edge (x y : I) : Prop := a.link x y ∨ a.link y x

theorem reverse {x y : I} (h : a.Edge x y) : a.Edge y x := Or.symm h

/-- §3.2.4 asks for an explicit assertion of either polarity per semantics. -/
def Marked : Prop :=
  ∀ x, a.test x → ∀ s, a.positive x s ↔ ¬ a.negative x s

/-- An actual alternative in the stated collection. A missing
assertion of applicability is insufficient to witness this. -/
def Supplied (x : I) (s : Semantics) : Prop :=
  ∃ y, a.test y ∧ a.Edge x y ∧ a.positive y s ∧ ¬ a.negative y s

def ProvidesAlternatives : Prop :=
  ∀ x, a.test x → ∀ s, a.negative x s → a.Supplied x s

structure Realises (f : I → D) (m : Interpretation D) : Prop where
  laws : Laws m
  test : ∀ ⦃x⦄, a.test x → m.test (f x)
  yes : ∀ ⦃x s⦄, a.positive x s → m.applies (f x) s
  no : ∀ ⦃x s⦄, a.negative x s → ¬ m.applies (f x) s
  link : ∀ ⦃x y⦄, a.link x y → m.alternative (f x) (f y)
  status : ∀ ⦃x s⦄, a.status x s → m.status (f x) s

/-- Conditions on the given denotations, after any name identifications. -/
structure Compatible : Prop where
  signs : ∀ ⦃x s⦄, a.positive x s → ¬ a.negative x s
  functional : Functional a.Edge
  partner : ∀ ⦃x y s⦄, a.test x → a.Edge x y → a.negative x s → ¬ a.negative y s
  status : Functional a.status

theorem necessary {f : I → D} {m : Interpretation D}
    (inj : Function.Injective f) (h : a.Realises f m) : a.Compatible := by
  have edge : ∀ ⦃x y⦄, a.Edge x y → m.alternative (f x) (f y) :=
    fun _ _ e => e.elim (fun l => h.link l) (fun r => h.laws.symmetric (h.link r))
  exact ⟨fun _ _ yes no => h.no no (h.yes yes),
    fun _ _ _ l r => inj (h.laws.functional (edge l) (edge r)),
    fun _ _ _ t e no other => h.no other (h.laws.partner (h.test t) (edge e) _ (h.no no)),
    fun _ _ _ l r => h.laws.status (h.status l) (h.status r)⟩

/-- One possible extra object for each denotation without an edge.
It can serve both existential obligations. All unstated choices are
local to this witness. -/
def extension : Interpretation (I × Bool) where
  test x := x.2 = false ∧ a.test x.1
  applies x s := x.2 = true ∨ ¬ a.negative x.1 s
  status x s := x.2 = false ∧ a.status x.1 s
  alternative x y := match x.2, y.2 with
    | false, false => a.Edge x.1 y.1
    | true, true => False
    | _, _ => x.1 = y.1 ∧ ¬ ∃ z, a.Edge x.1 z

theorem sufficient (c : a.Compatible) :
    a.Realises (fun x => (x,false)) a.extension := by
  refine ⟨⟨?_,?_,?_,fun _ _ _ l r => c.status l.2 r.2⟩, fun _ t => ⟨rfl,t⟩,
    fun _ _ h => Or.inr (c.signs h), ?_, fun _ _ l => Or.inl l,
    fun _ _ h => ⟨rfl,h⟩⟩
  · rintro ⟨x,b⟩ ⟨y,d⟩ ⟨z,e⟩ l r
    cases b <;> cases d <;> cases e <;> simp only [extension] at l r
    · exact congrArg (fun i => (i,false)) (c.functional l r)
    · exact (r.2 ⟨y,l⟩).elim
    · exact (l.2 ⟨z,r⟩).elim
    · exact congrArg (fun i => (i,true)) (l.1.symm.trans r.1)
    · exact congrArg (fun i => (i,false)) (l.1.symm.trans r.1)
  · rintro ⟨x,b⟩ ⟨y,d⟩ l
    cases b <;> cases d <;> simp only [extension] at l ⊢
    · exact a.reverse l
    · exact ⟨l.1.symm, l.1 ▸ l.2⟩
    · exact ⟨l.1.symm, l.1 ▸ l.2⟩
  · rintro ⟨x,b⟩ s ⟨rfl,t⟩ no
    have absent : a.negative x s := Classical.byContradiction (fun h => no (Or.inr h))
    by_cases e : ∃ y, a.Edge x y
    · obtain ⟨y,edge⟩ := e
      exact ⟨(y,false), edge, Or.inr (c.partner t edge absent)⟩
    · exact ⟨(x,true), ⟨rfl,e⟩, Or.inl rfl⟩
  · rintro x s n (h | h)
    · cases h
    · exact h n

theorem compatible_iff : a.Compatible ↔
    ∃ m, a.Realises (fun x => (x,false)) m := by
  constructor
  · exact fun c => ⟨_,a.sufficient c⟩
  · rintro ⟨_,h⟩
    exact a.necessary (fun _ _ e => congrArg Prod.fst e) h

end Assertions
#print axioms Laws.partner
#print axioms Laws.same_partner
#print axioms Assertions.necessary
#print axioms Assertions.sufficient
#print axioms Assertions.compatible_iff
end L4Factoidal.OWL.Conformance.TestMetadata

/-
The interpretation and graphs in Figure 1, RDF Semantics §§1.4–1.5,
10 February 2004. https://www.w3.org/TR/2004/REC-rdf-mt-20040210/
-/
import L4Factoidal.RDF.Spec2004Simple

namespace L4Factoidal.RDF.Spec2004.SimpleTests
open Graph2004

private def a : WfIri := ⟨"ex:a",rfl⟩
private def b : WfIri := ⟨"ex:b",rfl⟩
private def c : WfIri := ⟨"ex:c",rfl⟩

private def vocab : Vocabulary where
  iri u := u = a ∨ u = b ∨ u = c
  plain x := x = ⟨"whatever",none⟩
  typed x := x = ⟨"whatever",b⟩

/-- Figure 1 allows arbitrary additional literal values. Include a
distinct value for every plain literal, besides the two resources. -/
private inductive Value where
  | one
  | two
  | literal (p : Plain)

private def ir (_ : Value) := True
private def ip (x : Value) := x = .one
private def lv (x : Value) := ∃ p, x = .literal p

private def edge (p x y : Value) : Prop :=
  p = .one ∧ ((x = .one ∧ y = .two) ∨ (x = .two ∧ y = .one))

private def fig : Interp where
  idom := Value
  idomWit := Value.one
  iIri u := if u = c then Value.two else Value.one
  iLit _ := Value.one
  iTt _ _ _ := Value.one
  iext := edge

private def values : Assignment fig where
  plain := Value.literal
  typed _ := Value.two

theorem figure_one : Simple vocab values ir ip lv where
  nonempty := ⟨Value.one,True.intro⟩
  names _ _ := .inl True.intro
  typed _ _ := True.intro
  literal _ _ := True.intro
  plain p _ := ⟨p,rfl⟩
  distinct _ _ _ _ eq := Value.literal.inj eq
  edges _ _ _ e := ⟨e.1,True.intro,True.intro⟩

private def truth := SimpleTruth vocab values ir ip

private theorem name_a : vocab.iri a := .inl rfl
private theorem name_b : vocab.iri b := .inr (.inl rfl)
private theorem name_c : vocab.iri c := .inr (.inr rfl)

private theorem single (t : Statement) (d : Value) (names : vocab.CoversStatement t)
    (holds : ip (fig.iIri t.p) ∧
      edge (fig.iIri t.p) (denotSubject fig (fun _ => d) t.s)
        (values.object (fun _ => d) t.o)) : truth (singleton t) := by
  refine ⟨(Vocabulary.covers_singleton t).mpr names,fun _ => d,fun _ => True.intro,?_⟩
  rintro u (h : u = t)
  exact h.symm ▸ holds

private def ground (s p : WfIri) (o : Object) := truth (singleton ⟨.iri s,p,o⟩)

/-- §1.4, in the order given. The typed literal denotes 2. -/
theorem four_true :
    ground a b (.iri c) ∧
    ground c a (.iri a) ∧
    ground c b (.iri a) ∧
    ground a b (.typed ⟨"whatever",b⟩) := by
  refine ⟨single _ .one ⟨name_a,name_b,name_c⟩ ?_,
    single _ .one ⟨name_c,name_a,name_a⟩ ?_,
    single _ .one ⟨name_c,name_b,name_a⟩ ?_,
    single _ .one ⟨name_a,name_b,rfl⟩ ?_⟩
  · exact ⟨rfl,rfl,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨rfl,rfl,.inr ⟨rfl,rfl⟩⟩
  · exact ⟨rfl,rfl,.inr ⟨rfl,rfl⟩⟩
  · exact ⟨rfl,rfl,.inl ⟨rfl,rfl⟩⟩

/-- The property extension has no pair ending at a plain literal. -/
theorem no_plain (s : Subject) (p : WfIri) (x : Plain) :
    ¬ truth (singleton ⟨s,p,.plain x⟩) := by
  rintro ⟨_,_,_,ok⟩
  rcases (ok _ rfl).2.2 with ⟨_,bad⟩ | ⟨_,bad⟩ <;> cases bad

/-- §1.4, in the order given. The first predicate denotes 2 ∉ IP.
The remaining triples fail the extension condition. -/
theorem four_false :
    ¬ ground a c (.iri b) ∧
    ¬ ground a b (.iri b) ∧
    ¬ ground c a (.iri c) ∧
    ¬ ground a b (.plain ⟨"whatever",none⟩) := by
  refine ⟨?_,?_,?_,no_plain _ _ _⟩
  · rintro ⟨_,_,_,ok⟩
    have bad : Value.two = Value.one := (ok _ rfl).1
    cases bad
  · rintro ⟨_,_,_,ok⟩
    have bad : edge .one .one .one := (ok _ rfl).2
    simp [edge] at bad
  · rintro ⟨_,_,_,ok⟩
    have bad : edge .one .two .two := (ok _ rfl).2
    simp [edge] at bad

private def left (x : BNodeId) : Statement := ⟨.bnode x,a,.iri b⟩
private def right (x : BNodeId) : Statement := ⟨.iri c,b,.bnode x⟩

/-- §1.5. The first triple forces 2 and the second forces 1.
The same blank node cannot have both assignments in one graph. -/
theorem shared (x : BNodeId) :
    truth (singleton (left x)) ∧ truth (singleton (right x)) ∧
    ¬ truth ((singleton (left x)).union (singleton (right x))) := by
  refine ⟨single _ .two ⟨True.intro,name_a,name_b⟩ ⟨rfl,rfl,.inr ⟨rfl,rfl⟩⟩,
    single _ .one ⟨name_c,name_b,True.intro⟩ ⟨rfl,rfl,.inr ⟨rfl,rfl⟩⟩,?_⟩
  rintro ⟨_,assign,_,ok⟩
  have fst : edge .one (assign x) .one := (ok (left x) (.inl rfl)).2
  have snd : edge .one .two (assign x) := (ok (right x) (.inr rfl)).2
  simp [edge] at fst snd
  cases (show Value.two = Value.one from fst.symm.trans snd)

/-- A distinct second blank node can receive the other required value. -/
theorem separate (x y : BNodeId) (ne : y ≠ x) :
    truth ((singleton (left x)).union (singleton (right y))) := by
  refine ⟨Vocabulary.covers_union.mpr ⟨(shared x).1.1,(shared y).2.1.1⟩,
    fun n => if n = x then Value.two else Value.one,fun _ => True.intro,?_⟩
  intro t ht
  rcases ht with (eq : t = left x) | (eq : t = right y)
  · subst t
    exact ⟨rfl,rfl,.inr ⟨if_pos rfl,rfl⟩⟩
  · subst t
    exact ⟨rfl,rfl,.inr ⟨rfl,if_neg ne⟩⟩

/-- §2. Satisfaction of each graph in a collection does not in
general imply that the union sharing its blank label is true. -/
theorem not_entails_union (σ : Syntax) (ua : σ.Reference a) (ub : σ.Reference b)
    (uc : σ.Reference c) (x : BNodeId) :
    ¬ SimpleEntails σ (fun g => g = singleton (left x) ∨ g = singleton (right x))
      ((singleton (left x)).union (singleton (right x))) := by
  have valid : vocab.Valid σ := by
    refine ⟨?_,?_,?_⟩
    · intro u hu
      rcases hu with h | h | h
      · exact h.symm ▸ ua
      · exact h.symm ▸ ub
      · exact h.symm ▸ uc
    · intro p hp
      have eq : p = ⟨"whatever",none⟩ := hp
      subst p
      intro tag h
      cases h
    · intro t ht
      have eq : t = ⟨"whatever",b⟩ := ht
      subst t
      exact ub
  intro entails
  obtain ⟨lhs,rhs,bad⟩ := shared x
  apply bad
  apply entails vocab fig values ir ip lv valid figure_one
  rintro _ (rfl | rfl)
  · exact lhs
  · exact rhs

/-! ## A second interpretation with disjoint IP and IR -/

private def pair : Vocabulary where
  iri u := u = a ∨ u = b
  plain _ := False
  typed _ := False

private def split : Interp where
  idom := Bool
  idomWit := false
  iIri u := u == b
  iLit _ := false
  iTt _ _ _ := false
  iext p x y := p = true ∧ x = false ∧ y = false

private def alt : Assignment split where
  plain _ := false
  typed _ := false

private def resource (x : Bool) := x = false
private def property (x : Bool) := x = true

/-- §1.3. The predicate denotes a property outside IR. It can
participate in a true triple, although it cannot be an endpoint. -/
theorem property_outside :
    Simple pair alt resource property (fun _ => False) ∧
    property (split.iIri b) ∧ ¬ resource (split.iIri b) ∧
    SimpleTruth pair alt resource property (singleton ⟨.iri a,b,.iri a⟩) ∧
    ¬ SimpleTruth pair alt resource property (singleton ⟨.iri b,b,.iri a⟩) := by
  refine ⟨⟨⟨false,rfl⟩,?_,fun _ h => h.elim,fun _ h => h.elim,fun _ h => h.elim,
    fun _ _ h => h.elim,fun _ _ _ e => e⟩,rfl,?_,?_,?_⟩
  · intro u hu
    rcases hu with (h : u = a) | (h : u = b)
    · subst u
      exact Or.inl rfl
    · subst u
      exact Or.inr rfl
  · intro h
    cases (show true = false from h)
  · refine ⟨(Vocabulary.covers_singleton _).mpr ⟨.inl rfl,.inr rfl,.inl rfl⟩,
      fun _ => false,fun _ => rfl,?_⟩
    rintro t (eq : t = ⟨.iri a,b,.iri a⟩)
    subst t
    exact ⟨rfl,rfl,rfl,rfl⟩
  · rintro ⟨_,_,_,ok⟩
    cases (show true = false from (ok _ rfl).2.2.1)

#print axioms property_outside
#print axioms not_entails_union
#print axioms figure_one
#print axioms four_true
#print axioms four_false
#print axioms shared
#print axioms separate

end L4Factoidal.RDF.Spec2004.SimpleTests

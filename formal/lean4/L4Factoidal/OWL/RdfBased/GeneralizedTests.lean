/-
Controls for OWL 2 RDF-Based Semantics §2.1. The Boolean reduct tests
the truth clause in isolation. It makes no claim to satisfy the OWL
tables or the standard datatype requirements.
-/
import L4Factoidal.OWL.RdfBased.Generalized

namespace L4Factoidal.OWL.RdfBased.Generalized.Tests
open L4Factoidal.RDF
open Spec2004 (Assignment Vocabulary Object)

private def toy : RDF.Interp where
  idom := Bool
  idomWit := false
  iIri _ := true
  iLit _ := false
  iTt _ _ _ := false
  iext p x y := p = false ∨ x = y

private def values : Assignment toy where
  plain _ := false
  typed _ := true

private def names : Vocabulary where
  iri _ := False
  plain _ := True
  typed _ := True

private def word := Object.plain ⟨"word",none⟩
private def aliasName : WfIri := ⟨"urn:alias",rfl⟩
private def key := Object.typed ⟨"key",aliasName⟩
private def literal : Statement := ⟨word,key,word⟩
private def left : Statement := ⟨word,.bnode "x",word⟩
private def right : Statement := ⟨.bnode "x",key,word⟩

-- Exactly true belongs to IP. At this predicate the endpoints
-- must have equal denotations.
private theorem holds_iff (a : BnodeAssignment toy.idom) (t : Statement) :
    Holds values a t ↔
      values.object a t.p = true ∧ values.object a t.s = values.object a t.o := by
  change ((true = false ∨ values.object a t.p = true) ∧
    (values.object a t.p = false ∨ values.object a t.s = values.object a t.o)) ↔ _
  simp only [Bool.true_eq_false, false_or]
  apply and_congr_right
  intro hp
  simp [hp]

-- Literal subjects and predicates are permitted. Mentioning a datatype
-- only inside a literal does not put its IRI in the graph vocabulary.
example : TrueIn names values (· = literal) := by
  refine ⟨?_,fun _ => false,?_⟩
  · rintro _ rfl
    exact ⟨True.intro,True.intro,True.intro⟩
  · rintro _ rfl
    exact (holds_iff _ _).mpr ⟨rfl,rfl⟩

example : ¬ (vocabulary (· = literal)).iri aliasName := by
  rintro ⟨_,rfl,h⟩
  simp [literal,word,key] at h

example : ¬ Covers {names with typed := fun _ => False} (· = literal) :=
  fun cover => (cover _ rfl).2.1

example : ¬ ∃ g, liftGraph g literal := by
  rintro ⟨g,t,_,eq⟩
  have bad : Object.iri t.p = key := congrArg Statement.p eq
  contradiction

-- The extension alone cannot license a predicate outside IP.
example (a : BnodeAssignment toy.idom) :
    toy.iext (values.object a word) (values.object a key) (values.object a word) ∧
    ¬ Holds values a ⟨key,word,word⟩ :=
  ⟨Or.inl rfl,fun h => Bool.false_ne_true ((holds_iff a _).mp h).1⟩

-- Separate graphs can choose different values for the same blank
-- node label. In a union the predicate and subject occurrences agree.
example : TrueIn names values (· = left) ∧ TrueIn names values (· = right) := by
  constructor
  · refine ⟨?_,fun _ => true,?_⟩
    · rintro _ rfl
      exact ⟨True.intro,True.intro,True.intro⟩
    · rintro _ rfl
      exact (holds_iff _ _).mpr ⟨rfl,rfl⟩
  · refine ⟨?_,fun _ => false,?_⟩
    · rintro _ rfl
      exact ⟨True.intro,True.intro,True.intro⟩
    · rintro _ rfl
      exact (holds_iff _ _).mpr ⟨rfl,rfl⟩

example : ¬ TrueIn names values (fun t => t = left ∨ t = right) := by
  rintro ⟨_,a,all⟩
  have on : a "x" = true := ((holds_iff a _).mp (all left (.inl rfl))).1
  have off : a "x" = false := ((holds_iff a _).mp (all right (.inr rfl))).2
  exact Bool.false_ne_true (off.symm.trans on)

example : TrueIn names values (· = ⟨.bnode "y",.bnode "x",word⟩) := by
  refine ⟨?_,fun label => label == "x",?_⟩
  · rintro _ rfl
    exact ⟨True.intro,True.intro,True.intro⟩
  · rintro _ rfl
    exact (holds_iff _ _).mpr ⟨rfl,rfl⟩

example {A : Type} (D : Rdf2004.Specification A) (multiple : Bool)
    (gs hs : Spec2004.Collection) (ent : Rdf2004.Entails D multiple gs hs) :
    Entails D multiple (liftCollection gs) (liftCollection hs) :=
  (entails_liftCollection gs hs).mpr ent

example {A : Type} (D : Rdf2004.Specification A) (multiple : Bool)
    (gs : Spec2004.Collection) (sat : Consistent D multiple (liftCollection gs)) :
    Rdf2004.Consistent D multiple gs :=
  (consistent_liftCollection gs).mp sat

end L4Factoidal.OWL.RdfBased.Generalized.Tests

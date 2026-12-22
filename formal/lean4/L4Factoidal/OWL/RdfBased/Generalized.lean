/-
OWL 2 RDF-Based Semantics (2012), §2.1 and Definitions 4.3–4.5.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/
RDF Semantics (2004), §§0.3, 1.4–1.5.
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/

Implementations MAY support generalised graphs. This language choice
is independent of support for owl:onProperties. As in Rdf2004, syntax
standards are external parameters. For §2.1 the reference check must
enforce absolute IRIs with optional fragments under RFC 3987.
-/
import L4Factoidal.OWL.RdfBased.Rdf2004

namespace L4Factoidal.OWL.RdfBased.Generalized
open L4Factoidal.RDF
open Spec2004 (Object Assignment Vocabulary Graph2004)
open Rdf2004 (Specification Interpretation)

/-- Plain and typed literals, IRIs and blank nodes can all occur in
any position. -/
structure Statement where
  s : Object
  p : Object
  o : Object
  deriving DecidableEq, Repr

abbrev Graph := Statement → Prop
abbrev Collection := Graph → Prop

def Occurs (g : Graph) (x : Object) : Prop :=
  ∃ t, g t ∧ (x = t.s ∨ x = t.p ∨ x = t.o)

/-- Blank nodes are outside the vocabulary. An IRI inside a typed
literal is not an occurrence of that IRI as a term. -/
def vocabulary (g : Graph) : Vocabulary where
  iri u := Occurs g (.iri u)
  plain x := Occurs g (.plain x)
  typed x := Occurs g (.typed x)

def Covers (v : Vocabulary) (g : Graph) : Prop :=
  ∀ t, g t → v.CoversObject t.s ∧ v.CoversObject t.p ∧ v.CoversObject t.o

variable {v : Vocabulary} {g : Graph} {i : RDF.Interp} {l : Assignment i}

theorem covers_iff : Covers v g ↔ (vocabulary g).Subset v := by
  constructor
  · intro cover
    have term (x) (mem : Occurs g x) : v.CoversObject x := by
      obtain ⟨t,ht,rfl | rfl | rfl⟩ := mem
      · exact (cover t ht).1
      · exact (cover t ht).2.1
      · exact (cover t ht).2.2
    exact ⟨fun u => term (.iri u),fun x => term (.plain x),fun x => term (.typed x)⟩
  · rintro ⟨iri,plain,typed⟩ t mem
    have term (x) (atT : x = t.s ∨ x = t.p ∨ x = t.o) : v.CoversObject x := by
      cases x with
      | iri u => exact iri u ⟨t,mem,atT⟩
      | bnode => trivial
      | plain x => exact plain x ⟨t,mem,atT⟩
      | typed x => exact typed x ⟨t,mem,atT⟩
    exact ⟨term _ (.inl rfl),term _ (.inr (.inl rfl)),term _ (.inr (.inr rfl))⟩

/-- The same assignment applies in all three positions. Whatever term
occupies the predicate position, its denotation must belong to IP. -/
def Holds (l : Assignment i) (a : BnodeAssignment i.idom) (t : Statement) : Prop :=
  Spec2004.TypeOf i (l.object a t.p) RDFS.rdfProperty ∧
    i.iext (l.object a t.p) (l.object a t.s) (l.object a t.o)

def TrueIn (v : Vocabulary) (l : Assignment i) (g : Graph) : Prop :=
  Covers v g ∧ ∃ a, ∀ t, g t → Holds l a t

variable {A : Type} {D : Specification A} {multiple : Bool}
  {p : Parameters i} {embed : A → i.idom}

def Satisfies (D : Specification A) (multiple : Bool) (v : Vocabulary)
    (l : Assignment i) (p : Parameters i) (embed : A → i.idom) (g : Graph) : Prop :=
  Interpretation D multiple v l p embed ∧ TrueIn v l g

/-- One interpretation for the collection and one blank-node assignment
per graph. This includes the case of an empty collection. -/
def Consistent (D : Specification A) (multiple : Bool) (gs : Collection) : Prop :=
  ∃ v, ∃ i : RDF.Interp, ∃ l : Assignment i, ∃ p embed, Interpretation D multiple v l p embed ∧
    ∀ g, gs g → TrueIn v l g

def Entails (D : Specification A) (multiple : Bool) (gs hs : Collection) : Prop :=
  ∀ v (i : RDF.Interp) (l : Assignment i) p embed, Interpretation D multiple v l p embed →
    (∀ g, gs g → TrueIn v l g) → ∀ h, hs h → TrueIn v l h

theorem Satisfies.valid (sat : Satisfies D multiple v l p embed g) :
    (vocabulary g).Valid D.syntaxRules := by
  obtain ⟨iri,plain,typed⟩ := covers_iff.mp sat.2.1
  have valid := sat.1.syntaxValid
  exact ⟨fun u h => valid.1 u (iri u h),fun x h => valid.2.1 x (plain x h),
    fun x h => valid.2.2 x (typed x h)⟩

/-! ## Ordinary graphs form a sublanguage -/

private def subject : RDF.Subject → Object
  | .iri u => .iri u
  | .bnode b => .bnode b

def liftStatement (t : Spec2004.Statement) : Statement := ⟨subject t.s,.iri t.p,t.o⟩

def liftGraph (g : Graph2004) : Graph := fun t => ∃ u, g u ∧ liftStatement u = t

def liftCollection (gs : Spec2004.Collection) : Collection :=
  fun g => ∃ h, gs h ∧ liftGraph h = g

theorem liftStatement_injective {s t : Spec2004.Statement}
    (eq : liftStatement s = liftStatement t) : s = t := by
  obtain ⟨_ | _,_,_⟩ := s <;> obtain ⟨_ | _,_,_⟩ := t <;>
    simp_all [liftStatement,subject]

theorem liftGraph_mem (g : Graph2004) (t : Spec2004.Statement) :
    liftGraph g (liftStatement t) ↔ g t :=
  ⟨fun ⟨_,mem,eq⟩ => liftStatement_injective eq ▸ mem,fun mem => ⟨t,mem,rfl⟩⟩

theorem covers_liftGraph (g : Graph2004) :
    Covers v (liftGraph g) ↔ v.Covers g := by
  have same (t : Spec2004.Statement) :
      (v.CoversObject (liftStatement t).s ∧ v.CoversObject (liftStatement t).p ∧
       v.CoversObject (liftStatement t).o) ↔ v.CoversStatement t := by
    obtain ⟨_ | _,_,_⟩ := t <;> rfl
  constructor
  · exact fun cover t ht => (same t).mp (cover _ ⟨t,ht,rfl⟩)
  · rintro cover _ ⟨t,ht,rfl⟩
    exact (same t).mpr (cover t ht)

theorem holds_liftStatement (a : BnodeAssignment i.idom) (t : Spec2004.Statement) :
    Holds l a (liftStatement t) ↔ Spec2004.Holds l a t := by
  obtain ⟨_ | _,_,_⟩ := t <;> rfl

theorem trueIn_liftGraph (g : Graph2004) :
    TrueIn v l (liftGraph g) ↔ Spec2004.Satisfies v l g := by
  rw [TrueIn,Spec2004.Satisfies,covers_liftGraph]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨a,all⟩
    exact ⟨a,fun t ht => (holds_liftStatement a t).mp (all _ ⟨t,ht,rfl⟩)⟩
  · rintro ⟨a,all⟩
    refine ⟨a,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact (holds_liftStatement a t).mpr (all t ht)

theorem satisfies_liftGraph (g : Graph2004) :
    Satisfies D multiple v l p embed (liftGraph g) ↔ Rdf2004.Satisfies D multiple v l p embed g :=
  and_congr_right fun _ => trueIn_liftGraph g

theorem trueIn_liftCollection (gs : Spec2004.Collection) :
    (∀ g, liftCollection gs g → TrueIn v l g) ↔
    (∀ h, gs h → Spec2004.Satisfies v l h) := by
  constructor
  · exact fun all h hh => (trueIn_liftGraph h).mp (all _ ⟨h,hh,rfl⟩)
  · rintro all _ ⟨h,hh,rfl⟩
    exact (trueIn_liftGraph h).mpr (all h hh)

theorem consistent_liftCollection (gs : Spec2004.Collection) :
    Consistent D multiple (liftCollection gs) ↔ Rdf2004.Consistent D multiple gs := by
  simp only [Consistent,Rdf2004.Consistent,trueIn_liftCollection]

theorem entails_liftCollection (gs hs : Spec2004.Collection) :
    Entails D multiple (liftCollection gs) (liftCollection hs) ↔ Rdf2004.Entails D multiple gs hs := by
  simp only [Entails,Rdf2004.Entails,trueIn_liftCollection]

#print axioms covers_iff
#print axioms liftGraph_mem
#print axioms trueIn_liftGraph
#print axioms satisfies_liftGraph
#print axioms consistent_liftCollection
#print axioms entails_liftCollection

end L4Factoidal.OWL.RdfBased.Generalized

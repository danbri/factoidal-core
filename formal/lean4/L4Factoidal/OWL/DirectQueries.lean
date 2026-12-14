/-
OWL 2 Direct Semantics §2.5, second edition (11 December 2012).
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/#Inference_Problems

Boolean conjunctive queries. Variables of the two sorts are disjoint
from each other and from the vocabulary. Each variable is bound by
the outer existential quantifier. One valuation must make every atom
true. Conjuncts form a finite set. This is a truth condition. There
is no ordering of solutions, multiplicity or choice of query plan.
-/
import L4Factoidal.OWL.DirectModels

namespace L4Factoidal.OWL.DS
open L4Factoidal.RDF Struct

namespace BCQ

inductive ObjectTerm (n : Nat) where
  | individual (a : Individual)
  | var (i : Fin n)

inductive DataTerm (m : Nat) where
  | literal (l : WfLiteral)
  | var (j : Fin m)

inductive Atom (n m : Nat) where
  | cls (c : WfIri) (s : ObjectTerm n)
  | obj (p : WfIri) (s t : ObjectTerm n)
  | data (p : WfIri) (s : ObjectTerm n) (u : DataTerm m)

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D} {n m : Nat}

def ObjectTerm.over (v : Vocabulary D) : ObjectTerm n → Prop
  | .individual i => v.individuals i
  | .var _ => True

def DataTerm.over (v : Vocabulary D) : DataTerm m → Prop
  | .literal l => v.literals l
  | .var _ => True

def Atom.over (v : Vocabulary D) : Atom n m → Prop
  | .cls c s => v.classes c ∧ s.over v
  | .obj p s t => v.objects p ∧ s.over v ∧ t.over v
  | .data p s u => v.data p ∧ s.over v ∧ u.over v

structure Query (n m : Nat) where
  conjuncts : Atom n m → Prop
  finite : ∃ xs : List (Atom n m), ∀ a, conjuncts a ↔ a ∈ xs

def Query.over (v : Vocabulary D) (q : Query n m) : Prop :=
  ∀ a, q.conjuncts a → a.over v

variable (I : Interpretation v Obj Data)

def ObjectTerm.denote (x : Fin n → Obj) : ObjectTerm n → Obj
  | .individual a => I.individual a
  | .var i => x i

def DataTerm.denote (y : Fin m → Data) : DataTerm m → Data
  | .literal l => I.literal l
  | .var j => y j

def Atom.holds (x : Fin n → Obj) (y : Fin m → Data) : Atom n m → Prop
  | .cls c s => I.cls c (s.denote I x)
  | .obj p s t => I.obj p (s.denote I x) (t.denote I x)
  | .data p s u => I.dp p (s.denote I x) (u.denote I y)

def TrueIn (q : Query n m) : Prop :=
  ∃ (x : Fin n → Obj) (y : Fin m → Data), ∀ a, q.conjuncts a → a.holds I x y

/-- Different models can use different witnesses. -/
def Answer (v : Vocabulary D) (O : Ontology) (q : Query n m) : Prop :=
  ∀ (o d : Type) (J : Interpretation v o d), J.Model O → TrueIn J q

theorem weaken {p q : Query n m} (sub : ∀ a, q.conjuncts a → p.conjuncts a)
    (h : TrueIn I p) : TrueIn I q := by
  obtain ⟨x, y, h⟩ := h
  exact ⟨x, y, fun a ha => h a (sub a ha)⟩

theorem answer_of_entails {P Q : Ontology} {q : Query n m} (h : Entails v P Q)
    (a : Answer v Q q) : Answer v P q :=
  fun o d J hp => a o d J (h o d J hp)

def ground (a : Atom 0 0) : Query 0 0 :=
  ⟨fun b => b = a, ⟨[a], by simp⟩⟩

theorem true_ground (a : Atom 0 0) :
    TrueIn I (ground a) ↔ a.holds I Fin.elim0 Fin.elim0 := by
  constructor
  · rintro ⟨x, y, h⟩
    have hx : x = Fin.elim0 := funext fun i => Fin.elim0 i
    have hy : y = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [← hx, ← hy]
    exact h a rfl
  · intro h
    refine ⟨Fin.elim0, Fin.elim0, ?_⟩
    rintro b (rfl : b = a)
    exact h

theorem ground_class (v : Vocabulary D) (O : Ontology) (a c : WfIri) :
    Answer v O (ground (.cls c (.individual (.named a)))) ↔ IsInstance v O a (.cls c) := by
  unfold Answer IsInstance
  simp only [true_ground, Atom.holds, ObjectTerm.denote, Interpretation.individual,
    Interpretation.expr]

#print axioms answer_of_entails
#print axioms ground_class
end BCQ

namespace Context
variable {V : Type} {standard : DatatypeMap V} (C : Context standard)

abbrev Expression := { c : ClassExpr // Scope.expr C.vocab c }
abbrev IndividualName := { i : WfIri // C.vocab.individuals (.named i) }
abbrev Query (n m : Nat) := { q : BCQ.Query n m // q.over C.vocab }

def Equivalent (P Q : C.Theory) : Prop := DS.Equivalent C.vocab P.val Q.val
def Equisatisfiable (P Q : C.Theory) : Prop := DS.Equisatisfiable C.vocab P.val Q.val
def ClassSatisfiable (O : C.Theory) (c : C.Expression) : Prop :=
  DS.ClassSatisfiable C.vocab O.val c.val
def Subsumed (O : C.Theory) (c d : C.Expression) : Prop :=
  DS.Subsumed C.vocab O.val c.val d.val
def IsInstance (O : C.Theory) (i : C.IndividualName) (c : C.Expression) : Prop :=
  DS.IsInstance C.vocab O.val i.val c.val
def Answer {n m : Nat} (O : C.Theory) (q : C.Query n m) : Prop :=
  BCQ.Answer C.vocab O.val q.val

end Context
end L4Factoidal.OWL.DS

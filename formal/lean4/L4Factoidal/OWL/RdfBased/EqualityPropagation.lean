/-
OWL 2 RDF-Based Semantics (2012), Definition 4.5, Tables 5.9 and 5.13.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Equality of subject denotations transports an edge while preserving
the exact RDF 2004 object. The object may be a plain literal, a typed
literal, a name or a blank node. No datatype conversion is involved.
-/
import L4Factoidal.OWL.RdfBased.Rdf2004

namespace L4Factoidal.OWL.RdfBased.EqualityPropagation
open L4Factoidal.RDF Spec2004 RL

/-- A subject in object position, preserving its blank node identity. -/
def resource : Subject → Object
  | .iri u => .iri u
  | .bnode b => .bnode b

/-- Sufficient premises for equality at a common blank node assignment.
The property in either cardinality condition can be any IRI. -/
inductive Equated (g : Graph2004) (x y : Subject) : Prop
  | same (edge : g ⟨x,owlSameAs,resource y⟩)
  | functional {q : WfIri} {s : Subject}
      (decl : g ⟨.iri q,rdfType,.iri owlFunctionalProperty⟩)
      (left : g ⟨s,q,resource x⟩) (right : g ⟨s,q,resource y⟩)
  | inverse {q : WfIri} {o : Object}
      (decl : g ⟨.iri q,rdfType,.iri owlInverseFunctionalProperty⟩)
      (left : g ⟨x,q,o⟩) (right : g ⟨y,q,o⟩)

variable {g h : Graph2004} {v : Vocabulary} {x y : Subject} {i : RDF.Interp}
  {p : Parameters i} {l : Assignment i} {a : BnodeAssignment i.idom}

private theorem covered (v : Vocabulary) (s : Subject) :
    v.CoversObject (resource s) ↔ v.CoversSubject s := by cases s <;> exact Iff.rfl

private theorem denotation (l : Assignment i) (a : BnodeAssignment i.idom) (s : Subject) :
    l.object a (resource s) = denotSubject i a s := by cases s <;> rfl

/-- Coverage follows from the occurrences of the second subject.
Denotational equality alone would not establish coverage of a name. -/
theorem Equated.covers (eq : Equated g x y) (cover : v.Covers g) :
    v.CoversSubject y := by
  cases eq with
  | same edge => exact (covered v y).mp (cover _ edge).2.2
  | functional _ _ right => exact (covered v y).mp (cover _ right).2.2
  | inverse _ _ right => exact (cover _ right).1

/-- The same assignment must witness both sides of the functional
or inverse-functional condition, even at an unnamed resource. -/
theorem Equated.denotes (eq : Equated g x y) (tables : SemanticTables i p)
    (holds : ∀ t, g t → Holds l a t) : denotSubject i a x = denotSubject i a y := by
  cases eq with
  | same edge =>
    rw [← denotation l a y]
    exact (tables.relations.sameAs _ _).mp (holds _ edge).2
  | @functional q s decl left right =>
    rw [← denotation l a x,← denotation l a y]
    exact ((tables.properties.functional (i.iIri q)).mp (holds _ decl).2).2
      (denotSubject i a s) _ _ (holds _ left).2 (holds _ right).2
  | @inverse q o decl left right =>
    exact ((tables.properties.inverseFunctional (i.iIri q)).mp (holds _ decl).2).2
      _ _ (l.object a o) (holds _ left).2 (holds _ right).2

/-- Every conclusion statement is copied or obtained by changing its
subject. One premise assignment supplies all conclusion witnesses. -/
def Propagates (g h : Graph2004) : Prop :=
  ∀ t, h t → g t ∨ ∃ x, g ⟨x,t.p,t.o⟩ ∧ Equated g x t.s

theorem Propagates.satisfies (rule : Propagates g h) (tables : SemanticTables i p)
    (sat : Spec2004.Satisfies v l g) : Spec2004.Satisfies v l h := by
  obtain ⟨cover,a,holds⟩ := sat
  refine ⟨?_,a,?_⟩
  · intro t ht
    rcases rule _ ht with mem | ⟨x,mem,eq⟩
    · exact cover _ mem
    · exact ⟨eq.covers cover,(cover _ mem).2⟩
  · intro t ht
    rcases rule _ ht with mem | ⟨x,mem,eq⟩
    · exact holds _ mem
    · refine ⟨(holds _ mem).1,?_⟩
      rw [← eq.denotes tables holds]
      exact (holds _ mem).2

/-- The entailment holds for every OWL 2 datatype map and tuple mode.
It does not require an assumption that the source graph is consistent. -/
theorem Propagates.entails (rule : Propagates g h) {A : Type}
    (D : Rdf2004.Specification A) (multiple : Bool) :
    Rdf2004.Entails D multiple (· = g) (· = h) := by
  rintro v i l p e model sat _ rfl
  exact rule.satisfies model.tables (sat _ rfl)

#print axioms Equated.covers
#print axioms Equated.denotes
#print axioms Propagates.satisfies
#print axioms Propagates.entails
end L4Factoidal.OWL.RdfBased.EqualityPropagation

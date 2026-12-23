/-
OWL 2 Conformance (2012), §§3.1.2.3–4 and 4.
https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/
OWL 2 RDF-Based Semantics §§4–5 and Tables 5.2 and 5.8.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Use one datatype map and tuple option throughout. The arguments are
collections of graphs, with a separate blank node assignment per graph.
-/
import L4Factoidal.OWL.RdfBased.TestInputs
import L4Factoidal.OWL.ConsistencyResponses

namespace L4Factoidal.OWL.RdfBased.Rdf2004
open L4Factoidal.RDF Spec2004 RL Conformance

/-- The RDF triple for SubClassOf(owl:Thing owl:Nothing) in §4. -/
def inconsistentTarget : Graph2004 :=
  Graph2004.singleton ⟨.iri owlThing,rdfsSubClassOf,.iri owlNothing⟩

variable {A : Type} {D : Specification A} {multiple : Bool}
  {gs hs target : Collection}

/-- A single witness from the nonempty resource domain suffices.
No lexical or cardinality assumption on the datatypes is needed. -/
theorem target_inconsistent (D : Specification A) (multiple : Bool) :
    ¬ Consistent D multiple (· = inconsistentTarget) := by
  intro sat
  obtain ⟨v,i,l,p,e,sem,_,_,holds⟩ := consistent_singleton.mp sat
  have incl := ((sem.tables.relations.subClassOf _ _).mp (holds _ rfl).2).2.2
  exact sem.tables.vocabulary.classes.nothing.2 _
    (incl _ (sem.tables.vocabulary.classes.thing.2 i.idomWit))

theorem entails_inconsistent_iff (bad : ¬ Consistent D multiple target) :
    Entails D multiple gs target ↔ ¬ Consistent D multiple gs :=
  ⟨fun ent sat => bad (ent.preserves sat),
   fun no v i l p e sem sat => (no ⟨v,i,l,p,e,sem,sat⟩).elim⟩

theorem reduced_expected_iff {t : Task} (kind : t.isEntailment = false)
    (bad : ¬ Consistent D multiple target) :
    ValidReading D multiple t gs hs ↔
      Answer.meetsMust (Entails D multiple gs target) none (.definite t.asEntailment.expected) :=
  Task.reduction_expected kind (entails_inconsistent_iff bad)

theorem reduced_response_iff {t : Task} (kind : t.isEntailment = false)
    (label : ValidReading D multiple t gs hs) (bad : ¬ Consistent D multiple target)
    (f : Option Failure) (a : Answer) :
    a.meetsMust (Entails D multiple gs target) f ↔
      (f ≠ none → a = .error) ∧ t.asEntailment.meetsMust a :=
  Task.reduction_must kind label (entails_inconsistent_iff bad) f a

/-- The reduction does not create an ordinary negative or positive
test. Both kinds of test require a consistent target. -/
theorem target_invalid (D : Specification A) (multiple : Bool) (gs : Collection) :
    ¬ ValidReading D multiple .positive gs (· = inconsistentTarget) ∧
    ¬ ValidReading D multiple .negative gs (· = inconsistentTarget) :=
  ⟨fun h => target_inconsistent D multiple h.2.1, fun h => target_inconsistent D multiple h.2.1⟩

#print axioms target_inconsistent
#print axioms entails_inconsistent_iff
#print axioms reduced_expected_iff
#print axioms reduced_response_iff
#print axioms target_invalid

end L4Factoidal.OWL.RdfBased.Rdf2004

/-
OWL 2 Direct Semantics §§2.4–2.5 and Conformance §§2.2.1 and 3.1.2
(2012). https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/

Meaning of a Boolean result on an RDF/XML input. The question needs
admissible readings of the required documents even for false. It does
not depend on whether the catalogue label is correct. Entailment and
the extra model obligations for test validity are separate.
-/
import L4Factoidal.OWL.MappingTaskDomain
import L4Factoidal.OWL.DirectTestForms

namespace L4Factoidal.OWL.Mapping.FirstReading
open Conformance Profiles.Identification

variable {I : Purpose → Type} {V : Type} {D : DS.DatatypeMap V}
  {r : FirstReading} {v : DS.Vocabulary D} {t : Task}
  {docs : ∀ role, RdfInput (I role)} {O P : Purpose → DS.Ontology} {b c : Bool}

/-- Both entailment labels ask whether the conclusion follows. Both
single-document labels ask whether there is a model. -/
def Truth (v : DS.Vocabulary D) (t : Task) (O : Purpose → DS.Ontology) : Prop :=
  if t.isEntailment then DS.Entails v (O .premise) (O (t.goal.getD .premise))
  else DS.Satisfiable v (O .premise)

/-- The answer holds for some admissible selection of readings. -/
def Answers (r : FirstReading) (v : DS.Vocabulary D) (t : Task)
    (docs : ∀ role, RdfInput (I role)) (b : Bool) : Prop :=
  ∃ O, r.Question v t docs O ∧ (b = true ↔ Truth v t O)

/-- Exclusion.
Says: A syntax or population obstruction excludes either Boolean.
Does not say: All inadmissible inputs have a population obstruction. -/
theorem TaskBlocked.no_answer (bad : r.TaskBlocked t docs) (v : DS.Vocabulary D) (b : Bool) :
    ¬ r.Answers v t docs b :=
  fun ⟨O,h,_⟩ => bad.no_inputs v ⟨O,h⟩

/-- Invariance.
Says: Population agreement on the required documents preserves the
entire set of possible answers.
Does not say: Two successful mappings necessarily agree. -/
theorem answers_iff (same : ∀ role, t.uses role → r.Agrees (docs role)) :
    r.Answers v t docs b ↔ Answers .iriOrBlank v t docs b :=
  exists_congr fun _ => and_congr
    (forall_congr' fun role => forall_congr' fun used => dlInput_iff (same role used)) Iff.rfl

/-- Invariance.
Says: Equivalence of the required theories preserves the question's
truth value in the given vocabulary.
Does not say: Equivalent theories are interchangeable as syntax. -/
theorem truth_equivalent (same : ∀ role, t.uses role → DS.Equivalent v (O role) (P role)) :
    Truth v t O ↔ Truth v t P := by
  have hp := same .premise (.inl rfl)
  have hq := same (t.goal.getD .premise) (by cases t <;> simp [Task.uses,Task.goal])
  unfold Truth
  split
  · exact Task.entails_equivalent v hp hq
  · exact DS.equivalent_equisatisfiable v hp

/-- Uniqueness.
Says: Logical equivalence between admissible readings on each required
role suffices to make the Boolean answer unique.
Does not say: A reading or a procedure for finding one exists. -/
theorem Answers.unique (left : r.Answers v t docs b) (right : r.Answers v t docs c)
    (agree : ∀ A B, r.Question v t docs A → r.Question v t docs B →
      ∀ role, t.uses role → DS.Equivalent v (A role) (B role)) : b = c := by
  obtain ⟨A,qa,ba⟩ := left
  obtain ⟨B,qb,cb⟩ := right
  have eq := ba.trans ((truth_equivalent (agree A B qa qb)).trans cb.symm)
  exact Bool.eq_iff_iff.mpr eq

/-- Compatibility.
Says: A valid test label predicts the Boolean answer on that selection.
Does not say: A correct Boolean alone proves validity of the label. -/
theorem DLTask.expected_answer (valid : r.DLTask v t docs O) :
    r.Answers v t docs t.expected := by
  refine ⟨O,valid.1,?_⟩
  have h := valid.2
  cases t <;> simp [Truth,Task.ValidReading,Task.valid,Task.isEntailment,Task.expected] at h ⊢
  · exact h.2.2
  · exact h.2.2
  · exact h
  · exact h

#print axioms TaskBlocked.no_answer
#print axioms answers_iff
#print axioms truth_equivalent
#print axioms Answers.unique
#print axioms DLTask.expected_answer
end L4Factoidal.OWL.Mapping.FirstReading

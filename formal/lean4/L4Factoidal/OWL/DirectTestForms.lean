/-
OWL 2 Conformance §§3.1.2 and 3.2.1–3, second edition (2012).
https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/

Semantic validity for one selection of readings in every normative
form. The relation from documents to ontologies is a parameter. It
can include the chosen syntactic requirements and import resolution.
No uniqueness of parsing, or even existence of a reading, is assumed.
This is a property of test inputs. The interfaces a particular tool
must provide are specified separately in §2.
-/
import L4Factoidal.OWL.DirectTestInputs

namespace L4Factoidal.OWL.Conformance.Task
open Profiles.Identification

abbrev Readings := Profiles.Identification.Syntax → Purpose → DS.Ontology

variable {Id : Type} (t : Task) (test : Test Id)
  (denotes : Input Id → DS.Ontology → Prop) (chosen : Readings)

/-- Each required role comes from a supplied document of that very
form. Different roles need not share a retrieval environment. -/
def Selects : Prop :=
  (∃ form, test.normative form) ∧
  ∀ form, test.normative form → ∀ role, t.uses role →
    ∃ d, test.supplied d ∧ d.form.kind = form ∧ d.purpose = role ∧
      denotes d (chosen form role)

/-- Coverage.
Says: Every selection supplies all documents required by the task.
Does not say: A supplied document necessarily has a reading. -/
theorem Selects.supplied (h : t.Selects test denotes chosen) : t.Supplied test := by
  refine ⟨h.1,fun form norm role used => ?_⟩
  obtain ⟨d,provided,syntaxEq,purpose,_⟩ := h.2 form norm role used
  exact ⟨d,provided,syntaxEq,purpose⟩

/-- Coverage.
Says: A missing reading for any required role of a normative form
prevents a selection, even when the role exists in another form.
Does not say: A failed parser establishes absence of a reading. -/
theorem no_selection {form : Profiles.Identification.Syntax} {role : Purpose}
    (norm : test.normative form) (used : t.uses role)
    (missing : ∀ d, test.supplied d → d.form.kind = form → d.purpose = role →
      ∀ theory, ¬ denotes d theory) : ¬ t.Selects test denotes chosen := by
  intro h
  obtain ⟨d,provided,syntaxEq,purpose,ok⟩ := h.2 form norm role used
  exact missing d provided syntaxEq purpose _ ok

variable {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D)

/-- Direct Semantics §2.5.
Says: Replacing either side by a logically equivalent theory preserves
entailment in a fixed vocabulary.
Does not say: The replacement preserves structural equivalence. -/
theorem entails_equivalent {p q p' q' : DS.Ontology}
    (hp : DS.Equivalent v p p') (hq : DS.Equivalent v q q') :
    DS.Entails v p q ↔ DS.Entails v p' q' :=
  ⟨fun e => DS.entails_trans v hp.2 (DS.entails_trans v e hq.1),
   fun e => DS.entails_trans v hp.1 (DS.entails_trans v e hq.2)⟩

/-- Invariance.
Says: Logical equivalence on just the roles used by a task preserves
its validity, including both consistency conditions on entailments.
Does not say: Agreement on the test outcome entails equivalence. -/
theorem validReading_equivalent {a b : Purpose → DS.Ontology}
    (same : ∀ r, t.uses r → DS.Equivalent v (a r) (b r)) :
    ValidReading v t a ↔ ValidReading v t b := by
  have prem := same .premise (.inl rfl)
  have goal := same (t.goal.getD .premise) (by cases t <;> simp [uses,Task.goal])
  have sp := DS.equivalent_equisatisfiable v prem
  have sq := DS.equivalent_equisatisfiable v goal
  unfold DS.Equisatisfiable at sp sq
  simp only [ValidReading, sp, sq, entails_equivalent v prem goal]

/-- The label holds on this selection. Extra documents in other forms
and extra roles on this case do not impose further semantic tests. -/
def ValidSelection : Prop :=
  t.Selects test denotes chosen ∧
  ∀ form, test.normative form → ValidReading v t (chosen form)

/-- Reduction.
Says: With full coverage and equivalent readings in all required
roles, one normative form suffices to establish the semantic claim.
Does not say: Matching serialisations can be presumed equivalent. -/
theorem validSelection_iff {first : Profiles.Identification.Syntax}
    (selection : t.Selects test denotes chosen) (norm : test.normative first)
    (same : ∀ form, test.normative form → ∀ role, t.uses role →
      DS.Equivalent v (chosen first role) (chosen form role)) :
    ValidSelection t test denotes chosen v ↔ ValidReading v t (chosen first) :=
  ⟨fun h => h.2 first norm,fun h => ⟨selection,fun form n =>
    (validReading_equivalent t v (same form n)).mp h⟩⟩

/-- Separation.
Says: Opposite semantic verdicts on two readings force a difference in
at least one required theory, at the same vocabulary and map.
Does not say: A syntactic failure gives a semantic verdict. -/
theorem different_readings {a b : Purpose → DS.Ontology}
    (yes : ValidReading v t a) (no : ¬ ValidReading v t b) :
    ∃ role, t.uses role ∧ ¬ DS.Equivalent v (a role) (b role) := by
  apply Classical.byContradiction
  intro absent
  apply no
  refine (validReading_equivalent t v ?_).mp yes
  exact fun role used => Classical.byContradiction fun ne => absent ⟨role,used,ne⟩

#print axioms Selects.supplied
#print axioms no_selection
#print axioms entails_equivalent
#print axioms validReading_equivalent
#print axioms validSelection_iff
#print axioms different_readings
end L4Factoidal.OWL.Conformance.Task

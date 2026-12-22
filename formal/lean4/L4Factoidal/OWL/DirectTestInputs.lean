/-
OWL 2 Conformance (2012), §§3.1.2, 3.2.1–3.2.3.
https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/

The same test case can carry several reasoning tasks. Each task uses
the premise of the selected form. Its type fixes which other document,
if any, belongs to the semantic question. No score or reader enters here.
-/
import L4Factoidal.OWL.ConformanceSpec
import L4Factoidal.OWL.ProfileIdentification
import L4Factoidal.OWL.DirectProjection

namespace L4Factoidal.OWL.Conformance.Task
open Profiles.Identification

def goal : Task → Option Purpose
  | .positive => some .conclusion
  | .negative => some .nonConclusion
  | .consistency | .inconsistency => none

def uses (t : Task) (role : Purpose) : Prop :=
  role = .premise ∨ t.goal = some role

theorem goal_iff (t : Task) : t.goal.isSome = t.isEntailment := by
  cases t <;> rfl

/-- §3.2.3. A redundant form may supply extra documents. It cannot
fill a gap in a form declared normative for the test. -/
def Supplied {Id : Type} (t : Task) (test : Test Id) : Prop :=
  (∃ form, test.normative form) ∧
  ∀ form, test.normative form → ∀ role, t.uses role →
    ∃ d, test.supplied d ∧ d.form.kind = form ∧ d.purpose = role

theorem required {Id : Type} {t : Task} {test : Test Id} (all : t.Supplied test)
    {form : Syntax} (hf : test.normative form) {role : Purpose} (hr : t.uses role) :
    ∃ d, test.Required d ∧ d.form.kind = form ∧ d.purpose = role := by
  obtain ⟨d, hd, eq, purpose⟩ := all.2 form hf role hr
  exact ⟨d, ⟨hd, eq.symm ▸ hf⟩, eq, purpose⟩

theorem supplied_applicable {Id : Type} {t : Task} {test : Test Id}
    (all : t.Supplied test) : test.Applicable := by
  obtain ⟨s, hs⟩ := all.1
  obtain ⟨d, hd, _⟩ := required all hs (role := .premise) (.inl rfl)
  exact ⟨d, hd⟩

variable {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D)

/-- Meaning of the test label after successful parsing and import
resolution. Only the roles belonging to this task are observed. -/
def ValidReading (t : Task) (input : Purpose → DS.Ontology) : Prop :=
  let p := input .premise
  let q := input (t.goal.getD .premise)
  t.valid (DS.Satisfiable v p) (DS.Satisfiable v q) (DS.Entails v p q)

/-- Agreement on just the required axiom sets preserves validity of
the original task, including both consistency conditions on entailments. -/
theorem validReading_congr (t : Task) {a b : Purpose → DS.Ontology}
    (h : ∀ r, t.uses r → DS.logicalIds (a r) = DS.logicalIds (b r)) :
    ValidReading v t a ↔ ValidReading v t b := by
  have prem := h .premise (.inl rfl)
  have used : t.uses (t.goal.getD .premise) := by
    cases t <;> simp [uses, goal]
  have other := h _ used
  have sp := DS.equivalent_equisatisfiable v (DS.equivalent_of_logicalIds v prem)
  have sq := DS.equivalent_equisatisfiable v (DS.equivalent_of_logicalIds v other)
  unfold DS.Equisatisfiable at sp sq
  simp only [ValidReading, sp, sq, DS.entails_of_logicalIds v prem other]

/-- Direct Semantics §2.5. The same interpretation is a model of the
conclusion, possibly with a different assignment to anonymous individuals. -/
theorem satisfiable_of_entails {p q : DS.Ontology}
    (hp : DS.Satisfiable v p) (h : DS.Entails v p q) : DS.Satisfiable v q := by
  obtain ⟨o, d, I, m⟩ := hp
  exact ⟨o, d, I, h o d I m⟩

theorem satisfiable_of_nonentailment {p q : DS.Ontology}
    (h : ¬ DS.Entails v p q) : DS.Satisfiable v p := by
  apply Classical.byContradiction
  exact fun hp => h fun o d I m => (hp ⟨o, d, I, m⟩).elim

/-- §3.1.2.1. Validity excludes vacuous entailment by an inconsistent
premise. A premise model then supplies the required conclusion model. -/
theorem positive_iff (input : Purpose → DS.Ontology) :
    ValidReading v .positive input ↔ DS.Satisfiable v (input .premise) ∧
      DS.Entails v (input .premise) (input .conclusion) := by
  constructor
  · exact fun h => ⟨h.1, h.2.2⟩
  · exact fun ⟨hp, h⟩ => ⟨hp, satisfiable_of_entails v hp h, h⟩

/-- §3.1.2.2. A countermodel supplies the premise model. The non-conclusion
still needs its own model in the same vocabulary and datatype map. -/
theorem negative_iff (input : Purpose → DS.Ontology) :
    ValidReading v .negative input ↔ DS.Satisfiable v (input .nonConclusion) ∧
      ¬ DS.Entails v (input .premise) (input .nonConclusion) := by
  constructor
  · exact fun h => h.2
  · exact fun ⟨hq, h⟩ => ⟨satisfiable_of_nonentailment v h, hq, h⟩

#print axioms positive_iff
#print axioms negative_iff

#print axioms goal_iff
#print axioms supplied_applicable
#print axioms validReading_congr
end L4Factoidal.OWL.Conformance.Task

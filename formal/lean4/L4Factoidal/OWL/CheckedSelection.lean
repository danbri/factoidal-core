/-
Connecting the partial Direct checker to OWL 2 Conformance §§3.1.2
and 3.2.3. Selection of the roles is separate from the checker.
In particular there is no default theory for an unavailable document.
-/
import L4Factoidal.OWL.DirectTestForms
import L4Factoidal.OWL.CheckedReading

namespace L4Factoidal.OWL.CheckedStructure.Config
open Conformance Profiles.Identification RdfBased.JointDatatypes

/-- Absent query and absent target are distinct. A missing role
gives no semantic judgement, even if another form has that role. -/
def ask (cfg : Config) (p : Option Source) (goal : Option (Option Source)) : Review :=
  match p,goal with
  | some x,none => cfg.review x none
  | some x,some (some y) => cfg.review x (some y)
  | _,_ => {}

/-- Use this reading alone. The outer option on the goal records
whether there is a second document to check. -/
def reading (cfg : Config) (t : Conformance.Task) (get : Purpose → Option Source) : Review :=
  cfg.ask (get .premise) (t.goal.map get)

variable {cfg : Config} {o : Options} {t : Conformance.Task} {b : Bool}

/-- Soundness.
Says: A definite judgement settles validity of the selected label on
a single reading, even if the source function is partial on other roles.
Does not say: The chosen reading is the only one. -/
theorem reading_sound (law : cfg.policy.Allows o) {get : Purpose → Option Source}
    {input : Purpose → DS.Ontology}
    (rep : ∀ role, t.uses role → ∀ s, get role = some s → s.theory = input role)
    (hit : (cfg.reading t get).judge t = some b) :
    Conformance.Task.ValidReading (JointScope.vocab o) t input ↔ b = true := by
  unfold reading at hit
  cases hp : get .premise with
  | none => simp [hp,ask,Review.judge] at hit
  | some p =>
    have prem := rep .premise (.inl rfl) _ hp
    rw [hp] at hit
    cases hg : t.goal with
    | none =>
      rw [hg] at hit
      exact consistency_judgement law input prem t (by rw [← t.goal_iff,hg]; rfl) hit
    | some role =>
      rw [hg,Option.map_some] at hit
      cases hq : get role with
      | none => simp [hq,ask,Review.judge] at hit
      | some q =>
        rw [hq] at hit
        have goal := rep role (.inr hg) _ hq
        apply entailment_judgement law input prem t (by rw [← t.goal_iff,hg]; rfl)
          (q := q) _ hit
        simpa only [hg,Option.getD_some] using goal

/-- Composition.
Says: On a supplied selection of readings, confirmed judgements for
every normative form establish the label on that selection.
Does not say: The checker can choose a different form to fill a gap. -/
theorem all_forms {Id : Type} {test : Test Id} {denotes : Input Id → DS.Ontology → Prop}
    {chosen : Conformance.Task.Readings}
    {get : Profiles.Identification.Syntax → Purpose → Option Source}
    (law : cfg.policy.Allows o) (selected : t.Selects test denotes chosen)
    (rep : ∀ form, test.normative form → ∀ role, t.uses role →
      ∀ s, get form role = some s → s.theory = chosen form role)
    (hits : ∀ form, test.normative form → (cfg.reading t (get form)).judge t = some true) :
    t.ValidSelection test denotes chosen (JointScope.vocab o) :=
  ⟨selected,fun form norm => (reading_sound law (rep form norm) (hits form norm)).mpr rfl⟩

/-- Separation.
Says: Opposite definite judgements about a task on two readings imply
inequivalence for some required input, even with different search limits.
Does not say: Unknown on one reading is evidence of inequivalence. -/
theorem disagreement {other : Config} (law : cfg.policy.Allows o)
    (law' : other.policy.Allows o) {a b : Purpose → DS.Ontology}
    {left right : Purpose → Option Source}
    (l : ∀ role, t.uses role → ∀ s, left role = some s → s.theory = a role)
    (r : ∀ role, t.uses role → ∀ s, right role = some s → s.theory = b role)
    (yes : (cfg.reading t left).judge t = some true)
    (no : (other.reading t right).judge t = some false) :
    ∃ role, t.uses role ∧ ¬ DS.Equivalent (JointScope.vocab o) (a role) (b role) :=
  t.different_readings _ ((reading_sound law l yes).mpr rfl)
    (fun ok => Bool.false_ne_true ((reading_sound law' r no).mp ok))

#print axioms reading_sound
#print axioms all_forms
#print axioms disagreement
end L4Factoidal.OWL.CheckedStructure.Config

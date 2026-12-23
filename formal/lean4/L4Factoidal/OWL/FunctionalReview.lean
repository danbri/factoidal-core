/-
OWL 2 Direct DL, 2012. An optional XML law strengthens the Functional
Syntax input diagnostics. A separate name policy determines whether
coherent repetition is tolerated. Neither switch changes the W3C
membership relation or admits an alternative form for a required role.
-/
import L4Factoidal.OWL.FunctionalCheck
import L4Factoidal.OWL.FunctionalXml
import L4Factoidal.OWL.CheckedSource

namespace L4Factoidal.OWL.FunctionalCheck
open FS.Prefix Conformance Conformance.DLDocument Profiles.Identification
open RdfBased.JointDatatypes CheckedStructure

inductive Finding where
  | mandatory (why : Reason)
  | xml
  deriving DecidableEq, Repr

/-- Keep the XML diagnostic visible even when the selected policy
does not supply its prerequisite. Read each document independently. -/
def review (mode : Mode) (text : String) : Option Finding :=
  match screen mode text with
  | .incomplete => none
  | .failed why => some (.mandatory why)
  | .typed doc => if (JointScope.rejectedXml doc).isEmpty then none else some .xml

def Finding.applies (policy : Policy) : Finding → Bool
  | .mandatory _ => true
  | .xml => match policy with
    | .universal => false
    | .fragments => true

def refuses (policy : Policy) (mode : Mode) (text : String) : Bool :=
  (review mode text).any (Finding.applies policy)

variable {Id : Type} {mode : Mode} {policy : Policy} {o : Options}
  {text : String} {candidate : Input Id → Struct.DL.Family Id → Prop} {d : Input Id}

/-- Conservativity.
Says: without the fragment assumptions refusals are exactly the
header and standalone typing findings.
Does not say: every other document is admissible. -/
theorem universal_iff (mode : Mode) (text : String) :
    refuses .universal mode text = true ↔ ∃ why, inspect mode text = some why := by
  cases eq : screen mode text <;> simp [refuses,review,inspect,eq,Finding.applies]
  split <;> rfl

/-- Exclusion.
Says: XML refusals use the necessary condition on canonical XML
provided by the fragment policy. Other refusals need no XML law.
Does not say: an unlinked reading certifies the original bytes. -/
theorem refuses_sound (law : policy.Allows o) (link : Linked candidate d mode text)
    (hit : refuses policy mode text = true) (iri : String → Prop) :
    Excluded iri candidate (direct o) d := by
  cases eq : screen mode text with
  | incomplete => simp [refuses,review,eq] at hit
  | failed why => exact excluded link (why := why) (by simp [inspect,eq]) iri _
  | typed doc =>
    obtain ⟨⟨ds,ex,ok⟩,parsed,empty,_⟩ := (typed_iff ..).mp eq
    have same := link.source ds ex ok doc parsed empty
    cases bad : JointScope.rejectedXml doc with
    | nil => simp [refuses,review,eq,bad] at hit
    | cons s ss =>
      cases policy with
      | universal => simp [refuses,review,eq,bad,Finding.applies] at hit
      | fragments =>
        intro F mem valid
        exact xml_conditions (o := o) (p := doc) (s := s) (JointFragments.Laws.start law)
          (same F mem) (by simp [bad]) valid.2

/-- Only the purpose designated by this task is used as its goal.
An absent document supplies no positive obstruction. -/
def rejects (policy : Policy) (mode : Mode) (t : Conformance.Task)
    (get : Purpose → Option String) : Bool :=
  let check := fun role => (get role).any (refuses policy mode)
  check .premise || t.goal.any check

theorem rejects_iff (policy : Policy) (mode : Mode) (t : Conformance.Task)
    (get : Purpose → Option String) :
    rejects policy mode t get = true ↔
      ∃ role, t.uses role ∧ ∃ body, get role = some body ∧ refuses policy mode body = true := by
  simp only [rejects,Bool.or_eq_true,Option.any_eq_true]
  constructor
  · rintro (hit | ⟨role,used,hit⟩)
    · exact ⟨_,.inl rfl,hit⟩
    · exact ⟨role,.inr used,hit⟩
  · rintro ⟨role,rfl | used,hit⟩
    · exact .inl hit
    · exact .inr ⟨role,used,hit⟩

/-- Coverage.
Says: a checked refusal at any required role prevents a complete
selection across all normative forms, given the indicated text links.
Does not say: another task on this test case lacks a selection. -/
theorem rejects_sound {t : Conformance.Task} {test : Test Id}
    {get : Purpose → Option String} (law : policy.Allows o)
    (norm : test.normative .functional)
    (links : ∀ role, t.uses role → ∀ body, get role = some body →
      ∀ doc, test.supplied doc → doc.form.kind = .functional → doc.purpose = role →
        Linked candidate doc mode body)
    (hit : rejects policy mode t get = true) (iri : String → Prop)
    (v : DS.Vocabulary (direct o)) (chosen : Conformance.Task.Readings) :
    ¬ t.Selects test (Denotes iri candidate v) chosen := by
  obtain ⟨role,used,body,found,bad⟩ := (rejects_iff ..).mp hit
  exact DLDocument.no_selection v norm used (fun doc supplied kind purpose =>
    refuses_sound law (links role used body found doc supplied kind purpose) bad iri) chosen

#print axioms universal_iff
#print axioms refuses_sound
#print axioms rejects_iff
#print axioms rejects_sound
end L4Factoidal.OWL.FunctionalCheck
